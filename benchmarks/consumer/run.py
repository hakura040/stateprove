"""Exercise only installed packages from an empty consumer on Linux."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name('payment.dpp').read_text()
FIXED = 'charges = 1;'.join(SOURCE.rsplit('charges = charges + 1;',1))
ENV = {k:v for k,v in os.environ.items() if k not in ('NODE_PATH','NODE_OPTIONS','NODE_TEST_CONTEXT')}


def run(*args, cwd, code=0, stdin=None):
    r = subprocess.run(args, cwd=cwd, input=stdin, env=ENV, text=True,
                       capture_output=True, timeout=90)
    if r.returncode != code:
        raise RuntimeError((args, r.returncode, r.stdout[:600], r.stderr[:600]))
    return r.stdout


def evaluate(app):
    def cli(*args, **kwargs):
        return run('./node_modules/.bin/stateprove', *args, cwd=app, **kwargs)

    def mcp(source):
        requests = [
            dict(id=1, method='initialize', params=dict(protocolVersion='2024-11-05',
                 clientInfo=dict(name='consumer',version='1'), capabilities={})),
            dict(method='notifications/initialized'),
            dict(id=2, method='tools/list'),
            dict(id=3, method='tools/call', params=dict(name='prove_dpp',
                 arguments=dict(source=source,emitNodeTest=True)))]
        wire = ''.join(json.dumps(dict(jsonrpc='2.0', **r))+'\n' for r in requests)
        replies = list(map(json.loads,cli('--mcp',stdin=wire).splitlines()))
        assert [r['id'] for r in replies] == [1,2,3]
        assert any(t['name']=='prove_dpp' for t in replies[1]['result']['tools'])
        return json.loads(replies[2]['result']['content'][0]['text'])

    model = app/'model.dpp'
    model.write_text(SOURCE.replace('charges == 1','chargse == 1'))
    diag = json.loads(cli('check','model.dpp','--json',code=1))['diagnostics'][0]
    assert diag['didYouMean']=='charges'
    print(diag['code'],diag['line'],diag['column'],diag['didYouMean'])
    for fixed, source in [(False,SOURCE),(True,FIXED)]:
        model.write_text(source)
        cli('check','model.dpp')
        code = 0 if fixed else 1
        r = json.loads(cli('model.dpp','--json','--verify-cert',code=code))
        assert r['result'] == ('PROVED' if fixed else 'FAILS')
        agent = mcp(source)
        assert agent['result']==r['result']
        suite = ElementTree.fromstring(cli('model.dpp','--junit',code=code))
        assert suite.get('failures')==str(code) and suite.get('errors')=='0'
        sarif = json.loads(cli('model.dpp','--sarif',code=code))
        results = sarif['runs'][0]['results']
        assert len(results)==code
        print(r['result'], 'CLI',code,'JUnit',suite.attrib,'SARIF',len(results))
        if not fixed:
            print(r['replay'])
            assert [s.get('event') for s in r['replay'] if s['op']=='dispatch']==['CONFIRM']*2
            script = cli('model.dpp','--emit-node-test',code=1)
            assert script==agent['nodeTest']
            (app/'regression.test.cjs').write_text(script)
        else:
            assert r['certificateStatus']['verified'] and r['overflow']['result']=='NONE'
            assert agent['nodeTest'] is None
            run('npm','ci','--offline','--ignore-scripts','--no-audit','--no-fund',cwd=app)
        test = run('node','--test','regression.test.cjs',cwd=app,code=code)
        if not fixed:
            assert 'INVARIANT_FALSE' in test
        print('node --test',code)
    example = (ROOT/'README.md').read_text().split('```js\n',1)[1].split('```',1)[0]
    (app/'actor.cjs').write_text(example)
    actor = run('node','actor.cjs',cwd=app)
    assert 'FAILS INVARIANT_VIOLATION' in actor
    print('Actor',actor.strip())
    (app/'unsupported.json').write_text(json.dumps(dict(id='p',type='parallel',states={'a':{},'b':{}})))
    verdict = json.loads(cli('unsupported.json','--json',code=2))['result']
    junit = ElementTree.fromstring(cli('unsupported.json','--junit',code=2))
    sarif = json.loads(cli('unsupported.json','--sarif',code=2))
    assert junit.get('errors')=='1' and sarif['runs'][0]['results'][0]['ruleId']=='STATEPROVE_NOT_SUPPORTED'
    print('unsupported',verdict,'JUnit errors',junit.get('errors'),'SARIF results',len(sarif['runs'][0]['results']))
    model.write_text((ROOT/'examples/ethercat-master.dpp').read_text())
    r = json.loads(cli('model.dpp','--timeout','3000','--json'))
    print('EtherCAT exit 0',r['result'],r['overflow']['result'])
    print('EtherCAT JUnit',ElementTree.fromstring(cli('model.dpp','--timeout','3000','--junit')).attrib)


with tempfile.TemporaryDirectory(prefix='stateprove-user-') as tmp:
    app = Path(tmp)
    (app/'package.json').write_text('{"private":true}')
    for path in [ROOT,*[ROOT/'node_modules'/dep for dep in ['xstate','typescript']]]:
        flags = ['--workspaces'] if path==ROOT else []
        run('npm','pack',*flags,'--ignore-scripts','--pack-destination',tmp,cwd=path)
    run('npm','install','--offline','--ignore-scripts','--no-audit','--no-fund',
        *sorted(app.glob('*.tgz')),cwd=app)
    for pkg in ('core','dpp','xstate','cli','smt'):
        assert (app/'node_modules'/'@stateprove'/pkg).resolve().is_relative_to(app)
    evaluate(app)
