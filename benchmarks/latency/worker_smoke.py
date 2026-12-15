"""Exercise actual Blob Workers. Delay primary dispatch to test the slow path deterministically."""
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as pw:
    browser = pw.chromium.launch()
    for cores, expected in [(2,['ic3ia']), (4,['ic3ia','concrete']), (6,['ic3ia','concrete','bmc'])]:
        page = browser.new_page()
        page.add_init_script("""
          Object.defineProperty(navigator,'hardwareConcurrency',{value:%d});
          window.roles = [];
          window.live = new Set();
          window.Worker = class extends Worker {
            postMessage(msg) {
              roles.push(msg.role);
              live.add(this);
              if (msg.role === 'ic3ia') {
                this.delay = setTimeout(()=>super.postMessage(msg),4000);
              } else super.postMessage(msg);
            }
            terminate() { clearTimeout(this.delay); live.delete(this); super.terminate(); }
          };
        """ % cores)
        page.goto(Path('packages/playground/index.html').resolve().as_uri())
        page.evaluate("""source=>{
          document.querySelector('#stopBtn').click();
          roles.length=0;
          document.querySelector('#editor').value=source;
          document.querySelector('#proveBtn').click();
        }""",Path('examples/payment-checkout.dpp').read_text())
        page.wait_for_timeout(1350)
        roles = page.evaluate('roles')
        assert roles == expected, (cores,roles)
        page.evaluate("document.querySelector('#stopBtn').click()")
        assert page.evaluate('live.size') == 0
        print(cores, roles, 'stopped')
        page.close()
    # Drive unusual browser event orderings through the shipped UI and controller.
    page = browser.new_page()
    page.goto(Path('packages/playground/index.html').resolve().as_uri())
    page.evaluate("""() => {
      const click = id => document.getElementById(id).click();
      click('stopBtn');
      Object.defineProperty(navigator, 'hardwareConcurrency', {value:6});
      const events = [], workers = [];
      const factory = Stateprove.createPortfolioController;
      Stateprove.createPortfolioController = hooks => {
        const controller = factory(hooks);
        for (const name of Object.keys(controller)) {
          const method = controller[name];
          if (typeof method === 'function') controller[name] = (...args) => {
            const r = method(...args);
            events.push(...(r.fired || []));
            return r;
          };
        }
        return controller;
      };
      window.Worker = class {
        constructor() { workers.push(this); }
        postMessage() {}
        terminate() { this.dead = true; }
      };
      click('proveBtn');
      click('stopBtn');
      click('proveBtn');
      workers[0].onmessage({data:{ok:false,error:'stale'}});
      workers[1].onmessage({data:{phase1:true}});
      window.checkPhase = () => {
        if (workers.length !== 2 || workers[1].dead) throw Error('late launch or premature stop');
        workers[1].onerror();
        window.Worker = class { constructor() { throw Error('blocked'); } };
        click('proveBtn');
        if (document.getElementById('proveBtn').disabled) throw Error('disabled after error');
        return events;
      };
    }""")
    page.wait_for_timeout(1200)
    events = page.evaluate('checkPhase()')
    assert events == ['StartParallel', 'Cancel', 'StartParallel', 'Phase1Parallel',
                      'Fail', 'Fail'], events
    browser.close()
