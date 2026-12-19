'use strict';
const path = require('node:path');
function normalizeSarifUri(file) {
  const raw = String(file || '');
  if (!raw || raw.startsWith('<')) return raw;
  const rel = path.isAbsolute(raw) ? path.relative(process.cwd(), raw) : raw;
  const chosen = (rel && !rel.startsWith('..') && !path.isAbsolute(rel)) ? rel : raw;
  return chosen.replace(/\\/g, '/');
}

function toSarif(file, res) {
  const uri = normalizeSarifUri(file);
  const results = [];
  if (res.ci?.passed === false && res.result !== 'FAILS') {
    results.push({ruleId:'STATEPROVE_STRICT_CI',level:'error',message:{text:res.ci.reasons.join(', ')}});
  }
  if (res.result === 'FAILS') {
    results.push({
      ruleId: res.code || 'STATEPROVE_COUNTEREXAMPLE',
      level: 'error',
      message: { text: `${res.model}: ${res.code || 'FAILS'} — ${res.message || (res.confirmation?.confirmed===false ? 'Model counterexample, actor replay unconfirmed' : 'Counterexample confirmed by replay')}` },
      locations: [{ physicalLocation: { artifactLocation: { uri } } }],
    });
  } else if (!['PROVED','PROVED_EXACT_REALS','EXHAUSTED','REACHED'].includes(res.result)) {
    results.push({
      ruleId: 'STATEPROVE_' + res.result,
      level: 'warning',
      message: { text: `${res.model}: verification inconclusive (${res.why || res.message || res.result})` },
      locations: [{ physicalLocation: { artifactLocation: { uri } } }],
    });
  }
  if (res.overflow?.witness) {
    const w=res.overflow.witness;
    results.push({ruleId:'STATEPROVE_OVERFLOW_FOUND',level:'error',
      message:{text:'Unsafe integer on '+(w.initialInputs?'initial inputs '+JSON.stringify(w.initialInputs)+' ':'')+w.event+' dispatch '+w.firstUnsafeDispatch+' ('+w.kind+')'},
      locations:[{physicalLocation:{artifactLocation:{uri}}}]});
  }
  if (['NOT_EXCLUDED','SKIPPED'].includes(res.overflow?.result)) {
    results.push({ruleId:'STATEPROVE_OVERFLOW_' + res.overflow.result, level:'warning',
      message:{text:'53-bit integer safety: ' + res.overflow.result},
      locations:[{physicalLocation:{artifactLocation:{uri}}}]});
  }
  return {
    $schema: 'https://json.schemastore.org/sarif-2.1.0.json',
    version: '2.1.0',
    runs: [{
      tool: { driver: { name: 'Stateprove', version: require('../package.json').version, informationUri: 'https://github.com/hakura040/stateprove' } },
      results,
    }],
  };
}

function toJunitXml(file, res) {
  const esc = (s) => String(s || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  const name = esc(res.model || path.basename(file));
  const timeSec = ((res.proofMs || 0) / 1000).toFixed(3);
  const failed = res.result === 'FAILS' || res.overflow?.result==='FOUND';
  const errored = !failed && (res.ci?.passed === false || !['PROVED','PROVED_EXACT_REALS','EXHAUSTED','REACHED'].includes(res.result));
  const properties = res.overflow?.result
    ? `  <properties><property name="stateprove.overflow" value="${esc(res.overflow.result)}"/></properties>\n` : '';
  const body = failed
    ? `    <failure message="${esc(res.code || 'FAILS')}">${esc(res.message || '')}\n${esc(JSON.stringify(res.replay || res.overflow?.witness || []))}</failure>\n`
    : errored
      ? `    <error message="${esc(res.ci?.reasons.join(', ') || res.result)}">${esc(res.why || res.message || '')}</error>\n`
      : '';
  return `<?xml version="1.0" encoding="UTF-8"?>\n<testsuite name="Stateprove" tests="1" failures="${failed ? 1 : 0}" errors="${errored ? 1 : 0}" time="${timeSec}">\n${properties}  <testcase classname="stateprove" name="${name}" time="${timeSec}">\n${body}  </testcase>\n</testsuite>\n`;
}

function writeProjectReports(dir,result,opts,io) {
  const rows=[
    ...result.reports,
    ...result.attention.map(a=>({file:a.file,result:'UNKNOWN',code:a.reason}))
  ];
  if (!rows.length) rows.push({file:'',result:'UNKNOWN',code:'NO_MACHINES'});
  const reports=rows.map(row=>{
    const model=path.join(dir,row.file).replaceAll('\\','/');
    const message=row.message || row.code;
    return {...row,model,replay:row.trace,why:message,message};
  });
  if (opts.junit) {
    const suites=reports.map(r=>toJunitXml(r.model,r).replace(/^<\?xml[^>]*>\s*/,''));
    io.stdout.write('<?xml version="1.0" encoding="UTF-8"?>\n<testsuites>\n'+suites.join('')+'</testsuites>\n');
    return;
  }
  const sarif=toSarif(dir,{result:'EXHAUSTED'});
  for (const r of reports) {
    const results=toSarif(r.model,r).runs[0].results;
    for (const item of results) {
      if (r.trace) item.properties={trace:r.trace};
      if (opts.strictCi && r.result==='UNKNOWN') item.level='error';
    }
    for (const warning of r.warnings||[]) results.push({ruleId:warning.code,level:'warning',
      message:{text:JSON.stringify(warning)},locations:[{physicalLocation:{artifactLocation:{uri:normalizeSarifUri(r.model)}}}]});
    sarif.runs[0].results.push(...results);
  }
  io.stdout.write(JSON.stringify(sarif,null,2)+'\n');
}

module.exports = { toSarif, toJunitXml, writeProjectReports };
