'use strict';
const fs = require('node:fs');
const path = require('node:path');
const out = process.argv[2];
if (!out || fs.existsSync(out)) throw Error('Supply a new output directory');
fs.mkdirSync(path.join(out,'playground'),{recursive:true});
for (const file of ['index.html','ja.html','social.png','style.css','demo.gif','sitemap.xml','llms.txt','mcp.html','mcp-ja.html','examples.html','examples-ja.html','xstate-v5.html','xstate-v5-ja.html','xstate-v6.html','xstate-v6-ja.html'])
  fs.copyFileSync('site/'+file,path.join(out,file));
fs.copyFileSync('packages/playground/index.html',path.join(out,'playground/index.html'));
fs.writeFileSync(path.join(out,'.nojekyll'),'');

const capacity = require('../benchmarks/capacity/page.cjs');
for (const ja of [true,false]) {
  fs.writeFileSync(path.join(out,ja?'capacity-ja.html':'capacity.html'),capacity(ja));
}
