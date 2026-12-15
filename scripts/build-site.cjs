'use strict';
const fs = require('node:fs');
const path = require('node:path');
const out = process.argv[2];
if (!out || fs.existsSync(out)) throw Error('Supply a new output directory');
fs.mkdirSync(path.join(out,'playground'),{recursive:true});
for (const file of ['index.html','ja.html','social.png','style.css'])
  fs.copyFileSync('site/'+file,path.join(out,file));
fs.copyFileSync('packages/playground/index.html',path.join(out,'playground/index.html'));
fs.writeFileSync(path.join(out,'.nojekyll'),'');
