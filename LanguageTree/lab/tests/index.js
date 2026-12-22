'use strict';
// Run with Node.js as node tests/index.js index.html.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const html=fs.readFileSync(process.argv[2],'utf8');
const parts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];
assert.equal(parts.length,1);
const el=()=>({
  attributes:{}, setAttribute(k,v){this.attributes[k]=v},
  focus(){}, querySelector(){return this;}
});
const controls=Object.fromEntries([...html.matchAll(/\sid="([A-Za-z0-9_-]+)"/g)].map(m=>[m[1],el()]));
for(const field of ['codes','bit0','bit1','bit2','bit3','bit4','bit5'])controls[field]=el();
const document={documentElement:{},getElementById(i){assert(controls[i],i);return controls[i]}};
const terms=fs.readFileSync(__dirname+'/../terms.txt','utf8').trim().split(/\s+/).map(x=>parseInt(x,16));
function checks(){
 assert.equal(document.documentElement.lang,'en');
 const pairs=terms.filter(x=>x<(x^word)&&terms.includes(x^word)).flatMap(x=>[[x,x^word],[x^word,x]]);
 assert.deepEqual(paths,pairs);
 assert.equal(terms.length,185);assert(!terms.includes(word));
 assert.equal(cache.both[4].length,2);
 assert(cache.both[4].includes(0x035F));
 assert.deepEqual(cache.both[5],[word]);
 assert.deepEqual(cache.min[5],[word]);
 assert.equal(original[5][2],0x104);
 assert.equal(alternative[5][2],0x102);
 assert.equal(encode(1),'100111');
 assert.equal(example(1),'?00110');
 assert.equal(analyse('?00110').idx,1);
 let repairs=0;
 for(let i=0;i<4;i++){
   for(let gap=-1;gap<6;gap++)for(let error=-1;error<6;error++){
     if(error>=0&&gap===error)continue;
     const r=[...encode(i)];
     if(gap>=0)r[gap]='?';
     if(error>=0)r[error]=String(1-Number(r[error]));
     assert.equal(analyse(r.join('')).idx,i);repairs++;
   }
   assert.equal(analyse(example(i,'tie')).fit.length,2);
 }
 assert.equal(repairs,172);
 for(const l of ['en','de']){
   $(l).onclick();assert.equal(document.documentElement.lang,l);
   assert.equal($('lab1').attributes.href,'returns.html'+(l==='de'?'?lang=de':''));
   for(let i=0;i<4;i++){
     $('paths').onclick({target:{closest(){return {dataset:{index:i}}}}});
     assert.equal(index,i);
     $('sample').onclick();
     for(const other of ['en','de'])assert($('result').innerHTML.includes(packet(i,other)));
     $('tie').onclick();assert(!$('result').innerHTML.includes('core.'));
     $('clean').onclick();assert($('result').innerHTML.includes('core.en@1'));
     $('bit0').value='?';$('bit0').onchange();assert.equal(received[0],'?');
   }
   $('steps').value='5';$('steps').onchange();assert(!$('result').innerHTML.includes('core.'));
   $('view').value='min';$('view').onchange();
   $('steps').value='6';$('steps').onchange();assert($('result').innerHTML.includes('core.'));
   $('restore').onclick();assert.equal(received,'?00110');
 }
 console.log('PASS 4 ordered pairs, 172 repairs, both templates and controls');
}
new Function('document','assert','terms',parts[0][1]+'\n('+checks.toString()+')();')(document,assert,terms);
