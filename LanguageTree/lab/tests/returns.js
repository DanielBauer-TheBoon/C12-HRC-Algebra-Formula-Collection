/* node tests/returns.js returns.html
   Node.js simulation of the controls and rendered data. No browser layout test. */
'use strict';
const fs=require('node:fs');
const assert=require('node:assert/strict');
if (!process.argv[2]) throw Error('Provide the path to the completed HTML reader.');
const html=fs.readFileSync(process.argv[2],'utf8');
assert(!html.includes('__INLINE_DATA__'));
const blocks=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];
assert.equal(blocks.length,1);
const elements={};
for(const m of html.matchAll(/\sid="([A-Za-z0-9_-]+)"/g)){
  assert(!elements[m[1]]);
  elements[m[1]]={attributes:{},setAttribute(key,v){this.attributes[key]=v},focus(){this.focused=true}};
}
const doc={documentElement:{},getElementById(id){assert(elements[id],id);return elements[id]}};
function checks(){
 assert(examples.length>0);
 assert.equal(document.documentElement.lang,'en');
 assert.equal(new Set(examples.map(x=>x.id)).size,examples.length);
 for(const l of ['en','de','en']){
  $(l).onclick();
  assert.equal(document.documentElement.lang,l);
  assert.equal($(l).attributes['aria-pressed'],'true');
  assert.equal(($('caseSelect').innerHTML.match(/<option /g)||[]).length,examples.length);
  for(const [i,x] of examples.entries()){
   $('caseSelect').value=String(i);
   $('caseSelect').onchange();
   assert.equal(position,i);
   assert.equal($('caseTitle').textContent,x[l]);
   assert.equal($('inputs').textContent,x.inputs);
   assert.equal($('note').textContent,x['note_'+l]);
   assert.equal($('prev').disabled,i===0);
   assert.equal($('next').disabled,i===examples.length-1);
   assert.equal($('projection').innerHTML.match(/<tr>/g).length,3);
   assert.equal($('all').innerHTML.match(/data-choice=/g).length,examples.length);
   const nums=[...$('projection').innerHTML.matchAll(/class="number">([^<]+)<\/span>/g)].map(m=>Number(m[1].replace(/[,.]/g,'')));
   assert.deepEqual(nums,x.stage.flatMap((n,j)=>[n,x.joint[j]]));
   assert(Number.isInteger(x.cases)&&x.cases>=0);
   assert.equal(x.cases===0,x.joint.every(n=>n===0));
   for(const [j,key] of ['word','construction','route'].entries()){
    assert(x.joint[j]<=x.stage[j]);
    assert(x.joint[j]<=x.cases);
    if(x.cases){
     assert(x.joint[j]>=1);
     for(const w of x[key].slice(0,2))assert($('examples').innerHTML.includes(escapeText(w)));
    }else assert.equal($('examples').innerHTML,'')
   }
   assert($('spoken').textContent.startsWith(x.id));
   if(i+1<examples.length){
    $('next').onclick();assert.equal(position,i+1);
    $('prev').onclick();assert.equal(position,i)
   }
  }
  $('all').onclick({target:{closest(){return {dataset:{choice:'0'}}}}});
  assert.equal(position,0);
  assert.equal($('caseTitle').focused,true);
  $('prev').onclick();assert.equal(position,0)
 }
 console.log('PASS. '+examples.length+' cases in English and German. Controls, tables, counts and witnesses checked in a simulated DOM.')
}
new Function('document','assert',blocks[0][1]+'\n('+checks.toString()+')();')(doc,assert);
