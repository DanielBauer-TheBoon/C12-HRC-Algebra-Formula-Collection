'use strict';
// Run with Node. The document stub exercises state and output, not page layout.
const path = require('node:path');
const fs = require('node:fs');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const html = fs.readFileSync(path.join(__dirname,'index.html'),'utf8');
const els = Object.fromEntries([...html.matchAll(/ id="([a-z]+)"/g)].map(([,id])=>[id,{value:'',focus(){},scrollIntoView(){}}]));
els.records.textContent=html.split('id="records">')[1].split('</script>')[0];
const context={assert,console,window:{addEventListener(){}},location:{hash:''},history:{replaceState(){}},
  document:{getElementById(id){assert.ok(els[id],id);return els[id]},addEventListener(){}}};
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0]+String.raw`
assert.equal(active,'TREE1/HRCQ');
for(const row of data){
  let s=detail(row);
  assert.ok(s.includes(row.address));
  assert.ok(!s.includes('undefined'));
  if(row.replay){
   assert.ok(s.includes(row.replay));
   assert.ok(s.includes('href="https://'));
  }
  for(const [,a] of s.matchAll(/href="#([^"]+)"/g))assert.ok(reg.has(a),a);
}
for(const row of pairs)assert.ok(drawPair(row).includes(row.reader));
$('q').value='M09';selectList();assert.equal(found.length,2);
$('scope').value='LK1';selectList();assert.equal(active,'LK1/M09');
$('q').value='Replay.G01_06';selectList();assert.equal(active,'LK1/G01.06');
$('q').value='absent-test-3333';selectList();assert.equal(found.length,0);
$('scope').value='TREE1';$('scope').onchange();
openRecord('TREE1/S00');$('pairgo').onclick();
assert.equal($('a').value,'TREE1/S00');
assert.equal($('b').value,'TREE1/M09');
assert.ok($('pairresult').innerHTML.includes('63,844'));
$('next').onclick();assert.equal(start,9);
$('prev').onclick();assert.equal(start,0);
console.log('PASS 412 records, 1152 pair views, address links, filters and controls');
`
,context);
