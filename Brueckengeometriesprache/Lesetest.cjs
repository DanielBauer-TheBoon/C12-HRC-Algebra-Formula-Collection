'use strict';
// Nachrechnung der eingebetteten K04-Beispiele. Nur die zum Paket gehörenden
// HTML-Dateien verwenden. Die DOM-Nachbildung prüft keine Layout-Eigenschaften.
const fs = require('node:fs');
const vm = require('node:vm');
const assert = require('node:assert/strict');

function pruefe(datei) {
  const html = fs.readFileSync(datei, 'utf8');
  const code = [...html.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/gi)]
    .map(t => t[1]).filter(t => t.includes('getElementById'));
  assert.equal(code.length, 1, datei);
  const dom = new Map();
  function feld(name) {
    if (!dom.has(name)) dom.set(name, {
      value: '', textContent: '', hidden: true,
      addEventListener(event, fn) { this[event] = fn; },
      focus() {},
      setAttribute(k,v) { this[k] = v; },
      removeAttribute(k) { delete this[k]; }
    });
    return dom.get(name);
  }
  const document = { getElementById: feld, querySelectorAll: s => [feld(s)] };
  vm.runInNewContext(code[0], {document}, {filename:datei, timeout:3000});
  const input = feld('input');
  let n = 0, fehl = 0;
  const ergebnis = () => ['direct','formal'].map(k => feld(k).textContent);
  function gebeEin(wert) {
    input.value = wert;
    feld('trial').submit({preventDefault(){}});
  }
  function test(wert, soll) {
    const vorher = ergebnis();
    gebeEin(wert);
    if (soll === null) {
      assert.equal(input['aria-invalid'], 'true', wert);
      assert.deepEqual(ergebnis(), vorher, wert);
      fehl++;
    } else {
      assert.equal(input['aria-invalid'], undefined, wert);
      assert.deepEqual(ergebnis(), [soll,soll], wert);
    }
    n++;
  }
  for (const [x,y] of [['3/2','1/4'],['5/2','17/4'],['−7/4','17/16'],
    ['0/2','−2'],['1/0',null],['1/-2',null],['-4','14'],['15/10','1/4'],
    ['-18/-2',null],['x',null],['',null]]) test(x,y);
  // Bei diesen kleinen Eingaben liegen alle Zwischenergebnisse im exakten
  // Ganzzahlbereich von Number. Die Kontrollrechnung nutzt kein Browser-BigInt.
  for (let a=-130; a<=130; a++) for (let b=1; b<=50; b++) {
    let z = a*a-2*b*b, t = b*b;
    for (let p = 2; p<=t; p++) {
      while (z%p===0 && t%p===0) { z /= p; t /= p; }
    }
    const soll = String(z).replace('-','−') + (t===1 ? '' : '/'+t);
    test(a+'/'+b, soll);
  }
  feld('reset').click();
  assert.equal(input['aria-invalid'], undefined);
  assert.deepEqual(ergebnis(), ['1/4','1/4']);
  console.log(datei, 'PASS', n, 'Fälle, davon', fehl, 'Sperren, plus Rücksetzen');
}
const dateien = process.argv.slice(2);
assert.ok(dateien.length, 'node Lesetest.cjs DE.html EN.html RU.html ZH.html');
for (const datei of dateien) pruefe(datei);
