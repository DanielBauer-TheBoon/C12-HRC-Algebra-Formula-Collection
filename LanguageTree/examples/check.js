/* Node 18 or later. Compare all order records and sample the other modes. */
'use strict';
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const {d4, families} = require('./Anwendung/Plaene.json');
const hex = w => w.toString(16).toUpperCase().padStart(4, '0');
const names = {};
for (const family of d4) {
    for (const w of families[family][2]) {
        if (w !== 0) (names[hex(w)] ??= []).push(family);
    }
}
for (const v of Object.values(names)) v.sort();
const api = require('./Anwendung/hrcq15.js')(names);
assert.equal(api.expression(api.unpack(api.at('033F', 1))), '0330 ⊕ 000F');
const vocabulary = Object.keys(names).sort();
const digest = createHash('sha256');
digest.update('HRCQ-015.1 order\n' + vocabulary.join(' ') + '\n');
const modes = ['set', 'order', 'tree', 'set_id', 'order_id', 'tree_id'];
const counts = Object.fromEntries(modes.map(m => [m, 0]));
let endpoints = 0, unused = 0;
for (let x=0; x<65536; x++) {
    // All five parity checks must vanish for a D4 endpoint.
    let syndrome = 0;
    for (let i=0; i<16; i++) if (x & (32768 >> i)) syndrome ^= 16+i;
    if (syndrome) continue;
    endpoints++;
    for (const mode of modes) {
        const n = api.count(x, mode);
        counts[mode] += n;
        if (mode === 'order') unused += (1 << api.bits(x, mode)) - n;
        for (let r=0; r<n; r++) {
            if (mode !== 'order' && r !== 0 && r !== n-1) continue;
            const packet = api.at(x, r, mode);
            const history = api.unpack(packet);
            assert.deepEqual(api.repack(history, mode), packet);
            if (mode === 'order') {
                const terms = history.steps.map(s => s.word).join(' ') || '-';
                digest.update(packet.end+' '+(packet.side || '-')+' '+terms+'\n');
            }
        }
    }
}
assert.equal(endpoints, 2048);
assert.deepEqual(Object.values(counts), [66098,356138,692330,168239,937757,1840061]);
digest.update('unused '+unused+'\n');
assert.equal(digest.digest('hex'), '73b3d0890cf9dac971e905bc5dc1a478aa239ffc1c875e7edd9654c6deeefab6');
console.log('JavaScript passed all 356,138 order records and the boundary ranks of the five other modes.');
