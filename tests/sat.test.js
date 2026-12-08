import { test } from 'node:test';
import assert from 'node:assert/strict';
import { solveSAT } from '../src/logic/sat.js';
import { makeRng } from '../src/problem/rng.js';

const satisfies = (val, clauses) => clauses.every((c) => c.some((l) => (l > 0 ? val[l] === 1 : val[-l] === -1)));
function brute(n, clauses) {
  for (let m = 0; m < 2 ** n; m++) {
    const val = new Int8Array(n + 1);
    for (let v = 1; v <= n; v++) val[v] = m & (1 << (v - 1)) ? 1 : -1;
    if (satisfies(val, clauses)) return true;
  }
  return false;
}

test('ランダム 3-SAT で総当たりと一致する', () => {
  const rng = makeRng(42);
  let sat = 0; let unsat = 0;
  for (let t = 0; t < 600; t++) {
    const n = 3 + rng.int(8);
    const m = Math.floor(n * (2 + rng.next() * 4));
    const clauses = [];
    for (let i = 0; i < m; i++) {
      const k = 1 + rng.int(3);
      clauses.push(Array.from({ length: k }, () => (1 + rng.int(n)) * (rng.next() < 0.5 ? 1 : -1)));
    }
    const r = solveSAT(n, clauses.map((c) => [...c]));
    const b = brute(n, clauses);
    assert.equal(r !== null, b);
    if (r) { assert.ok(satisfies(r, clauses)); sat++; } else unsat++;
  }
  assert.ok(sat > 50 && unsat > 50, `sat=${sat} unsat=${unsat}`);
});

test('空節は充足不能、節なしは充足可能', () => {
  assert.equal(solveSAT(2, [[]]), null);
  assert.ok(solveSAT(2, []));
  assert.equal(solveSAT(1, [[1], [-1]]), null);
});
