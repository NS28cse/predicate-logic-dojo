// テスト用：小さな領域のすべての構造を総当たりで列挙する（判定器とは独立な素朴な実装）
import { evaluate } from '../src/logic/semantics.js';

export function* allModels(sig, d) {
  const consts = [...sig.consts].sort();
  const atoms = [];
  for (const [p, n] of sig.preds) {
    const tuples = n === 0 ? [[]] : n === 1 ? [...Array(d).keys()].map((i) => [i])
      : [...Array(d).keys()].flatMap((i) => [...Array(d).keys()].map((j) => [i, j]));
    for (const t of tuples) atoms.push([p, t.join(',')]);
  }
  // 定数の割り当ても総当たり（同じ要素を指してもよい）
  const constAssigns = [];
  const rec = (i, cur) => {
    if (i === consts.length) { constAssigns.push({ ...cur }); return; }
    for (let e = 0; e < d; e++) { cur[consts[i]] = e; rec(i + 1, cur); }
  };
  rec(0, {});
  for (let mask = 0; mask < 2 ** atoms.length; mask++) {
    const rels = {};
    for (const [p] of sig.preds) rels[p] = new Set();
    atoms.forEach(([p, k], i) => { if (mask & (1 << i)) rels[p].add(k); });
    for (const ca of constAssigns) yield { size: d, consts: ca, rels };
  }
}

export function atomCount(sig, d) {
  let n = 0;
  for (const [, a] of sig.preds) n += d ** a;
  return n;
}

/** 大きさ maxD までで φ と ψ の真偽が食い違う構造があるか（総当たり） */
export function bruteDiffers(phi, psi, sig, maxD, maxAtoms = 14) {
  for (let d = 1; d <= maxD; d++) {
    if (atomCount(sig, d) > maxAtoms) break;
    for (const M of allModels(sig, d)) if (evaluate(phi, M) !== evaluate(psi, M)) return true;
  }
  return false;
}
