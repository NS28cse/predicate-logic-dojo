// 判定結果（反例モデル・証明）を人が読める形に整える。

import { clauseToString } from '../logic/clausify.js';
import { signature } from '../logic/syntax.js';

const LETTERS = 'abcdefghijklmnopqrstuvw';

/**
 * 反例モデルを表にする。
 * @returns {{ elements: string[], unary: Array, binary: Array, d: number }}
 */
export function describeModel(M, { consts = [], legend = [], formulas = [] } = {}) {
  const jaOf = Object.fromEntries(consts.map((c) => [c.sym, c.ja]));
  const glossOf = Object.fromEntries(legend.map((l) => [l.sym, l.gloss]));
  const names = [];
  let k = 0;
  for (let i = 0; i < M.size; i++) {
    const cs = Object.entries(M.consts).filter(([, j]) => j === i).map(([c]) => jaOf[c] ?? c);
    names.push(cs.length ? cs.join('＝') : `個体${LETTERS[k++] ?? i}`);
  }
  // 表示する述語：比べた論理式に出てくるもの
  const used = new Map();
  for (const f of formulas) for (const [p, n] of signature(f).preds) used.set(p, n);
  const preds = [...used.entries()].sort((a, b) => a[0].localeCompare(b[0]));
  const unary = preds.filter(([, n]) => n === 1).map(([p]) => ({
    p, gloss: glossOf[p] ?? '',
    values: names.map((_, i) => M.rels[p]?.has(String(i)) ?? false),
  }));
  const binary = preds.filter(([, n]) => n === 2).map(([p]) => {
    const pairs = [];
    for (let i = 0; i < M.size; i++) for (let j = 0; j < M.size; j++) {
      if (M.rels[p]?.has(`${i},${j}`)) pairs.push([names[i], names[j]]);
    }
    return { p, gloss: glossOf[p] ?? '', pairs };
  });
  const nullary = preds.filter(([, n]) => n === 0).map(([p]) => ({ p, value: M.rels[p]?.has('') ?? false }));
  return { d: M.size, elements: names, unary, binary, nullary };
}

const RULE_JA = { input: '入力', resolve: '導出', factor: '因子化' };

export function describeProof(proof) {
  const idx = new Map(proof.map((s, i) => [s.id, i + 1]));
  return proof.map((s, i) => {
    let why = RULE_JA[s.from.rule];
    if (s.from.rule === 'resolve') why += `（${idx.get(s.from.p1)}, ${idx.get(s.from.p2)}）`;
    if (s.from.rule === 'factor') why += `（${idx.get(s.from.p)}）`;
    return { n: i + 1, clause: clauseToString(s.lits), why };
  });
}
