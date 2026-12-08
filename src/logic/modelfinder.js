// 有限モデル探索：領域の大きさ d を固定して論理式を命題論理に展開（基礎化）し、
// SAT ソルバで解く。見つかったモデルは semantics.js の評価器で独立に再検査する。
//
// 等号がないので、異なる定数記号は異なる要素に割り当ててよい（一般性を失わない）：
// 同じ要素を指す 2 つの定数があっても、その要素の「複製」を作って片方をそちらに
// 移せば、等号を含まない論理式の真偽は変わらないからである。

import { solveSAT } from './sat.js';
import { signature } from './syntax.js';
import { evaluate, tupleKey } from './semantics.js';

const T = { k: 'T' };
const F = { k: 'F' };

function mkAnd(xs) {
  const out = [];
  for (const x of xs) {
    if (x === F) return F;
    if (x !== T) out.push(x);
  }
  if (out.length === 0) return T;
  if (out.length === 1) return out[0];
  return { k: 'and', xs: out };
}
function mkOr(xs) {
  const out = [];
  for (const x of xs) {
    if (x === T) return T;
    if (x !== F) out.push(x);
  }
  if (out.length === 0) return F;
  if (out.length === 1) return out[0];
  return { k: 'or', xs: out };
}
function mkNot(x) {
  if (x === T) return F;
  if (x === F) return T;
  if (x.k === 'not') return x.x;
  return { k: 'not', x };
}

function enumerateTuples(d, n) {
  if (n === 0) return [[]];
  const rest = enumerateTuples(d, n - 1);
  const out = [];
  for (let i = 0; i < d; i++) for (const r of rest) out.push([i, ...r]);
  return out;
}

/**
 * 論理式 f の大きさ d のモデルを探す。
 * @returns モデル（semantics.js の形式）または null（大きさ d のモデルは存在しない）
 */
export function findModel(f, d, sigIn) {
  const sig = sigIn || signature(f);
  const consts = [...sig.consts].sort();
  if (consts.length > d) return null; // 呼び出し側で d >= 定数の数 とする
  const constIdx = {};
  consts.forEach((c, i) => { constIdx[c] = i; });

  // 原子式 → 命題変数番号（先に全部割り当てて、決定順の先頭に置く）
  const atomVar = new Map();
  const atomList = [];
  for (const [p, n] of [...sig.preds.entries()].sort()) {
    for (const tup of enumerateTuples(d, n)) {
      const key = `${p}(${tupleKey(tup)})`;
      atomList.push({ p, tup });
      atomVar.set(key, atomList.length);
    }
  }

  const ground = (g, env) => {
    switch (g.t) {
      case 'true': return T;
      case 'false': return F;
      case 'atom': {
        const tup = g.args.map((a) => (a.t === 'var' ? env.get(a.n) : constIdx[a.n]));
        return { k: 'v', id: atomVar.get(`${g.p}(${tupleKey(tup)})`) };
      }
      case 'not': return mkNot(ground(g.a, env));
      case 'and': return mkAnd([ground(g.a, env), ground(g.b, env)]);
      case 'or': return mkOr([ground(g.a, env), ground(g.b, env)]);
      case 'imp': return mkOr([mkNot(ground(g.a, env)), ground(g.b, env)]);
      case 'iff': {
        const a = ground(g.a, env); const b = ground(g.b, env);
        return mkAnd([mkOr([mkNot(a), b]), mkOr([a, mkNot(b)])]);
      }
      case 'forall': case 'exists': {
        const parts = [];
        for (let i = 0; i < d; i++) {
          const ne = new Map(env); ne.set(g.v, i);
          parts.push(ground(g.body, ne));
        }
        return g.t === 'forall' ? mkAnd(parts) : mkOr(parts);
      }
      default: throw new Error(g.t);
    }
  };

  const root = ground(f, new Map());
  if (root === F) return null;

  // Tseitin 変換
  let nVars = atomList.length;
  const clauses = [];
  // ↔ の展開で同じ部分式（同じオブジェクト）が何度も現れるので、符号化を共有する
  const memo = new Map();
  const enc = (x) => {
    switch (x.k) {
      case 'v': return x.id;
      case 'not': return -enc(x.x);
      case 'and': case 'or': {
        if (memo.has(x)) return memo.get(x);
        const ls = x.xs.map(enc);
        const g = ++nVars;
        if (x.k === 'and') {
          for (const l of ls) clauses.push([-g, l]);
          clauses.push([g, ...ls.map((l) => -l)]);
        } else {
          for (const l of ls) clauses.push([g, -l]);
          clauses.push([-g, ...ls]);
        }
        memo.set(x, g);
        return g;
      }
      default: throw new Error(x.k);
    }
  };
  if (root !== T) clauses.push([enc(root)]);

  const sol = solveSAT(nVars, clauses, { order: atomList.map((_, i) => i + 1) });
  if (!sol) return null;

  const rels = {};
  for (const [p] of sig.preds) rels[p] = new Set();
  atomList.forEach(({ p, tup }, i) => { if (sol[i + 1] === 1) rels[p].add(tupleKey(tup)); });
  const M = { size: d, consts: constIdx, rels, arity: Object.fromEntries(sig.preds) };
  if (!evaluate(f, M)) throw new Error('内部エラー: SAT の解がモデルになっていません');
  return M;
}

/** 大きさ 1..maxSize の順にモデルを探す（大きさは定数の数以上から） */
export function findSmallModel(f, maxSize, sigIn) {
  const sig = sigIn || signature(f);
  for (let d = Math.max(1, sig.consts.size); d <= maxSize; d++) {
    const M = findModel(f, d, sig);
    if (M) return M;
  }
  return null;
}
