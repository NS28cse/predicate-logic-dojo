// 導出原理（2 項導出＋因子化）による反駁証明器と、その証明の検査器。
//
// 与節アルゴリズム（given-clause loop）で、軽い節を優先しつつ 5 回に 1 回は最古の節を
// 選ぶ（公平性）。2 項導出＋因子化は反駁完全なので、節集合が充足不能なら
// いつか必ず空節が導かれる。前向き包摂・恒真節の削除はこの完全性を壊さない。
//
// 証明器は「途中で止めて再開できる」ように作ってあり、decide.js が有限モデル探索と
// 交互に少しずつ走らせる。

import { clauseToString, litToString, substTerm, termToString } from './clausify.js';

// ---------------------------------------------------------------- 単一化

function walk(t, s) {
  while (t.t === 'v' && s.has(t.n)) t = s.get(t.n);
  return t;
}
function occurs(v, t, s) {
  t = walk(t, s);
  if (t.t === 'v') return t.n === v;
  return t.args.some((a) => occurs(v, a, s));
}
function unify(a, b, s) {
  a = walk(a, s); b = walk(b, s);
  if (a.t === 'v' && b.t === 'v' && a.n === b.n) return s;
  if (a.t === 'v') { if (occurs(a.n, b, s)) return null; const ns = new Map(s); ns.set(a.n, b); return ns; }
  if (b.t === 'v') return unify(b, a, s);
  if (a.n !== b.n || a.args.length !== b.args.length) return null;
  for (let i = 0; i < a.args.length; i++) {
    s = unify(a.args[i], b.args[i], s);
    if (!s) return null;
  }
  return s;
}
function unifyArgs(xs, ys, s = new Map()) {
  if (xs.length !== ys.length) return null;
  for (let i = 0; i < xs.length; i++) {
    s = unify(xs[i], ys[i], s);
    if (!s) return null;
  }
  return s;
}
function resolveTerm(t, s) {
  t = walk(t, s);
  if (t.t === 'v') return t;
  return { t: 'f', n: t.n, args: t.args.map((a) => resolveTerm(a, s)) };
}
const applyLit = (l, s) => ({ neg: l.neg, p: l.p, args: l.args.map((a) => resolveTerm(a, s)) });

// ---------------------------------------------------------------- 節の正規化

function renameTerm(t, f) {
  if (t.t === 'v') return { t: 'v', n: f(t.n) };
  return { t: 'f', n: t.n, args: t.args.map((a) => renameTerm(a, f)) };
}
const renameLit = (l, f) => ({ neg: l.neg, p: l.p, args: l.args.map((a) => renameTerm(a, f)) });

const maskTerm = (t) => (t.t === 'v' ? '_' : t.args.length ? `${t.n}(${t.args.map(maskTerm).join(',')})` : t.n);
const maskLit = (l) => `${l.neg ? '-' : '+'}${l.p}(${l.args.map(maskTerm).join(',')})`;

/** 重複リテラルを除き、リテラルを整列し、変数を X0, X1, … に付け替える */
export function normalizeClause(lits) {
  const sorted = [...lits].sort((a, b) => {
    const ka = maskLit(a); const kb = maskLit(b);
    return ka < kb ? -1 : ka > kb ? 1 : 0;
  });
  const map = new Map();
  const ren = (v) => { if (!map.has(v)) map.set(v, `X${map.size}`); return map.get(v); };
  const out = [];
  const keys = new Set();
  for (const l of sorted) {
    const r = renameLit(l, ren);
    const k = litToString(r);
    if (!keys.has(k)) { keys.add(k); out.push(r); }
  }
  return { lits: out, key: out.map(litToString).join(' ∨ ') };
}

function isTautology(lits) {
  const ks = new Set(lits.map(litToString));
  return lits.some((l) => ks.has(litToString({ ...l, neg: !l.neg })));
}

function weightTerm(t) { return t.t === 'v' ? 1 : 1 + t.args.reduce((s, a) => s + weightTerm(a), 0); }
function weight(lits) { return lits.reduce((s, l) => s + 1 + l.args.reduce((u, a) => u + weightTerm(a), 0), 0); }

// ---------------------------------------------------------------- 包摂

function match(pat, t, s) {
  if (pat.t === 'v') {
    if (s.has(pat.n)) return termToString(s.get(pat.n)) === termToString(t) ? s : null;
    const ns = new Map(s); ns.set(pat.n, t); return ns;
  }
  if (t.t !== 'f' || t.n !== pat.n || t.args.length !== pat.args.length) return null;
  for (let i = 0; i < pat.args.length; i++) { s = match(pat.args[i], t.args[i], s); if (!s) return null; }
  return s;
}
/** C が D を包摂するか（ある代入 σ で Cσ ⊆ D、かつ |C| ≤ |D|） */
function subsumes(C, D) {
  if (C.length > D.length) return false;
  const go = (i, s) => {
    if (i === C.length) return true;
    const c = C[i];
    for (const d of D) {
      if (d.neg !== c.neg || d.p !== c.p || d.args.length !== c.args.length) continue;
      let s2 = s;
      for (let k = 0; k < c.args.length && s2; k++) s2 = match(c.args[k], d.args[k], s2);
      if (s2 && go(i + 1, s2)) return true;
    }
    return false;
  };
  return go(0, new Map());
}

// ---------------------------------------------------------------- 推論規則

const RENAME_APART = (v) => `${v}'`;

/** 導出：C1 の i 番目と C2 の j 番目（C2 の変数は名前を変えて別物にする） */
export function resolve(C1, i, C2, j) {
  const c2 = C2.map((l) => renameLit(l, RENAME_APART));
  const a = C1[i]; const b = c2[j];
  if (!a || !b || a.neg === b.neg || a.p !== b.p) return null;
  const s = unifyArgs(a.args, b.args);
  if (!s) return null;
  const lits = [];
  C1.forEach((l, k) => { if (k !== i) lits.push(applyLit(l, s)); });
  c2.forEach((l, k) => { if (k !== j) lits.push(applyLit(l, s)); });
  return lits;
}

/** 因子化：C の i 番目と j 番目を単一化して 1 つにまとめる */
export function factor(C, i, j) {
  const a = C[i]; const b = C[j];
  if (!a || !b || i === j || a.neg !== b.neg || a.p !== b.p) return null;
  const s = unifyArgs(a.args, b.args);
  if (!s) return null;
  return C.filter((_, k) => k !== j).map((l) => applyLit(l, s));
}

// ---------------------------------------------------------------- 証明器

class MinHeap {
  constructor(less) { this.a = []; this.less = less; }
  get size() { return this.a.length; }
  push(x) {
    const a = this.a; a.push(x);
    let i = a.length - 1;
    while (i > 0) { const p = (i - 1) >> 1; if (!this.less(a[i], a[p])) break; [a[i], a[p]] = [a[p], a[i]]; i = p; }
  }
  pop() {
    const a = this.a; const top = a[0]; const last = a.pop();
    if (a.length) {
      a[0] = last; let i = 0;
      for (;;) {
        const l = 2 * i + 1; const r = l + 1; let m = i;
        if (l < a.length && this.less(a[l], a[m])) m = l;
        if (r < a.length && this.less(a[r], a[m])) m = r;
        if (m === i) break;
        [a[i], a[m]] = [a[m], a[i]]; i = m;
      }
    }
    return top;
  }
}

export class Prover {
  constructor(inputClauses) {
    this.clauses = []; // id → { id, lits, key, weight, from }
    this.keys = new Set();
    this.active = [];
    this.byWeight = new MinHeap((x, y) => x.weight < y.weight || (x.weight === y.weight && x.id < y.id));
    this.byAge = []; this.agePtr = 0;
    this.picked = new Set();
    this.steps = 0;
    this.result = null; // 'unsat' | 'saturated'
    this.empty = null;
    for (const c of inputClauses) this.add(c, { rule: 'input' });
  }

  add(lits, from) {
    if (this.result === 'unsat') return;
    if (isTautology(lits)) return;
    const { lits: nl, key } = normalizeClause(lits);
    if (this.keys.has(key)) return;
    this.keys.add(key);
    const c = { id: this.clauses.length, lits: nl, key, weight: weight(nl), from };
    this.clauses.push(c);
    if (nl.length === 0) { this.result = 'unsat'; this.empty = c; return; }
    this.byWeight.push(c);
    this.byAge.push(c);
  }

  pick() {
    const useAge = this.steps % 5 === 4;
    for (;;) {
      let c;
      if (useAge) {
        while (this.agePtr < this.byAge.length && this.picked.has(this.byAge[this.agePtr].id)) this.agePtr++;
        if (this.agePtr >= this.byAge.length) return null;
        c = this.byAge[this.agePtr++];
      } else {
        if (this.byWeight.size === 0) return null;
        c = this.byWeight.pop();
      }
      if (!this.picked.has(c.id)) { this.picked.add(c.id); return c; }
    }
  }

  /** 与節を最大 budget 個処理する。決着したら 'unsat' / 'saturated' を返す。 */
  run(budget) {
    for (let n = 0; n < budget && !this.result; n++) {
      const g = this.pick();
      if (!g) { this.result = 'saturated'; break; }
      this.steps++;
      if (this.active.some((a) => subsumes(a.lits, g.lits))) continue;
      this.active.push(g);
      for (let i = 0; i < g.lits.length && !this.result; i++) {
        for (let j = i + 1; j < g.lits.length && !this.result; j++) {
          const f = factor(g.lits, i, j);
          if (f) this.add(f, { rule: 'factor', p: g.id, i, j });
        }
      }
      for (const a of this.active) {
        for (let i = 0; i < g.lits.length && !this.result; i++) {
          for (let j = 0; j < a.lits.length && !this.result; j++) {
            const r = resolve(g.lits, i, a.lits, j);
            if (r) this.add(r, { rule: 'resolve', p1: g.id, i, p2: a.id, j });
          }
        }
        if (this.result) break;
      }
    }
    return this.result;
  }

  /** 空節に至る証明（使われた節だけを、番号順＝導出順に） */
  proof() {
    if (!this.empty) return null;
    const need = new Set();
    const visit = (id) => {
      if (need.has(id)) return;
      need.add(id);
      const f = this.clauses[id].from;
      if (f.rule === 'resolve') { visit(f.p1); visit(f.p2); }
      if (f.rule === 'factor') visit(f.p);
    };
    visit(this.empty.id);
    return [...need].sort((a, b) => a - b).map((id) => {
      const c = this.clauses[id];
      return { id, lits: c.lits, key: c.key, from: c.from };
    });
  }
}

/**
 * 証明検査器：各ステップを親節から計算し直し、記録された節と一致するかを確かめる。
 * 入力節は与えられた節集合に含まれていなければならず、最後は空節でなければならない。
 */
export function checkProof(inputClauses, proof) {
  if (!proof || proof.length === 0) return { ok: false, reason: '証明がありません' };
  const inputKeys = new Set(inputClauses.map((c) => normalizeClause(c).key));
  const byId = new Map();
  for (const step of proof) {
    const { from } = step;
    let lits;
    if (from.rule === 'input') {
      if (!inputKeys.has(step.key)) return { ok: false, reason: `入力にない節 ${step.key}` };
      lits = step.lits;
    } else if (from.rule === 'resolve') {
      const a = byId.get(from.p1); const b = byId.get(from.p2);
      if (!a || !b) return { ok: false, reason: `親節が先にありません（${step.id}）` };
      lits = resolve(a, from.i, b, from.j);
    } else if (from.rule === 'factor') {
      const a = byId.get(from.p);
      if (!a) return { ok: false, reason: `親節が先にありません（${step.id}）` };
      lits = factor(a, from.i, from.j);
    } else return { ok: false, reason: `未知の規則 ${from.rule}` };
    if (!lits) return { ok: false, reason: `ステップ ${step.id} の推論が成り立ちません` };
    const { lits: nl, key } = normalizeClause(lits);
    if (key !== step.key) return { ok: false, reason: `ステップ ${step.id} の結果が一致しません` };
    byId.set(step.id, nl);
  }
  const last = proof[proof.length - 1];
  if (last.lits.length !== 0) return { ok: false, reason: '最後の節が空節ではありません' };
  return { ok: true, steps: proof.length };
}

export { clauseToString, substTerm };
