import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parse, signature, Atom, Var, Const, Not, And, Or, Imp, Iff, Forall, Exists } from '../src/logic/syntax.js';
import { decideEquivalence } from '../src/logic/decide.js';
import { evaluate } from '../src/logic/semantics.js';
import { clausify } from '../src/logic/clausify.js';
import { checkProof } from '../src/logic/resolution.js';
import { makeRng } from '../src/problem/rng.js';
import { bruteDiffers } from './helpers.js';

const eq = (a, b) => decideEquivalence(parse(a), parse(b));

test('よく知られた同値', () => {
  const pairs = [
    ['¬∀x P(x)', '∃x ¬P(x)'],
    ['¬∃x P(x)', '∀x ¬P(x)'],
    ['∀x(P(x) ∧ Q(x))', '∀x P(x) ∧ ∀x Q(x)'],
    ['∃x(P(x) ∨ Q(x))', '∃x P(x) ∨ ∃x Q(x)'],
    ['∀x(S(x) → W(x))', '¬∃x(S(x) ∧ ¬W(x))'],
    ['∀x∀y R(x,y)', '∀y∀x R(x,y)'],
    ['∃x∃y R(x,y)', '∃y∃x R(x,y)'],
    ['∀x(P(x) → ∃y R(x,y))', '∀x∃y(P(x) → R(x,y))'],
    ['∃x(S(x) ∧ ∀y(T(y) → R(x,y)))', '∃x(S(x) ∧ ¬∃y(T(y) ∧ ¬R(x,y)))'],
    ['P(taro) → Q(hanako)', '¬Q(hanako) → ¬P(taro)'],
    ['∀x(P(x) → Q(x)) ∧ P(a)', '∀x(P(x) → Q(x)) ∧ P(a) ∧ Q(a)'],
    ['∀x(Q → P(x))', 'Q → ∀x P(x)'],
    ['∃x(P(x) ∧ Q)', '∃x P(x) ∧ Q'],
    ['∀x(Sleeping(x) → Dog(x))', '∀x(¬Dog(x) → ¬Sleeping(x))'],
  ];
  for (const [a, b] of pairs) {
    const r = eq(a, b);
    assert.equal(r.equivalent, true, `${a} ≡ ${b}`);
    assert.ok(r.inFragment);
  }
});

test('よく知られた非同値には反例が付く', () => {
  const pairs = [
    ['∀x∃y R(x,y)', '∃y∀x R(x,y)'],
    ['∀x(P(x) ∨ Q(x))', '∀x P(x) ∨ ∀x Q(x)'],
    ['∃x P(x) ∧ ∃x Q(x)', '∃x(P(x) ∧ Q(x))'],
    ['∀x(S(x) → W(x))', '∀x(S(x) ∧ W(x))'],
    ['∃x(S(x) → W(x))', '∃x(S(x) ∧ W(x))'],
    ['¬∀x(D(x) → ¬B(x))', '∀x(D(x) → ¬B(x))'],
    ['∀x R(x,x)', '∀x∀y R(x,y)'],
    ['∀x(R(x,a) → S(x))', '∀x(R(a,x) → S(x))'],
  ];
  for (const [a, b] of pairs) {
    const r = eq(a, b);
    assert.equal(r.equivalent, false, `${a} ≢ ${b}`);
    assert.equal(r.method, 'countermodel');
    assert.notEqual(r.phiValue, r.psiValue);
    assert.equal(evaluate(parse(a), r.model), r.phiValue);
    assert.equal(evaluate(parse(b), r.model), r.psiValue);
  }
});

test('証明検査器は改ざんされた証明を拒否する', () => {
  const phi = parse('∀x(S(x) → W(x))'); const psi = parse('¬∃x(S(x) ∧ ¬W(x))');
  const r = decideEquivalence(phi, psi);
  assert.equal(r.method, 'resolution');
  assert.ok(checkProof(r.clauses, r.proof).ok);
  // 途中の節の中身をすり替える
  const bad = r.proof.map((s) => ({ ...s }));
  const k = bad.findIndex((s) => s.from.rule === 'resolve' && s.lits.length > 0);
  if (k >= 0) {
    bad[k] = { ...bad[k], key: `${bad[k].key} ∨ X`, lits: [...bad[k].lits, { neg: false, p: 'X', args: [] }] };
    assert.equal(checkProof(r.clauses, bad).ok, false);
  }
  // 入力にない節を混ぜる
  const fake = [{ id: 0, lits: [], key: '', from: { rule: 'input' } }];
  assert.equal(checkProof(clausify(parse('P(a)')).clauses, fake).ok, false);
});

// ---- ランダムな深さ 2 以下の文を作って、総当たりと突き合わせる

function randomSentence(rng, preds, consts, maxDepth) {
  const term = (bound) => {
    const opts = [...bound.map((v) => Var(v)), ...consts.map((c) => Const(c))];
    return rng.pick(opts);
  };
  const go = (depth, bound, size) => {
    const r = rng.next();
    if (size <= 0 || r < 0.25) {
      const [p, n] = rng.pick(preds);
      const usable = bound.length + consts.length;
      if (n > 0 && usable === 0) return Atom(preds.find(([, k]) => k === 0)?.[0] ?? 'Z', []);
      return Atom(p, Array.from({ length: n }, () => term(bound)));
    }
    if (r < 0.4) return Not(go(depth, bound, size - 1));
    if (r < 0.75 || depth >= maxDepth) {
      const op = rng.pick([And, Or, Imp, Iff]);
      return op(go(depth, bound, size - 2), go(depth, bound, size - 2));
    }
    const v = ['x', 'y'][depth];
    const Q = rng.pick([Forall, Exists]);
    return Q(v, go(depth + 1, [...bound, v], size - 1));
  };
  return go(0, [], 6);
}

test('ランダムな文の対で、判定結果が総当たりと矛盾しない', () => {
  const rng = makeRng(2024);
  const preds = [['P', 1], ['Q', 1], ['R', 2], ['Z', 0]];
  let eqCount = 0; let neCount = 0;
  for (let t = 0; t < 400; t++) {
    const consts = rng.next() < 0.4 ? ['a'] : [];
    const phi = randomSentence(rng, preds, consts, 2);
    // ψ は φ を少しだけ変えたもの（同値になる場合もならない場合もある）
    const psi = rng.next() < 0.3 ? randomSentence(rng, preds, consts, 2) : mutate(rng, phi);
    const r = decideEquivalence(phi, psi);
    assert.notEqual(r.equivalent, null);
    const sig = signature(phi); signature(psi, sig);
    if (r.equivalent) {
      eqCount++;
      assert.equal(bruteDiffers(phi, psi, sig, 3), false, 'proof claimed but brute force found a countermodel');
    } else {
      neCount++;
      if (r.model) assert.notEqual(evaluate(phi, r.model), evaluate(psi, r.model));
    }
  }
  assert.ok(eqCount > 30 && neCount > 30, `eq=${eqCount} ne=${neCount}`);
});

function mutate(rng, f) {
  // 同値変形か、ちょっとした変更をランダムに 1 か所に施す
  const rewrites = [
    (g) => (g.t === 'imp' ? Or(Not(g.a), g.b) : null),
    (g) => (g.t === 'and' ? And(g.b, g.a) : null),
    (g) => (g.t === 'or' ? Or(g.b, g.a) : null),
    (g) => (g.t === 'not' && g.a.t === 'forall' ? Exists(g.a.v, Not(g.a.body)) : null),
    (g) => (g.t === 'not' && g.a.t === 'exists' ? Forall(g.a.v, Not(g.a.body)) : null),
    (g) => (g.t === 'forall' ? Exists(g.v, g.body) : null),
    (g) => (g.t === 'and' ? Or(g.a, g.b) : null),
    (g) => (g.t === 'imp' ? Imp(g.b, g.a) : null),
    (g) => (g.t === 'iff' ? And(Imp(g.a, g.b), Imp(g.b, g.a)) : null),
    (g) => Not(Not(g)),
    (g) => (g.t === 'atom' ? Not(g) : null),
  ];
  // rebuild(x) は「その位置を x に置き換えた全体」を返す
  const subs = [];
  const collect = (g, rebuild) => {
    subs.push([g, rebuild]);
    if (g.t === 'not') collect(g.a, (x) => rebuild(Not(x)));
    else if (['and', 'or', 'imp', 'iff'].includes(g.t)) {
      collect(g.a, (x) => rebuild({ ...g, a: x }));
      collect(g.b, (x) => rebuild({ ...g, b: x }));
    } else if (g.t === 'forall' || g.t === 'exists') collect(g.body, (x) => rebuild({ ...g, body: x }));
  };
  collect(f, (x) => x);
  for (let tries = 0; tries < 20; tries++) {
    const [g, rebuild] = rng.pick(subs);
    const out = rng.pick(rewrites)(g);
    if (out) return rebuild(out);
  }
  return Not(f);
}
