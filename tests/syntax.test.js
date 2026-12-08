import { test } from 'node:test';
import assert from 'node:assert/strict';
import { parse, toString, canonicalizeVars, quantDepth, isSentence, LogicError } from '../src/logic/syntax.js';

test('表示と構文解析は往復する', () => {
  const srcs = [
    '∀x(Student(x) → Diligent(x))',
    '∃x(Student(x) ∧ ∀y(Teacher(y) → Respects(x,y)))',
    '¬∀x(Dog(x) → ¬Black(x))',
    '(Sleepy(taro) ∨ Tired(hanako)) → ¬Diligent(taro)',
    '∀x((Novel(x) ∧ Thick(x)) → ∃y(Student(y) ∧ Read(y,x)))',
    'P ↔ (Q ∧ ¬R)',
  ];
  for (const s of srcs) {
    const f = parse(s);
    assert.equal(toString(f), s);
    assert.deepEqual(parse(toString(f)), f);
    assert.deepEqual(parse(toString(f, { ascii: true })), f);
  }
});

test('ASCII 記法と量化子の書き方', () => {
  const want = parse('∀x(S(x) → ∃y(T(y) ∧ R(x,y)))');
  for (const s of [
    'forall x. S(x) -> exists y. T(y) & R(x,y)',
    'Ax(S(x) -> Ey(T(y) && R(x,y)))',
    '∀xS(x)→∃y(T(y)∧R(x,y))'.replace('∀xS(x)→∃y(T(y)∧R(x,y))', '∀x(S(x)→∃y(T(y)∧R(x,y)))'),
    'all x (S(x) => ex y (T(y) /\\ R(x,y)))',
  ]) assert.deepEqual(parse(s), want, s);
  assert.deepEqual(parse('~P(a) | Q(a)'), parse('¬P(a) ∨ Q(a)'));
  assert.deepEqual(parse('∀xP(x)∧∀xQ(x)'), parse('(∀x P(x)) ∧ (∀x Q(x))'));
});

test('優先順位と結合', () => {
  assert.equal(toString(parse('A ∧ B ∨ C → D')), '((A ∧ B) ∨ C) → D');
  assert.equal(toString(parse('A → B → C')), 'A → (B → C)');
  assert.equal(toString(parse('¬A ∧ B')), '¬A ∧ B');
});

test('エラーになる入力', () => {
  for (const s of ['∀x(P(x) →', 'P(x)', 'p(a)', '∀a P(a)', 'P(a) Q(a)', '∀x(P(x) # Q(x))']) {
    assert.throws(() => parse(s), LogicError, s);
  }
});

test('束縛変数の正規化と量化の深さ', () => {
  const f = parse('∀u(P(u) → ∃w R(u,w)) ∧ ∃z P(z)');
  assert.equal(toString(canonicalizeVars(f)), '∀x(P(x) → ∃yR(x,y)) ∧ ∃xP(x)');
  assert.equal(quantDepth(f), 2);
  assert.ok(isSentence(f));
});
