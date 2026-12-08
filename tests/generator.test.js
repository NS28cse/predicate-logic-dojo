import { test } from 'node:test';
import assert from 'node:assert/strict';
import { generateProblem, answerFormula, grade, problemTokens } from '../src/problem/generator.js';
import { toString, quantDepth, isSentence, signature } from '../src/logic/syntax.js';
import { decideEquivalence } from '../src/logic/decide.js';
import { evaluate } from '../src/logic/semantics.js';
import { bruteDiffers } from './helpers.js';

const answerChoice = (p) => Object.fromEntries(p.slots.map((s) => [s.id, s.options.findIndex((o) => JSON.stringify(o.value) === JSON.stringify(s.answer))]));

function* problems(n, modes = ['nl2f', 'f2nl', 'write']) {
  for (const mode of modes) for (const level of [1, 2, 3]) {
    for (let i = 0; i < n; i++) yield generateProblem({ seed: 7919 * i + 104729 * level + mode.length, level, mode });
  }
}

test('同じシードからは同じ問題が出る（再現性）', () => {
  for (const mode of ['nl2f', 'f2nl', 'write']) {
    const a = generateProblem({ seed: 12345, level: 2, mode });
    const b = generateProblem({ seed: 12345, level: 2, mode });
    assert.equal(a.sentence, b.sentence);
    assert.equal(a.targetText, b.targetText);
    assert.deepEqual(a.slots?.map((s) => s.options.map((o) => o.label)), b.slots?.map((s) => s.options.map((o) => o.label)));
  }
});

test('問題の基本的な性質（各モード・各レベル）', () => {
  for (const p of problems(60)) {
    assert.ok(isSentence(p.target));
    assert.ok(quantDepth(p.target) <= 2, 'FO² の範囲に収まる');
    assert.ok(p.sentence.endsWith('。'));
    assert.doesNotMatch(p.sentence, /undefined|null|NaN|◯|＿/);
    // 凡例に全記号が載っている
    const sig = signature(p.target);
    const legend = new Map(p.legend.map((l) => [l.sym, l.arity]));
    for (const [s, n] of sig.preds) assert.equal(legend.get(s), n, s);
    for (const c of sig.consts) assert.ok(p.consts.some((k) => k.sym === c));
    if (p.mode === 'write') continue;
    assert.ok(p.slots.length >= 2, '空欄は 2 つ以上');
    const choice = answerChoice(p);
    for (const s of p.slots) {
      assert.ok(choice[s.id] >= 0, '正解が選択肢に含まれる');
      assert.ok(s.correctOptions.includes(choice[s.id]));
      assert.ok(s.correctOptions.length < s.options.length, '自明でない空欄');
      assert.equal(new Set(s.options.map((o) => o.label)).size, s.options.length, '選択肢の表示が重複しない');
    }
    // 正解で埋めると目標と同値
    const v = grade(p, answerFormula(p, choice));
    assert.equal(v.equivalent, true);
    // 空欄の表示：未記入のときは穴、正解を入れると模範の文・式に戻る
    const blank = problemTokens(p, {});
    assert.equal(blank.filter((t) => t.slot !== undefined).length, p.slots.length);
    const filled = problemTokens(p, choice).map((t) => (t.text ?? (t.label === '（なし）' ? '' : t.label))).join('');
    if (p.mode === 'f2nl') assert.equal(filled, p.sentence);
    else assert.equal(filled.replace(/\s/g, ''), p.targetText.replace(/\s/g, ''));
  }
});

test('毎回組み立てている：問題の種類が十分に多い', () => {
  const sentences = new Set();
  const formulas = new Set();
  let total = 0;
  for (const p of problems(80, ['write'])) { total++; sentences.add(p.sentence); formulas.add(p.targetText); }
  assert.ok(sentences.size > total * 0.8, `${sentences.size} / ${total}`);
  assert.ok(formulas.size > total * 0.7, `${formulas.size} / ${total}`);
});

test('すべての埋め方を判定し、選択肢ごとの判定・総当たり検査と一致する', () => {
  let checked = 0;
  for (const p of problems(12, ['nl2f', 'f2nl'])) {
    const sizes = p.slots.map((s) => s.options.length);
    const total = sizes.reduce((a, b) => a * b, 1);
    if (total > 120) continue;
    const base = answerChoice(p);
    for (let m = 0; m < total; m++) {
      const choice = {}; let r = m;
      p.slots.forEach((s, i) => { choice[s.id] = r % sizes[i]; r = Math.floor(r / sizes[i]); });
      const f = answerFormula(p, choice);
      const v = decideEquivalence(p.target, f);
      assert.notEqual(v.equivalent, null);
      if (v.equivalent === false && v.model) {
        assert.notEqual(evaluate(p.target, v.model), evaluate(f, v.model));
      }
      if (v.equivalent === true) {
        const sig = signature(p.target); signature(f, sig);
        assert.equal(bruteDiffers(p.target, f, sig, 3, 12), false, `${toString(p.target)} vs ${toString(f)}`);
      }
      // 1 か所だけ正解から変えた埋め方は、correctOptions と一致する
      const diff = p.slots.filter((s) => choice[s.id] !== base[s.id]);
      if (diff.length === 1) assert.equal(v.equivalent, diff[0].correctOptions.includes(choice[diff[0].id]));
      checked++;
    }
  }
  assert.ok(checked > 300, `checked=${checked}`);
});
