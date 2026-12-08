// 問題の生成。決まった問題表は持たず、毎回
//   テーマ（語彙）× 構文規則 × 語の選択 × 量化子・否定・態の選択 × 穴の位置
// をシードつき乱数で組み合わせて作る。
//
// 作った問題は、出題前に決定手続き（logic/decide.js）で次を検証する:
//   ・目標の論理式が恒真でも矛盾でもない（「世界による」意味のある文である）
//   ・どの穴も自明でない：正解以外の選択肢のうち少なくとも 1 つは、その穴だけを変えると
//     目標と同値でなくなる（＝その穴を正しく埋めないと正解にならない）
//   ・正解の埋め方は目標と同値（自明だが念のため）

import { THEMES, glossOf } from '../nl/lexicon.js';
import { Builder, constructionsFor, preferDono, semS, renderTokens, renderText, formLabel, exLabel, DET_LABEL, OP_LABEL } from '../nl/grammar.js';
import { toString, quantDepth, isSentence, True, False, signature } from '../logic/syntax.js';
import { decideEquivalence } from '../logic/decide.js';
import { makeRng } from './rng.js';
import { cloneFormula, formulaSlotCandidates, insertNegWrapper, resolveTemplate, templateTokens, OPTION_LABEL } from './ftemplate.js';

export const MODES = {
  nl2f: '文 → 式（式の穴埋め）',
  f2nl: '式 → 文（文の穴埋め）',
  write: '文 → 式（全部書く）',
};

const BLANKS = { 1: 2, 2: 3, 3: 3 };

/** テーマの語彙を凡例・選択肢用にまとめる */
export function themeVocab(theme) {
  const legend = [
    ...theme.nouns.map((n) => ({ sym: n.sym, arity: 1, gloss: glossOf(n, 'noun') })),
    ...theme.props.map((p) => ({ sym: p.sym, arity: 1, gloss: glossOf(p, 'prop') })),
    ...theme.rels.map((r) => ({ sym: r.sym, arity: 2, gloss: glossOf(r, 'rel') })),
  ];
  const consts = theme.names.map((c) => ({ sym: c.sym, ja: c.ja }));
  return {
    legend,
    consts,
    unary: legend.filter((l) => l.arity === 1).map((l) => l.sym),
    binary: legend.filter((l) => l.arity === 2).map((l) => l.sym),
  };
}

const optionKey = (v) => JSON.stringify(v, (k, x) => (x && typeof x === 'object' && x.sym ? x.sym : x));

/** 文のレベル。レベル L の問題は 7 割がレベル L の構文、3 割はそれ未満の構文から */
function pickConstruction(rng, level) {
  const lower = [];
  for (let l = 1; l < level; l++) lower.push(...constructionsFor(l));
  const same = constructionsFor(level);
  if (lower.length && rng.next() < 0.3) return rng.pick(lower);
  return rng.pick(same);
}

function hasRepeatedAtom(f) {
  const seen = new Set();
  let dup = false;
  const go = (g) => {
    if (g.t === 'atom') { const k = toString(g); if (seen.has(k)) dup = true; seen.add(k); return; }
    if (g.a) go(g.a);
    if (g.b) go(g.b);
    if (g.body) go(g.body);
  };
  go(f);
  return dup;
}

/** 論理式が「世界による」文か（恒真でも矛盾でもない） */
function isContingent(f) {
  return decideEquivalence(f, True).equivalent === false && decideEquivalence(f, False).equivalent === false;
}

// ---------------------------------------------------------------- 文の穴（式 → 文 モード）

function collectNLCandidates(plan, theme) {
  const cands = [];
  const sameSortNouns = (noun) => theme.nouns.filter((n) => n.sort === noun.sort);
  const visitNbar = (nbar, propWeight = 2.5) => {
    const ns = sameSortNouns(nbar.noun);
    if (ns.length >= 2) cands.push({ kind: 'noun', node: nbar, field: 'noun', answer: nbar.noun, options: ns, weight: 1 });
    for (const m of nbar.mods) {
      if (m.k === 'prop') cands.push({ kind: 'prop', node: m, field: 'form', answer: m.form, options: propForms(m.form, nbar.noun.sort), weight: propWeight, attr: true });
      if (m.k === 'rel') {
        cands.push({ kind: 'rel', node: m, field: 'form', answer: m.form, options: relForms(m.form, nbar.noun.sort, m.obj), weight: 2.5 });
        visitNP(m.obj);
      }
    }
  };
  const visitNP = (np) => {
    if (np.k === 'name') {
      const cs = theme.names.filter((c) => c.sort === np.c.sort);
      if (cs.length >= 2) cands.push({ kind: 'name', node: np, field: 'c', answer: np.c, options: cs, weight: 1.2 });
      return;
    }
    cands.push({ kind: 'det', node: np, field: 'det', answer: np.det, options: ['every', 'some', 'dono'], weight: 3.5 });
    visitNbar(np.nbar);
  };
  const npSort = (np) => (np.k === 'name' ? np.c.sort : np.nbar.noun.sort);
  const propForms = (form, sort) => {
    const ps = theme.props.filter((p) => p.sorts.includes(sort));
    const out = [form, { p: form.p, pol: !form.pol }];
    for (const p of ps) if (p !== form.p) { out.push({ p, pol: form.pol }); out.push({ p, pol: !form.pol }); }
    return out;
  };
  const isForms = (form) => {
    const ns = theme.nouns.filter((n) => n.sort === form.noun.sort);
    const out = [form, { noun: form.noun, pol: !form.pol }];
    for (const n of ns) if (n !== form.noun) out.push({ noun: n, pol: form.pol });
    return out;
  };
  const relForms = (form, subjSort, obj) => {
    const objSort = npSort(obj);
    const fits = (r, voice) => (voice === 'act'
      ? r.subj.includes(subjSort) && r.objSorts.includes(objSort)
      : !!r.pass && r.objSorts.includes(subjSort) && r.subj.includes(objSort));
    const out = [form, { ...form, pol: !form.pol }];
    const other = form.voice === 'act' ? 'pass' : 'act';
    if (fits(form.r, other)) out.push({ ...form, voice: other });
    for (const r of theme.rels) if (r !== form.r && fits(r, form.voice)) out.push({ ...form, r });
    return out;
  };
  const visitVP = (vp, subjSort) => {
    if (vp.k === 'prop') cands.push({ kind: 'prop', node: vp, field: 'form', answer: vp.form, options: propForms(vp.form, subjSort), weight: 3 });
    if (vp.k === 'is') cands.push({ kind: 'is', node: vp, field: 'form', answer: vp.form, options: isForms(vp.form), weight: 2 });
    if (vp.k === 'trans') {
      cands.push({ kind: 'trans', node: vp, field: 'form', answer: vp.form, options: relForms(vp.form, subjSort, vp.obj), weight: 3 });
      visitNP(vp.obj);
    }
  };
  const visitS = (s) => {
    switch (s.k) {
      case 'basic': visitNP(s.subj); visitVP(s.vp, npSort(s.subj)); return;
      case 'scrambled': {
        visitNP(s.obj); visitNP(s.subj);
        const subjSort = npSort(s.subj); const objSort = npSort(s.obj);
        const opts = [s.form, { ...s.form, pol: !s.form.pol }];
        for (const r of theme.rels) if (r !== s.form.r && r.subj.includes(subjSort) && r.objSorts.includes(objSort)) opts.push({ ...s.form, r });
        cands.push({ kind: 'scrambled', node: s, field: 'form', answer: s.form, options: opts, weight: 2 });
        return;
      }
      case 'exist':
        cands.push({ kind: 'ex', node: s, field: 'ex', answer: s.ex, options: ['aff', 'neg'], weight: 3, sort: s.nbar.noun.sort });
        visitNbar(s.nbar, 3);
        return;
      case 'only':
        visitNbar(s.nbar); visitVP(s.vp, s.nbar.noun.sort);
        return;
      case 'notall':
        cands.push({ kind: 'notall', node: s, field: 'on', answer: s.on, options: [true, false], weight: 3 });
        visitS(s.s);
        return;
      case 'bin':
        cands.push({ kind: 'op', node: s, field: 'op', answer: s.op, options: ['imp', 'or', 'and'], weight: 3 });
        visitS(s.a); visitS(s.b);
        return;
      default:
    }
  };
  visitS(plan);
  return cands;
}

function nlOptionLabel(cand, v) {
  switch (cand.kind) {
    case 'det': return DET_LABEL[v];
    case 'noun': return v.ja;
    case 'name': return v.ja;
    case 'prop': return formLabel('prop', v, { attr: !!cand.attr });
    case 'is': return formLabel('is', v);
    case 'rel': case 'trans': case 'scrambled': return formLabel(cand.kind, v);
    case 'ex': return exLabel(v, cand.sort);
    case 'notall': return v ? 'わけではない' : '（なし）';
    case 'op': return OP_LABEL[v];
    default: return String(v);
  }
}

// ---------------------------------------------------------------- 穴を選んで検証する

function dedupeOptions(options) {
  const seen = new Set();
  return options.filter((o) => { const k = optionKey(o); if (seen.has(k)) return false; seen.add(k); return true; });
}

/**
 * 候補から穴を k 個選ぶ。各穴について「正解以外のある選択肢で非同値になる」ことを確かめ、
 * 自明な穴は捨てて別の候補を使う。
 * evalWith(fills) は穴 → 値の対応から論理式を作る関数。
 */
function chooseSlots(rng, cands, k, target, evalWith, assign) {
  const chosen = [];
  const order = rng.sampleWeighted(cands, (c) => c.weight, cands.length);
  for (const c of order) {
    if (chosen.length >= k) break;
    if (chosen.some((d) => d.node === c.node && d.field === c.field)) continue;
    // 否定の余地の穴は 1 問に 1 つまで
    if (c.wrap && chosen.some((d) => d.wrap)) continue;
    c.options = dedupeOptions(c.options);
    if (c.options.length < 2) continue;
    const id = chosen.length;
    const trial = { ...c, id };
    assign(trial);
    // 他の穴は正解、この穴だけ別の値
    const base = Object.fromEntries([...chosen, trial].map((d) => [d.id, d.answer]));
    const verdicts = trial.options.map((o) => {
      if (optionKey(o) === optionKey(c.answer)) return true;
      return decideEquivalence(target, evalWith({ ...base, [id]: o })).equivalent;
    });
    if (!verdicts.includes(false)) { assign(trial, true); continue; } // 自明な穴 → 取り消し
    trial.correctOptions = verdicts.map((v, i) => (v ? i : -1)).filter((i) => i >= 0);
    chosen.push(trial);
  }
  return chosen;
}

const CANONICAL_ORDER = new Set(['quant', 'conn', 'neg', 'det', 'op', 'ex', 'notall', 'term']);

/** 選択肢を最大 limit 個に絞り（正解は必ず残す）、表示順を決める */
function prepareOptions(rng, cand, limit) {
  const opts = dedupeOptions(cand.options);
  const ansKey = optionKey(cand.answer);
  let others = opts.filter((o) => optionKey(o) !== ansKey);
  if (others.length > limit - 1) others = rng.shuffle(others).slice(0, limit - 1);
  const keep = new Set([ansKey, ...others.map(optionKey)]);
  const kept = opts.filter((o) => keep.has(optionKey(o)));
  cand.options = CANONICAL_ORDER.has(cand.kind) ? kept : rng.shuffle(kept);
}

// ---------------------------------------------------------------- 本体

export function generateProblem({ seed, level = 1, mode = 'nl2f' }) {
  const rng = makeRng(seed);
  for (let attempt = 0; attempt < 200; attempt++) {
    const theme = rng.pick(THEMES);
    const cons = pickConstruction(rng, level);
    const b = new Builder(rng, theme);
    const plan = cons.build(b);
    if (!plan) continue;
    preferDono(plan);
    let target;
    try { target = semS(plan); } catch { continue; }
    if (!isSentence(target) || quantDepth(target) > 2) continue;
    if (hasRepeatedAtom(target)) continue; // 「空腹な客は空腹ではない」のような同語反復を避ける
    if (!isContingent(target)) continue;

    const vocab = themeVocab(theme);
    const base = {
      seed, level, mode,
      theme: { id: theme.id, name: theme.name },
      construction: cons.name,
      target,
      targetText: toString(target),
      legend: vocab.legend,
      consts: vocab.consts,
    };

    if (mode === 'write') {
      return { ...base, sentenceTokens: renderTokens(plan), sentence: renderText(plan), plan };
    }

    const k = BLANKS[level];
    if (mode === 'nl2f') {
      const tmpl = cloneFormula(target);
      const sig = signature(target);
      const usedConsts = [...sig.consts];
      const { cands, holder } = formulaSlotCandidates(tmpl, {
        unary: vocab.unary, binary: vocab.binary,
        consts: usedConsts.length ? usedConsts : [],
      }, { allowIff: level >= 3 });
      // 述語の選択肢は正解＋同じ項数のもの最大 3 つ
      for (const c of cands) prepareOptions(rng, c, 4);
      const assign = (slot, undo) => {
        if (undo) {
          if (slot.wrap) { slot.wrap.parent[slot.wrap.key] = slot.node.a; slot.node = slot.origNode; }
          else delete slot.node.slots[slot.field];
          return;
        }
        if (slot.wrap) { slot.origNode = slot.node; insertNegWrapper(slot); }
        slot.node.slots = { ...(slot.node.slots || {}), [slot.field]: slot.id };
      };
      const evalWith = (fills) => resolveTemplate(holder.root, fills);
      const chosen = chooseSlots(rng, cands, k, target, evalWith, assign);
      if (chosen.length < Math.min(k, 2)) continue;
      const slots = chosen.map((s) => ({
        id: s.id, kind: s.kind, answer: s.answer,
        options: s.options.map((o) => ({ value: o, label: OPTION_LABEL[s.kind](o) })),
        correctOptions: s.correctOptions,
      }));
      return {
        ...base,
        sentenceTokens: renderTokens(plan), sentence: renderText(plan),
        template: holder.root, slots, plan,
      };
    }

    if (mode === 'f2nl') {
      // 部分否定の穴を「なし」が正解の形で入れることがある
      let root = plan;
      if (plan.k === 'basic' && rng.next() < 0.25) root = { k: 'notall', on: false, s: plan };
      const cands = collectNLCandidates(root, theme);
      for (const c of cands) prepareOptions(rng, c, 5);
      const evalWith = (fills) => semS(root, fills);
      const assign = (slot, undo) => {
        if (undo) { delete slot.node.slots[slot.field]; return; }
        slot.node.slots = { ...(slot.node.slots || {}), [slot.field]: slot.id };
      };
      const kk = root !== plan ? Math.max(k, 2) : k;
      const chosen = chooseSlots(rng, cands, kk, target, evalWith, assign);
      if (chosen.length < Math.min(kk, 2)) continue;
      const slots = chosen.map((s) => ({
        id: s.id, kind: s.kind, answer: s.answer,
        options: s.options.map((o) => ({ value: o, label: nlOptionLabel(s, o) })),
        correctOptions: s.correctOptions,
      }));
      return {
        ...base,
        plan: root,
        sentence: renderText(root),
        slots,
      };
    }
    throw new Error(`unknown mode ${mode}`);
  }
  throw new Error('問題を生成できませんでした');
}

// ---------------------------------------------------------------- 採点

/** 解答（穴 → 選んだ選択肢の番号）から論理式を作る */
export function answerFormula(problem, choice) {
  const fills = {};
  for (const s of problem.slots) {
    const i = choice[s.id];
    if (i === undefined || i === null) throw new Error('未記入の空欄があります');
    fills[s.id] = s.options[i].value;
  }
  if (problem.mode === 'nl2f') return resolveTemplate(problem.template, fills);
  if (problem.mode === 'f2nl') return semS(problem.plan, fills);
  throw new Error('この形式では使いません');
}

export function fillsOf(problem, choice) {
  const fills = {};
  for (const s of problem.slots) {
    const i = choice[s.id];
    if (i !== undefined && i !== null) fills[s.id] = s.options[i].value;
  }
  return fills;
}

export function problemTokens(problem, choice) {
  const fills = fillsOf(problem, choice);
  if (problem.mode === 'nl2f') return templateTokens(problem.template, fills);
  if (problem.mode === 'f2nl') return renderTokens(problem.plan, fills);
  return null;
}

/** 解答の論理式を目標と比べる（決定手続き） */
export function grade(problem, formula) {
  const verdict = decideEquivalence(problem.target, formula);
  return { ...verdict, answer: formula, answerText: toString(formula) };
}
