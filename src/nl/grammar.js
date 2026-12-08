// 文の「設計図」（意味構造）と、そこから
//   (1) 述語論理式を合成する意味規則（モンタギュー流の一般化量化子）
//   (2) 日本語の文を組み立てる表層規則
//   (3) 設計図をランダムに組み立てる生成規則
// を与える。日本語と論理式は同じ設計図から作るので、両者は構成的に対応する。
// どのパーツを入れ替えても（穴埋めの選択肢を選んでも）、意味規則によって
// 対応する論理式が一意に決まる。
//
// 設計図の形:
//   S   := {k:'basic', subj:NP, vp:VP}
//        | {k:'scrambled', obj:NP, subj:NP, form:{r,pol}}   目的語を前に出した語順（目的語が広いスコープ）
//        | {k:'exist', nbar:Nbar, ex:'aff'|'neg'}            「〜がいる／〜はいない」
//        | {k:'only', nbar:Nbar, vp:VP, style:'dake'|'noha'} 「N だけが〜」「〜のは N だけである」
//        | {k:'notall', on:boolean, s:S}                     「〜わけではない」（部分否定）
//        | {k:'bin', op:'imp'|'or'|'and', a:S, b:S}
//   NP  := {k:'name', c} | {k:'q', det:'every'|'some'|'dono', nbar:Nbar}
//   Nbar:= {noun, mods:[{k:'prop', form:{p,pol}} | {k:'rel', form:{r,voice,pol}, obj:NP}]}
//   VP  := {k:'prop', form:{p,pol}} | {k:'is', form:{noun,pol}} | {k:'trans', form:{r,voice,pol}, obj:NP}
//
// 穴（スロット）は node.slots = { フィールド名: スロット番号 } で表す。
//
// 否定の作用域の約束: 述語の否定（〜ない）は常に一番狭い作用域を取る。
//   「すべての学生が眠くない」= ∀x(Student(x) → ¬Sleepy(x))（全部否定）
//   部分否定は「すべての学生が眠いわけではない」= ¬∀x(…) で表す。
// 量化子の作用域は語順どおり（日本語の作用域の固さ）：先に出た名詞句が広い作用域を取る。

import { Var, Const, Atom, Not, And, Or, Imp, Forall, Exists } from '../logic/syntax.js';
import { EXIST } from './lexicon.js';

export const VARS = ['x', 'y'];

// ---------------------------------------------------------------- 値の取り出し

/**
 * fills === null のときは設計図そのものの値（正解）を使う。
 * fills が与えられたとき、スロットになっているフィールドは fills の値を使う（未記入なら undefined）。
 */
export function valOf(node, field, fills) {
  const id = node.slots?.[field];
  if (id === undefined || fills === null || fills === undefined) return node[field];
  return fills[id];
}

// ---------------------------------------------------------------- 意味規則（設計図 → 論理式）

const lit = (a, pol) => (pol ? a : Not(a));
const conj = (xs) => xs.reduce((acc, x) => (acc ? And(acc, x) : x), null);

function need(v, what) {
  if (v === undefined) throw new Error(`未記入のスロット（${what}）`);
  return v;
}

function semNP(np, depth, k, F) {
  if (np.k === 'name') return k(Const(need(valOf(np, 'c', F), '固有名詞').sym), depth);
  if (depth >= VARS.length) throw new Error('量化の入れ子が深すぎます');
  const det = need(valOf(np, 'det', F), '限定詞');
  const v = VARS[depth];
  const restr = semNbar(np.nbar, Var(v), depth + 1, F);
  const body = k(Var(v), depth + 1);
  return det === 'some' ? Exists(v, And(restr, body)) : Forall(v, Imp(restr, body));
}

function relAtom(r, voice, subjT, objT) {
  return voice === 'pass' ? Atom(r.sym, [objT, subjT]) : Atom(r.sym, [subjT, objT]);
}

function semMod(m, t, depth, F) {
  const form = need(valOf(m, 'form', F), '修飾語');
  if (m.k === 'prop') return lit(Atom(form.p.sym, [t]), form.pol);
  return semNP(m.obj, depth, (o) => lit(relAtom(form.r, form.voice, t, o), form.pol), F);
}

function semNbar(nbar, t, depth, F) {
  const noun = need(valOf(nbar, 'noun', F), '名詞');
  return conj([Atom(noun.sym, [t]), ...nbar.mods.map((m) => semMod(m, t, depth, F))]);
}

function semVP(vp, t, depth, F) {
  const form = need(valOf(vp, 'form', F), '述語');
  switch (vp.k) {
    case 'prop': return lit(Atom(form.p.sym, [t]), form.pol);
    case 'is': return lit(Atom(form.noun.sym, [t]), form.pol);
    case 'trans': return semNP(vp.obj, depth, (o) => lit(relAtom(form.r, form.voice, t, o), form.pol), F);
    default: throw new Error(vp.k);
  }
}

export function semS(s, F = null, depth = 0) {
  switch (s.k) {
    case 'basic': return semNP(s.subj, depth, (t, d) => semVP(s.vp, t, d, F), F);
    case 'scrambled': {
      const form = need(valOf(s, 'form', F), '述語');
      return semNP(s.obj, depth, (o, d) => semNP(s.subj, d,
        (t) => lit(Atom(form.r.sym, [t, o]), form.pol), F), F);
    }
    case 'exist': {
      const ex = need(valOf(s, 'ex', F), '存在');
      const v = VARS[depth];
      const f = Exists(v, semNbar(s.nbar, Var(v), depth + 1, F));
      return ex === 'neg' ? Not(f) : f;
    }
    case 'only': {
      const v = VARS[depth];
      return Forall(v, Imp(semVP(s.vp, Var(v), depth + 1, F), semNbar(s.nbar, Var(v), depth + 1, F)));
    }
    case 'notall': {
      const on = need(valOf(s, 'on', F), '部分否定');
      const inner = semS(s.s, F, depth);
      return on ? Not(inner) : inner;
    }
    case 'bin': {
      const op = need(valOf(s, 'op', F), '接続');
      const a = semS(s.a, F, depth); const b = semS(s.b, F, depth);
      return op === 'imp' ? Imp(a, b) : op === 'or' ? Or(a, b) : And(a, b);
    }
    default: throw new Error(s.k);
  }
}

// ---------------------------------------------------------------- 表層規則（設計図 → 日本語）
//
// 出力はトークン列: { text } または { slot: 番号, label: 記入済みの表示 | null }
// 穴が未記入で助詞が決まらないところは「◯」を出す。

export const DET_LABEL = { every: 'すべての', some: 'ある', dono: 'どの' };
export const OP_LABEL = { imp: 'ならば、', or: 'か、または', and: '。そして、' };

export function formLabel(kind, form, opts = {}) {
  switch (kind) {
    case 'prop': return opts.attr ? (form.pol ? form.p.attrAff : form.p.attrNeg) : (form.pol ? form.p.aff : form.p.neg);
    case 'is': return `${form.noun.ja}${form.pol ? 'である' : 'ではない'}`;
    case 'rel': case 'trans': case 'scrambled': {
      const r = form.r;
      if (form.voice === 'pass') return form.pol ? r.pass : r.passNeg;
      return form.pol ? r.act : r.actNeg;
    }
    default: return '?';
  }
}

export function exLabel(ex, sort) {
  const [a, n] = EXIST[sort];
  return ex === 'neg' ? `は${n}` : `が${a}`;
}

class Out {
  constructor(F) { this.toks = []; this.F = F; }
  text(s) { if (s) this.toks.push({ text: s }); }
  /** フィールドの値を表示。スロットなら穴として出す */
  field(node, field, labelOf) {
    const id = node.slots?.[field];
    const v = valOf(node, field, this.F);
    if (id === undefined) { this.text(labelOf(v)); return; }
    this.toks.push({ slot: id, label: v === undefined ? null : labelOf(v) });
  }
}

function objParticle(form) {
  if (!form) return undefined;
  return form.voice === 'pass' ? 'に' : form.r.obj;
}

// 限定詞は関係節の後ろ・形容詞の前に置く:「花子を尊敬している すべての 勤勉な 学生」
function outNbar(o, nbar, emitDet = () => {}) {
  const rels = nbar.mods.filter((m) => m.k === 'rel');
  const props = nbar.mods.filter((m) => m.k === 'prop');
  for (const m of rels) {
    const form = valOf(m, 'form', o.F);
    outNPObj(o, m.obj, objParticle(form));
    o.field(m, 'form', (f) => formLabel('rel', f));
  }
  emitDet();
  for (const m of props) o.field(m, 'form', (f) => formLabel('prop', f, { attr: true }));
  o.field(nbar, 'noun', (n) => n.ja);
}

// embedded: true → 「が」, false → 「は」, null → 空欄しだいで決まらない（◯）
function outNPSubj(o, np, embedded) {
  const ga = embedded === null ? '◯' : embedded ? 'が' : 'は';
  if (np.k === 'name') {
    o.field(np, 'c', (c) => c.ja);
    o.text(ga);
    return;
  }
  const det = valOf(np, 'det', o.F);
  outNbar(o, np.nbar, () => o.field(np, 'det', (d) => DET_LABEL[d]));
  if (det === undefined) o.text('◯');
  else if (det === 'dono') o.text('も');
  else o.text(ga);
}

function outNPObj(o, np, particle) {
  if (np.k === 'name') {
    o.field(np, 'c', (c) => c.ja);
    o.text(particle ?? '◯');
    return;
  }
  const det = valOf(np, 'det', o.F);
  outNbar(o, np.nbar, () => o.field(np, 'det', (d) => DET_LABEL[d]));
  if (det === undefined || particle === undefined) o.text('◯');
  else if (det === 'dono') o.text(particle === 'を' ? 'も' : `${particle}も`);
  else o.text(particle);
}

function outVP(o, vp, attr = false) {
  if (vp.k === 'trans') {
    const form = valOf(vp, 'form', o.F);
    outNPObj(o, vp.obj, objParticle(form));
    o.field(vp, 'form', (f) => formLabel('trans', f));
    return;
  }
  o.field(vp, 'form', (f) => formLabel(vp.k, f, { attr }));
}

function outS(o, s, embedded) {
  switch (s.k) {
    case 'basic':
      outNPSubj(o, s.subj, embedded);
      outVP(o, s.vp);
      return;
    case 'scrambled': {
      const form = valOf(s, 'form', o.F);
      outNPObj(o, s.obj, form ? form.r.obj : undefined);
      o.text('、');
      outNPSubj(o, s.subj, true);
      o.field(s, 'form', (f) => formLabel('scrambled', f));
      return;
    }
    case 'exist': {
      outNbar(o, s.nbar);
      const sort = valOf(s.nbar, 'noun', o.F)?.sort ?? s.nbar.noun.sort;
      o.field(s, 'ex', (e) => exLabel(e, sort));
      return;
    }
    case 'only':
      if (s.style === 'dake') {
        outNbar(o, s.nbar);
        o.text('だけが');
        outVP(o, s.vp);
      } else {
        outVP(o, s.vp);
        o.text('のは');
        outNbar(o, s.nbar);
        o.text('だけである');
      }
      return;
    case 'notall':
      outS(o, s.s, true);
      if (s.slots?.on !== undefined) o.field(s, 'on', (v) => (v ? 'わけではない' : NONE));
      else if (s.on) o.text('わけではない');
      return;
    case 'bin': {
      // 「A ならば B」「A か、または B」では A の主語に「が」、「A。そして、B」では「は」
      const op = valOf(s, 'op', o.F);
      outS(o, s.a, op === undefined ? null : op !== 'and');
      o.field(s, 'op', (v) => OP_LABEL[v]);
      outS(o, s.b, false);
      return;
    }
    default: throw new Error(s.k);
  }
}

/** 設計図を日本語のトークン列にする。F===null なら穴を作らず正解で埋めた文。 */
export function renderTokens(s, F = null) {
  const o = new Out(F);
  outS(o, s, false);
  o.text('。');
  return o.toks;
}

export const NONE = '（なし）';

export function renderText(s, F = null) {
  return renderTokens(s, F)
    .map((t) => (t.text !== undefined ? t.text : t.label === NONE ? '' : (t.label ?? '＿＿')))
    .join('');
}

// ---------------------------------------------------------------- 生成規則（ランダムに設計図を組む）

export class Builder {
  constructor(rng, theme) { this.rng = rng; this.th = theme; }
  pick(xs) { return this.rng.pick(xs); }
  chance(p) { return this.rng.next() < p; }

  nounsOf(sorts) { return this.th.nouns.filter((n) => sorts.includes(n.sort)); }
  propsFor(sort) { return this.th.props.filter((p) => p.sorts.includes(sort)); }
  relsFrom(sort) { return this.th.rels.filter((r) => r.subj.includes(sort)); }
  relsTo(sort) { return this.th.rels.filter((r) => r.objSorts.includes(sort) && r.pass); }
  namesOf(sort, except = []) { return this.th.names.filter((c) => c.sort === sort && !except.includes(c)); }

  pol(pNeg = 0.35) { return !this.chance(pNeg); }
  det(allowDono = true) {
    const r = this.rng.next();
    if (r < 0.45) return 'every';
    if (r < 0.85 || !allowDono) return 'some';
    return 'dono';
  }

  /** 名詞句の核。withProp なら性質の修飾語を付けることがある */
  nbar(noun, { propMod = 0 } = {}) {
    const mods = [];
    const ps = this.propsFor(noun.sort);
    if (ps.length && this.chance(propMod)) mods.push({ k: 'prop', form: { p: this.pick(ps), pol: this.pol(0.25) } });
    return { noun, mods };
  }

  qNP(noun, det, opts) { return { k: 'q', det, nbar: this.nbar(noun, opts) }; }
  nameNP(c) { return { k: 'name', c }; }

  /** 主語の種類 sort に合う単純な述語（性質 or 「〜である」） */
  simpleVP(sort, exceptNoun) {
    const ps = this.propsFor(sort);
    const others = this.nounsOf([sort]).filter((n) => n !== exceptNoun);
    if (others.length && (!ps.length || this.chance(0.25))) {
      return { k: 'is', form: { noun: this.pick(others), pol: this.pol() } };
    }
    return { k: 'prop', form: { p: this.pick(ps), pol: this.pol() } };
  }

  /** 主語に性質を持てる名詞を選ぶ */
  subjectNoun() {
    return this.pick(this.th.nouns.filter((n) => this.propsFor(n.sort).length));
  }

  /** 他動詞文の部品: 主語の種類 → (関係, 態, 目的語の種類) */
  transFrame(subjSort, { allowPass = true } = {}) {
    const frames = [];
    for (const r of this.th.rels) {
      if (r.subj.includes(subjSort)) for (const os of r.objSorts) frames.push({ r, voice: 'act', objSort: os });
      if (allowPass && r.pass && r.objSorts.includes(subjSort)) for (const as of r.subj) frames.push({ r, voice: 'pass', objSort: as });
    }
    const act = frames.filter((f) => f.voice === 'act');
    const pas = frames.filter((f) => f.voice === 'pass');
    if (pas.length && (!act.length || this.chance(0.3))) return this.pick(pas);
    return act.length ? this.pick(act) : null;
  }

  /** 目的語の名詞句 */
  objNP(sort, { quant = 0.7, exceptName = [], dono = true, propMod = 0 } = {}) {
    const names = this.namesOf(sort, exceptName);
    const nouns = this.nounsOf([sort]);
    if (nouns.length && (!names.length || this.chance(quant))) {
      return this.qNP(this.pick(nouns), this.det(dono), { propMod });
    }
    return names.length ? this.nameNP(this.pick(names)) : null;
  }

  sortsWithNames() { return [...new Set(this.th.names.map((c) => c.sort))]; }
}

/** 名前を主語にした単純な文（命題論理の材料） */
function nameSentence(b, except = []) {
  const sorts = b.sortsWithNames().filter((s) => b.propsFor(s).length);
  const sort = b.pick(sorts);
  const c = b.pick(b.namesOf(sort, except));
  return { k: 'basic', subj: b.nameNP(c), vp: b.simpleVP(sort) };
}

// 構文規則の一覧（レベル別）。各規則は Builder を受け取り設計図を返す（作れなければ null）。
export const CONSTRUCTIONS = {
  // ---- レベル 1: 1 項述語、量化子 1 つ
  qProp: { level: 1, build(b) {
    const n = b.subjectNoun();
    return { k: 'basic', subj: b.qNP(n, b.det(), { propMod: 0.35 }), vp: b.simpleVP(n.sort, n) };
  } },
  exist: { level: 1, build(b) {
    const n = b.subjectNoun();
    const nbar = b.nbar(n, { propMod: 1 });
    return { k: 'exist', nbar, ex: b.chance(0.4) ? 'neg' : 'aff' };
  } },
  only: { level: 1, build(b) {
    const n = b.subjectNoun();
    const ps = b.propsFor(n.sort);
    return { k: 'only', nbar: { noun: n, mods: [] }, vp: { k: 'prop', form: { p: b.pick(ps), pol: true } }, style: b.chance(0.5) ? 'dake' : 'noha' };
  } },
  notAll: { level: 1, build(b) {
    const n = b.subjectNoun();
    return { k: 'notall', on: true, s: { k: 'basic', subj: b.qNP(n, 'every', { propMod: 0.2 }), vp: b.simpleVP(n.sort, n) } };
  } },
  names: { level: 1, build(b) {
    const a = nameSentence(b);
    const bb = nameSentence(b, [a.subj.c]);
    return { k: 'bin', op: b.pick(['imp', 'imp', 'or', 'and']), a, b: bb };
  } },
  // ---- レベル 2: 2 項関係、量化子 2 つまで
  transQ: { level: 2, build(b) {
    const subjNoun = b.pick(b.th.nouns);
    const fr = b.transFrame(subjNoun.sort);
    if (!fr) return null;
    const subjIsName = b.namesOf(subjNoun.sort).length && b.chance(0.3);
    const subj = subjIsName ? b.nameNP(b.pick(b.namesOf(subjNoun.sort))) : b.qNP(subjNoun, b.det());
    const obj = b.objNP(fr.objSort, { quant: subjIsName ? 1 : 0.6, exceptName: subjIsName ? [subj.c] : [] });
    if (!obj) return null;
    return { k: 'basic', subj, vp: { k: 'trans', form: { r: fr.r, voice: fr.voice, pol: b.pol(0.3) }, obj } };
  } },
  existRel: { level: 2, build(b) {
    const n = b.pick(b.th.nouns);
    const fr = b.transFrame(n.sort);
    if (!fr) return null;
    const obj = b.objNP(fr.objSort, { quant: 0.4 });
    if (!obj) return null;
    return { k: 'exist', nbar: { noun: n, mods: [{ k: 'rel', form: { r: fr.r, voice: fr.voice, pol: b.pol(0.2) }, obj }] }, ex: b.chance(0.35) ? 'neg' : 'aff' };
  } },
  onlyRel: { level: 2, build(b) {
    const n = b.pick(b.th.nouns);
    const fr = b.transFrame(n.sort);
    if (!fr) return null;
    const names = b.namesOf(fr.objSort);
    if (!names.length) return null;
    const vp = { k: 'trans', form: { r: fr.r, voice: fr.voice, pol: true }, obj: b.nameNP(b.pick(names)) };
    return { k: 'only', nbar: { noun: n, mods: [] }, vp, style: b.chance(0.5) ? 'dake' : 'noha' };
  } },
  condQ: { level: 2, build(b) {
    const n = b.subjectNoun();
    const names = b.namesOf(n.sort);
    if (!names.length) return null;
    const ps = b.propsFor(n.sort);
    const p = b.pick(ps);
    const a = { k: 'basic', subj: b.qNP(n, b.pick(['every', 'some']), {}), vp: { k: 'prop', form: { p, pol: b.pol(0.2) } } };
    const c = b.pick(names);
    const bb = { k: 'basic', subj: b.nameNP(c), vp: b.chance(0.5) ? { k: 'prop', form: { p: b.pick(ps), pol: b.pol() } } : { k: 'is', form: { noun: n, pol: b.pol() } } };
    return { k: 'bin', op: 'imp', a, b: bb };
  } },
  // ---- レベル 3: 関係節・語順によるスコープ・部分否定の組み合わせ
  relSubj: { level: 3, build(b) {
    const n = b.pick(b.th.nouns);
    const fr = b.transFrame(n.sort);
    if (!fr) return null;
    const modObj = b.objNP(fr.objSort, { quant: 0.6, dono: false });
    if (!modObj) return null;
    const nbar = { noun: n, mods: [{ k: 'rel', form: { r: fr.r, voice: fr.voice, pol: b.pol(0.2) }, obj: modObj }] };
    let vp;
    if (b.propsFor(n.sort).length && b.chance(0.6)) vp = { k: 'prop', form: { p: b.pick(b.propsFor(n.sort)), pol: b.pol() } };
    else {
      const f2 = b.transFrame(n.sort);
      const o2 = f2 && b.objNP(f2.objSort, { quant: 0.5 });
      if (!o2) return null;
      vp = { k: 'trans', form: { r: f2.r, voice: f2.voice, pol: b.pol(0.3) }, obj: o2 };
    }
    return { k: 'basic', subj: { k: 'q', det: b.pick(['every', 'every', 'some']), nbar }, vp };
  } },
  scrambled: { level: 3, build(b) {
    const subjNoun = b.pick(b.th.nouns);
    const fr = b.transFrame(subjNoun.sort, { allowPass: false });
    if (!fr) return null;
    const objNouns = b.nounsOf([fr.objSort]);
    if (!objNouns.length) return null;
    const obj = b.qNP(b.pick(objNouns), b.pick(['some', 'some', 'every']));
    const subj = b.qNP(subjNoun, b.pick(['every', 'every', 'some']));
    return { k: 'scrambled', obj, subj, form: { r: fr.r, pol: b.pol(0.2), voice: 'act' } };
  } },
  notAllTrans: { level: 3, build(b) {
    const subjNoun = b.pick(b.th.nouns);
    const fr = b.transFrame(subjNoun.sort);
    if (!fr) return null;
    const obj = b.objNP(fr.objSort, { quant: 0.8, dono: false });
    if (!obj) return null;
    return { k: 'notall', on: true, s: { k: 'basic', subj: b.qNP(subjNoun, 'every'), vp: { k: 'trans', form: { r: fr.r, voice: fr.voice, pol: true }, obj } } };
  } },
  existRelQ: { level: 3, build(b) {
    const n = b.pick(b.th.nouns);
    const fr = b.transFrame(n.sort);
    if (!fr) return null;
    const objNouns = b.nounsOf([fr.objSort]);
    if (!objNouns.length) return null;
    const obj = b.qNP(b.pick(objNouns), b.pick(['every', 'dono']), { propMod: 0.3 });
    const pol = obj.det === 'dono' ? b.pol(0.5) : true;
    return { k: 'exist', nbar: { noun: n, mods: [{ k: 'rel', form: { r: fr.r, voice: fr.voice, pol }, obj }] }, ex: b.chance(0.3) ? 'neg' : 'aff' };
  } },
  transBothQ: { level: 3, build(b) {
    const subjNoun = b.pick(b.th.nouns);
    const fr = b.transFrame(subjNoun.sort);
    if (!fr) return null;
    const objNouns = b.nounsOf([fr.objSort]);
    if (!objNouns.length) return null;
    const subj = b.qNP(subjNoun, b.det(), { propMod: 0.4 });
    const obj = b.qNP(b.pick(objNouns), b.det(), { propMod: 0.4 });
    return { k: 'basic', subj, vp: { k: 'trans', form: { r: fr.r, voice: fr.voice, pol: b.pol(0.3) }, obj } };
  } },
};

/**
 * 「すべての N … ない」は全部否定・部分否定の両方に読まれうるので、生成する文では
 * 否定の述語の直接の項になる「すべての」を「どの N も」に言い換える（意味は同じ）。
 * 部分否定「〜わけではない」の中はそのまま。
 */
export function preferDono(s) {
  const negForm = (f) => f && f.pol === false;
  const fixNP = (np, neg) => { if (np.k === 'q' && np.det === 'every' && neg) np.det = 'dono'; if (np.k === 'q') fixNbar(np.nbar); };
  const fixNbar = (nbar) => { for (const m of nbar.mods) if (m.k === 'rel') fixNP(m.obj, negForm(m.form)); };
  const fixVP = (vp) => { if (vp.k === 'trans') fixNP(vp.obj, negForm(vp.form)); };
  const go = (t, inNotAll) => {
    switch (t.k) {
      case 'basic':
        fixNP(t.subj, !inNotAll && (vp => vp.k !== 'trans' && negForm(vp.form))(t.vp));
        fixVP(t.vp);
        return;
      case 'scrambled': fixNP(t.subj, negForm(t.form)); fixNP(t.obj, false); return;
      case 'exist': case 'only': fixNbar(t.nbar); if (t.vp) fixVP(t.vp); return;
      case 'notall': go(t.s, true); return;
      case 'bin': go(t.a, inNotAll); go(t.b, inNotAll); return;
      default:
    }
  };
  go(s, false);
  return s;
}

export function constructionsFor(level) {
  return Object.entries(CONSTRUCTIONS).filter(([, c]) => c.level === level).map(([name, c]) => ({ name, ...c }));
}
