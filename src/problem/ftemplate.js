// 論理式の「虫食い」テンプレート。
// 目標の論理式を複製し、穴にしたい場所に node.slots = { フィールド: スロット番号 } を付ける。
//   量化子:   フィールド 't'   値 'forall' | 'exists'
//   二項結合: フィールド 't'   値 'and' | 'or' | 'imp' | 'iff'
//   否定:     フィールド 'on'  値 true（¬ あり）| false（なし）
//   述語:     フィールド 'p'   値 述語記号
//   項:       フィールド 'a0', 'a1', … 値 項 {t:'var'|'const', n}

import { Atom, Not, isBinary, SYMBOL } from '../logic/syntax.js';

export function cloneFormula(f) {
  return JSON.parse(JSON.stringify(f));
}

function val(node, field, fills, dflt) {
  const id = node.slots?.[field];
  if (id === undefined || fills === null) return node[field] ?? dflt;
  return fills[id];
}

/** 穴を埋めて普通の論理式に戻す（fills===null なら正解で埋める） */
export function resolveTemplate(tn, fills = null) {
  const need = (v) => { if (v === undefined) throw new Error('未記入の空欄があります'); return v; };
  const go = (n) => {
    switch (n.t) {
      case 'not': {
        const on = need(val(n, 'on', fills, true));
        const a = go(n.a);
        return on ? Not(a) : a;
      }
      case 'atom':
        return Atom(need(val(n, 'p', fills)), n.args.map((a, i) => {
          const id = n.slots?.[`a${i}`];
          if (id === undefined || fills === null) return a;
          return need(fills[id]);
        }));
      case 'forall': case 'exists': case 'and': case 'or': case 'imp': case 'iff': {
        const t = need(val(n, 't', fills));
        if (t === 'forall' || t === 'exists') return { t, v: n.v, body: go(n.body) };
        return { t, a: go(n.a), b: go(n.b) };
      }
      default: return n;
    }
  };
  return go(tn);
}

export const OPTION_LABEL = {
  quant: (v) => SYMBOL[v],
  conn: (v) => SYMBOL[v],
  neg: (v) => (v ? '¬' : '（なし）'),
  pred: (v) => v,
  term: (v) => v.n,
};

/**
 * テンプレートを表示用トークン列にする。
 * slotInfo: スロット番号 → { kind }（ラベルの作り方に使う）
 */
export function templateTokens(tn, fills, slotInfo) {
  const toks = [];
  const text = (s) => toks.push({ text: s });
  const chip = (node, field, kind) => {
    const id = node.slots[field];
    const v = fills ? fills[id] : undefined;
    toks.push({ slot: id, label: v === undefined ? null : OPTION_LABEL[kind](v), kind: slotInfo?.[id]?.kind ?? kind });
  };
  const has = (n, f) => n.slots && n.slots[f] !== undefined;
  const isBin = (n) => isBinary(n);

  const go = (n, ctx) => {
    switch (n.t) {
      case 'not':
        if (has(n, 'on')) chip(n, 'on', 'neg'); else text('¬');
        go(n.a, 'unary');
        return;
      case 'atom':
        if (has(n, 'p')) chip(n, 'p', 'pred'); else text(n.p);
        if (n.args.length) {
          text('(');
          n.args.forEach((a, i) => {
            if (i) text(',');
            if (has(n, `a${i}`)) chip(n, `a${i}`, 'term'); else text(a.n);
          });
          text(')');
        }
        return;
      case 'forall': case 'exists':
        if (has(n, 't')) chip(n, 't', 'quant'); else text(SYMBOL[n.t]);
        text(n.v);
        if (isBin(n.body)) { text('('); go(n.body, 'quant'); text(')'); } else go(n.body, 'quant');
        return;
      default: {
        const wrap = !(ctx === 'top' || ctx === 'quant');
        if (wrap) text('(');
        go(n.a, 'bin');
        text(' ');
        if (has(n, 't')) chip(n, 't', 'conn'); else text(SYMBOL[n.t]);
        text(' ');
        go(n.b, 'bin');
        if (wrap) text(')');
      }
    }
  };
  go(tn, 'top');
  // 隣り合う文字列をまとめる
  const out = [];
  for (const t of toks) {
    const last = out[out.length - 1];
    if (t.text !== undefined && last && last.text !== undefined) last.text += t.text;
    else out.push({ ...t });
  }
  return out;
}

/**
 * 穴の候補を列挙する。
 * vocab: { unary: [記号], binary: [記号], consts: [記号] }
 * 返り値: [{ kind, node, field, answer, options, weight, wrap? }]
 *   wrap があるものは「否定の入る余地」の候補で、選ばれたら否定ノードを挿入する。
 */
export function formulaSlotCandidates(root, vocab, { allowIff = false } = {}) {
  const cands = [];
  const go = (n, parent, key, bound, underNot) => {
    switch (n.t) {
      case 'not':
        cands.push({ kind: 'neg', node: n, field: 'on', answer: true, options: [true, false], weight: 3 });
        go(n.a, n, 'a', bound, true);
        return;
      case 'atom': {
        const pool = n.args.length === 1 ? vocab.unary : n.args.length === 2 ? vocab.binary : [];
        if (pool.length >= 2) cands.push({ kind: 'pred', node: n, field: 'p', answer: n.p, options: pool, weight: 1.5 });
        n.args.forEach((a, i) => {
          const terms = [...bound.map((v) => ({ t: 'var', n: v })), ...vocab.consts.map((c) => ({ t: 'const', n: c }))];
          if (terms.length >= 2) cands.push({ kind: 'term', node: n, field: `a${i}`, answer: a, options: terms, weight: 2 });
        });
        if (!underNot) cands.push({ kind: 'neg', node: n, field: 'on', answer: false, options: [true, false], weight: 0.7, wrap: { parent, key } });
        return;
      }
      case 'forall': case 'exists':
        cands.push({ kind: 'quant', node: n, field: 't', answer: n.t, options: ['forall', 'exists'], weight: 3.5 });
        if (!underNot) cands.push({ kind: 'neg', node: n, field: 'on', answer: false, options: [true, false], weight: 0.7, wrap: { parent, key } });
        go(n.body, n, 'body', [...bound, n.v], false);
        return;
      default:
        if (isBinary(n)) {
          const ops = ['and', 'or', 'imp'];
          if (allowIff || n.t === 'iff') ops.push('iff');
          cands.push({ kind: 'conn', node: n, field: 't', answer: n.t, options: ops, weight: 3 });
          go(n.a, n, 'a', bound, false);
          go(n.b, n, 'b', bound, false);
        }
    }
  };
  const holder = { root };
  go(root, holder, 'root', [], false);
  return { cands, holder };
}

/** 否定の余地の候補を実際の否定ノード（on=false）として差し込む */
export function insertNegWrapper(cand) {
  const { parent, key } = cand.wrap;
  const wrapper = { t: 'not', on: false, a: cand.node };
  parent[key] = wrapper;
  cand.node = wrapper;
  return wrapper;
}
