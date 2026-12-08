// 一階述語論理（等号なし・関数記号なし）の抽象構文と、その表示・構文解析。
//
// 項:   { t: 'var', n }  |  { t: 'const', n }
// 論理式:
//   { t: 'atom', p, args }           述語記号 p と項の列（0 項も可）
//   { t: 'not', a }
//   { t: 'and' | 'or' | 'imp' | 'iff', a, b }
//   { t: 'forall' | 'exists', v, body }
//   { t: 'true' } | { t: 'false' }

export const Var = (n) => ({ t: 'var', n });
export const Const = (n) => ({ t: 'const', n });
export const Atom = (p, args = []) => ({ t: 'atom', p, args });
export const Not = (a) => ({ t: 'not', a });
export const And = (a, b) => ({ t: 'and', a, b });
export const Or = (a, b) => ({ t: 'or', a, b });
export const Imp = (a, b) => ({ t: 'imp', a, b });
export const Iff = (a, b) => ({ t: 'iff', a, b });
export const Forall = (v, body) => ({ t: 'forall', v, body });
export const Exists = (v, body) => ({ t: 'exists', v, body });
export const True = { t: 'true' };
export const False = { t: 'false' };

export const BINARY = ['and', 'or', 'imp', 'iff'];
export const QUANT = ['forall', 'exists'];

export const SYMBOL = {
  and: '∧', or: '∨', imp: '→', iff: '↔', not: '¬', forall: '∀', exists: '∃',
};

export function isBinary(f) { return BINARY.includes(f.t); }
export function isQuant(f) { return QUANT.includes(f.t); }

/** 自由変数の集合 */
export function freeVars(f, bound = new Set(), out = new Set()) {
  switch (f.t) {
    case 'atom':
      for (const a of f.args) if (a.t === 'var' && !bound.has(a.n)) out.add(a.n);
      return out;
    case 'not': return freeVars(f.a, bound, out);
    case 'and': case 'or': case 'imp': case 'iff':
      freeVars(f.a, bound, out); return freeVars(f.b, bound, out);
    case 'forall': case 'exists': {
      const nb = new Set(bound); nb.add(f.v);
      return freeVars(f.body, nb, out);
    }
    default: return out;
  }
}

export function isSentence(f) { return freeVars(f).size === 0; }

/** 量化子の入れ子の深さ */
export function quantDepth(f) {
  switch (f.t) {
    case 'not': return quantDepth(f.a);
    case 'and': case 'or': case 'imp': case 'iff':
      return Math.max(quantDepth(f.a), quantDepth(f.b));
    case 'forall': case 'exists': return 1 + quantDepth(f.body);
    default: return 0;
  }
}

/** 使われている変数名（束縛・自由とも） */
export function variableNames(f, out = new Set()) {
  switch (f.t) {
    case 'atom': for (const a of f.args) if (a.t === 'var') out.add(a.n); return out;
    case 'not': return variableNames(f.a, out);
    case 'and': case 'or': case 'imp': case 'iff':
      variableNames(f.a, out); return variableNames(f.b, out);
    case 'forall': case 'exists': out.add(f.v); return variableNames(f.body, out);
    default: return out;
  }
}

/** シグネチャ: 述語記号 → 項数, 定数記号の集合 */
export function signature(f, sig = { preds: new Map(), consts: new Set() }) {
  switch (f.t) {
    case 'atom': {
      const prev = sig.preds.get(f.p);
      if (prev !== undefined && prev !== f.args.length) {
        throw new LogicError(`述語 ${f.p} の項数が一致しません（${prev} と ${f.args.length}）`);
      }
      sig.preds.set(f.p, f.args.length);
      for (const a of f.args) if (a.t === 'const') sig.consts.add(a.n);
      return sig;
    }
    case 'not': return signature(f.a, sig);
    case 'and': case 'or': case 'imp': case 'iff':
      signature(f.a, sig); return signature(f.b, sig);
    case 'forall': case 'exists': return signature(f.body, sig);
    default: return sig;
  }
}

export class LogicError extends Error {}

/**
 * 量化の深さに応じて束縛変数を付け替える（深さ1 → x, 深さ2 → y, …）。
 * 文（閉論理式）であれば意味は変わらない。量化の深さが 2 以下の文は
 * これで 2 変数論理 FO² に入ることが保証される。
 */
export function canonicalizeVars(f, names = ['x', 'y', 'z', 'u', 'v', 'w']) {
  const go = (g, depth, env) => {
    switch (g.t) {
      case 'atom':
        return Atom(g.p, g.args.map((a) => (a.t === 'var' && env.has(a.n) ? Var(env.get(a.n)) : a)));
      case 'not': return Not(go(g.a, depth, env));
      case 'and': case 'or': case 'imp': case 'iff':
        return { t: g.t, a: go(g.a, depth, env), b: go(g.b, depth, env) };
      case 'forall': case 'exists': {
        const nv = depth < names.length ? names[depth] : `v${depth}`;
        const ne = new Map(env); ne.set(g.v, nv);
        return { t: g.t, v: nv, body: go(g.body, depth + 1, ne) };
      }
      default: return g;
    }
  };
  return go(f, 0, new Map());
}

export function equalFormula(f, g) {
  return JSON.stringify(f) === JSON.stringify(g);
}

// ---------------------------------------------------------------- 表示

const PREC = { iff: 1, imp: 2, or: 3, and: 4 };

export function termToString(t) { return t.n; }

/**
 * 論理式を文字列にする。
 * 量化子の本体が二項結合なら「∀x(…)」と括弧で包む。二項結合の中の二項結合は
 * 学習者に読みやすいよう常に括弧で包む（優先順位に頼らない）。
 */
export function toString(f, opts = {}) {
  const sym = opts.ascii
    ? { and: '&', or: '|', imp: '->', iff: '<->', not: '~', forall: 'forall ', exists: 'exists ' }
    : SYMBOL;
  const go = (g, ctx) => {
    switch (g.t) {
      case 'true': return '⊤';
      case 'false': return '⊥';
      case 'atom':
        return g.args.length ? `${g.p}(${g.args.map(termToString).join(',')})` : g.p;
      case 'not': return sym.not + go(g.a, 'unary');
      case 'forall': case 'exists': {
        const head = sym[g.t] + g.v + (opts.ascii ? '.' : '');
        const body = go(g.body, 'quant');
        return head + (isBinary(g.body) ? `(${body})` : body);
      }
      default: {
        const s = `${go(g.a, 'bin')} ${sym[g.t]} ${go(g.b, 'bin')}`;
        return ctx === 'top' || ctx === 'quant' ? s : `(${s})`;
      }
    }
  };
  return go(f, 'top');
}

// ---------------------------------------------------------------- 構文解析

const VAR_NAMES = /^[u-z]$|^[u-z][0-9']*$/;

export function isVariableName(name) { return VAR_NAMES.test(name); }

function tokenize(src) {
  const toks = [];
  const rules = [
    [/^\s+/, null],
    [/^(∀|\\forall(?!\w)|forall(?!\w)|all(?!\w)|A(?=[u-z](?!\w)))/, 'forall'],
    [/^(∃|\\exists(?!\w)|exists(?!\w)|ex(?!\w)|E(?=[u-z](?!\w)))/, 'exists'],
    [/^(<->|<=>|↔|⇔|≡|iff(?!\w))/, 'iff'],
    [/^(->|=>|→|⇒|⊃|imp(?!\w))/, 'imp'],
    [/^(¬|~|!|not(?!\w))/, 'not'],
    [/^(∧|&&|&|\/\\|\^|and(?!\w))/, 'and'],
    [/^(∨|\|\||\||\\\/|or(?!\w))/, 'or'],
    [/^\(/, '('], [/^\)/, ')'], [/^,/, ','], [/^[.:]/, 'dot'],
    [/^[A-Za-z_][A-Za-z0-9_']*/, 'id'],
  ];
  let i = 0;
  while (i < src.length) {
    const rest = src.slice(i);
    let matched = false;
    const last = toks[toks.length - 1];
    if (last && (last.kind === 'forall' || last.kind === 'exists')) {
      // 量化子の直後は変数名 1 文字（＋数字・プライム）として読む: ∀xP(x) を許す
      const m = rest.match(/^\s*([u-z][0-9']*)/);
      if (m) { toks.push({ kind: 'id', text: m[1], pos: i }); i += m[0].length; continue; }
    }
    for (const [re, kind] of rules) {
      const m = rest.match(re);
      if (m) {
        if (kind) toks.push({ kind, text: m[0], pos: i });
        i += m[0].length; matched = true; break;
      }
    }
    if (!matched) throw new LogicError(`位置 ${i + 1} の文字「${src[i]}」を解釈できません`);
  }
  toks.push({ kind: 'eof', text: '', pos: src.length });
  return toks;
}

/**
 * 論理式の構文解析。
 *  - 量化子は直後の単項（原子式・否定・括弧・量化式）に掛かる。「∀x.」のように
 *    点を置くと右端まで掛かる。
 *  - u〜z で始まる名前は変数、それ以外の小文字で始まる名前は定数。
 *  - 優先順位: ¬ > ∧ > ∨ > → > ↔（→ は右結合）
 */
export function parse(src) {
  const toks = tokenize(src);
  let k = 0;
  const peek = () => toks[k];
  const next = () => toks[k++];
  const expect = (kind, what) => {
    const t = next();
    if (t.kind !== kind) throw new LogicError(`位置 ${t.pos + 1}: ${what} が必要です（「${t.text || '終端'}」があります）`);
    return t;
  };
  const scope = [];

  const pIff = () => {
    let a = pImp();
    while (peek().kind === 'iff') { next(); a = Iff(a, pImp()); }
    return a;
  };
  const pImp = () => {
    const a = pOr();
    if (peek().kind === 'imp') { next(); return Imp(a, pImp()); }
    return a;
  };
  const pOr = () => {
    let a = pAnd();
    while (peek().kind === 'or') { next(); a = Or(a, pAnd()); }
    return a;
  };
  const pAnd = () => {
    let a = pUnary();
    while (peek().kind === 'and') { next(); a = And(a, pUnary()); }
    return a;
  };
  const pTerm = () => {
    const t = expect('id', '項（変数または定数）');
    if (scope.includes(t.text)) return Var(t.text);
    if (isVariableName(t.text)) throw new LogicError(`変数 ${t.text} が量化子で束縛されていません`);
    if (/^[A-Z]/.test(t.text)) throw new LogicError(`定数 ${t.text} は小文字で始めてください`);
    return Const(t.text);
  };
  const pUnary = () => {
    const t = peek();
    if (t.kind === 'not') { next(); return Not(pUnary()); }
    if (t.kind === 'forall' || t.kind === 'exists') {
      next();
      const v = expect('id', '変数名').text;
      if (!isVariableName(v)) throw new LogicError(`「${v}」は変数名として使えません（u〜z を使ってください）`);
      scope.push(v);
      let body;
      if (peek().kind === 'dot') { next(); body = pIff(); } else body = pUnary();
      scope.pop();
      return { t: t.kind, v, body };
    }
    if (t.kind === '(') { next(); const f = pIff(); expect(')', '「)」'); return f; }
    if (t.kind === 'id') {
      next();
      if (/^(true|⊤)$/i.test(t.text)) return True;
      if (/^(false|⊥)$/i.test(t.text)) return False;
      if (!/^[A-Z]/.test(t.text)) throw new LogicError(`位置 ${t.pos + 1}: 述語記号 ${t.text} は大文字で始めてください`);
      const args = [];
      if (peek().kind === '(') {
        next();
        args.push(pTerm());
        while (peek().kind === ',') { next(); args.push(pTerm()); }
        expect(')', '「)」');
      }
      return Atom(t.text, args);
    }
    throw new LogicError(`位置 ${t.pos + 1}: 論理式が必要です（「${t.text || '終端'}」があります）`);
  };

  const f = pIff();
  if (peek().kind !== 'eof') throw new LogicError(`位置 ${peek().pos + 1}: 余分な「${peek().text}」があります`);
  return f;
}
