// 節形式への変換：否定標準形 → 変数の付け替え → スコーレム化 → 連言標準形。
// 充足可能性を保存する（元の論理式が充足不能 ⇔ 節集合が充足不能）。
//
// 節形式の項:   { t: 'v', n } 変数 | { t: 'f', n, args } 関数・定数（args=[] が定数）
// リテラル:     { neg, p, args }
// 節:           リテラルの配列（空配列は矛盾＝空節）

const TOP = { t: 'T' };
const BOT = { t: 'B' };

function termOf(a, env) {
  if (a.t === 'var') return { t: 'v', n: env.get(a.n) };
  return { t: 'f', n: a.n, args: [] };
}

/** 否定標準形（→ と ↔ を消去、否定を原子式まで押し込む）。束縛変数はすべて別名にする。 */
function nnf(f, pos, env, fresh) {
  switch (f.t) {
    case 'true': return pos ? TOP : BOT;
    case 'false': return pos ? BOT : TOP;
    case 'atom': return { t: 'lit', neg: !pos, p: f.p, args: f.args.map((a) => termOf(a, env)) };
    case 'not': return nnf(f.a, !pos, env, fresh);
    case 'and': case 'or': {
      const conj = (f.t === 'and') === pos;
      return { t: conj ? 'and' : 'or', a: nnf(f.a, pos, env, fresh), b: nnf(f.b, pos, env, fresh) };
    }
    case 'imp':
      // a → b  ≡  ¬a ∨ b
      return pos
        ? { t: 'or', a: nnf(f.a, false, env, fresh), b: nnf(f.b, true, env, fresh) }
        : { t: 'and', a: nnf(f.a, true, env, fresh), b: nnf(f.b, false, env, fresh) };
    case 'iff':
      return pos
        ? { t: 'and',
          a: { t: 'or', a: nnf(f.a, false, env, fresh), b: nnf(f.b, true, env, fresh) },
          b: { t: 'or', a: nnf(f.a, true, env, fresh), b: nnf(f.b, false, env, fresh) } }
        : { t: 'or',
          a: { t: 'and', a: nnf(f.a, true, env, fresh), b: nnf(f.b, false, env, fresh) },
          b: { t: 'and', a: nnf(f.a, false, env, fresh), b: nnf(f.b, true, env, fresh) } };
    case 'forall': case 'exists': {
      const v = fresh.var();
      const ne = new Map(env); ne.set(f.v, v);
      const univ = (f.t === 'forall') === pos;
      return { t: univ ? 'all' : 'ex', v, body: nnf(f.body, pos, ne, fresh) };
    }
    default: throw new Error(f.t);
  }
}

function termVars(t, out) {
  if (t.t === 'v') out.add(t.n); else for (const a of t.args) termVars(a, out);
  return out;
}

function nodeFreeVars(n, out = new Set(), bound = new Set()) {
  switch (n.t) {
    case 'lit': {
      const s = new Set();
      for (const a of n.args) termVars(a, s);
      for (const v of s) if (!bound.has(v)) out.add(v);
      return out;
    }
    case 'and': case 'or':
      nodeFreeVars(n.a, out, bound); return nodeFreeVars(n.b, out, bound);
    case 'all': case 'ex': {
      const nb = new Set(bound); nb.add(n.v);
      return nodeFreeVars(n.body, out, nb);
    }
    default: return out;
  }
}

export function substTerm(t, s) {
  if (t.t === 'v') return s.has(t.n) ? s.get(t.n) : t;
  return { t: 'f', n: t.n, args: t.args.map((a) => substTerm(a, s)) };
}

function substNode(n, s) {
  switch (n.t) {
    case 'lit': return { ...n, args: n.args.map((a) => substTerm(a, s)) };
    case 'and': case 'or': return { t: n.t, a: substNode(n.a, s), b: substNode(n.b, s) };
    case 'all': case 'ex': return { t: n.t, v: n.v, body: substNode(n.body, s) };
    default: return n;
  }
}

/** スコーレム化：∃v を、v の本体に現れる外側の全称変数の関数で置き換える */
function skolemize(n, univs, fresh) {
  switch (n.t) {
    case 'and': case 'or':
      return { t: n.t, a: skolemize(n.a, univs, fresh), b: skolemize(n.b, univs, fresh) };
    case 'all': return { t: 'all', v: n.v, body: skolemize(n.body, [...univs, n.v], fresh) };
    case 'ex': {
      const fv = nodeFreeVars(n);
      const args = univs.filter((u) => fv.has(u)).map((u) => ({ t: 'v', n: u }));
      const sk = { t: 'f', n: fresh.skolem(args.length), args };
      return skolemize(substNode(n.body, new Map([[n.v, sk]])), univs, fresh);
    }
    default: return n;
  }
}

/** 連言標準形。積が大きくなる選言には定義用の新しい述語を導入する。 */
function cnf(n, fresh) {
  switch (n.t) {
    case 'T': return [];
    case 'B': return [[]];
    case 'lit': return [[{ neg: n.neg, p: n.p, args: n.args }]];
    case 'all': return cnf(n.body, fresh);
    case 'and': return [...cnf(n.a, fresh), ...cnf(n.b, fresh)];
    case 'or': {
      const A = cnf(n.a, fresh);
      const B = cnf(n.b, fresh);
      if (A.length * B.length <= A.length + B.length + 1) {
        const out = [];
        for (const c of A) for (const d of B) out.push([...c, ...d]);
        return out;
      }
      // a ∨ b  ⇝  (¬q ∨ a) ∧ (q ∨ b)  ただし q は a の自由変数を引数とする新しい述語
      const vs = [...nodeFreeVars(n.a)].sort().map((v) => ({ t: 'v', n: v }));
      const q = fresh.defPred();
      const qLit = (neg) => ({ neg, p: q, args: vs });
      return [...A.map((c) => [qLit(true), ...c]), ...B.map((c) => [qLit(false), ...c])];
    }
    default: throw new Error(n.t);
  }
}

export function termToString(t) {
  if (t.t === 'v') return t.n;
  return t.args.length ? `${t.n}(${t.args.map(termToString).join(',')})` : t.n;
}
export function litToString(l) {
  const a = l.args.length ? `${l.p}(${l.args.map(termToString).join(',')})` : l.p;
  return (l.neg ? '¬' : '') + a;
}
export function clauseToString(c) {
  return c.length ? c.map(litToString).join(' ∨ ') : '□';
}

function isTautology(c) {
  const keys = new Set(c.map(litToString));
  return c.some((l) => keys.has(litToString({ ...l, neg: !l.neg })));
}

// ↔ の両辺は NNF 化で 2 回ずつ複製されるので、入れ子になると節が指数的に増える。
// そこで ↔ の両辺のうちリテラルでないものを新しい述語 $e(自由変数) で名前付けし、
// 定義 ∀v̄($e(v̄) ↔ A(v̄)) を連言で加える（充足可能性を保存する定義的変換）。
function freeVarsF(f, bound = new Set(), out = new Set()) {
  switch (f.t) {
    case 'atom': for (const a of f.args) if (a.t === 'var' && !bound.has(a.n)) out.add(a.n); return out;
    case 'not': return freeVarsF(f.a, bound, out);
    case 'and': case 'or': case 'imp': case 'iff': freeVarsF(f.a, bound, out); return freeVarsF(f.b, bound, out);
    case 'forall': case 'exists': { const nb = new Set(bound); nb.add(f.v); return freeVarsF(f.body, nb, out); }
    default: return out;
  }
}
const isLiteralF = (f) => f.t === 'atom' || f.t === 'true' || f.t === 'false' || (f.t === 'not' && isLiteralF(f.a));

function nameIffOperands(f) {
  let n = 0;
  const defs = [];
  const name = (g) => {
    if (isLiteralF(g)) return g;
    const vs = [...freeVarsF(g)].sort();
    const atom = { t: 'atom', p: `$e${++n}`, args: vs.map((v) => ({ t: 'var', n: v })) };
    let def = { t: 'iff', a: atom, b: g };
    for (const v of vs.reverse()) def = { t: 'forall', v, body: def };
    defs.push(def);
    return atom;
  };
  const go = (g) => {
    switch (g.t) {
      case 'not': return { t: 'not', a: go(g.a) };
      case 'and': case 'or': case 'imp': return { t: g.t, a: go(g.a), b: go(g.b) };
      case 'iff': return { t: 'iff', a: name(go(g.a)), b: name(go(g.b)) };
      case 'forall': case 'exists': return { t: g.t, v: g.v, body: go(g.body) };
      default: return g;
    }
  };
  const top = go(f);
  return defs.reduce((acc, d) => ({ t: 'and', a: acc, b: d }), top);
}

/**
 * 文 f を節集合に変換する。
 * @returns {{ clauses: Array, skolems: string[], defs: string[] }}
 */
export function clausify(f, opts = {}) {
  let nv = 0; let ns = 0; let nd = 0;
  const skolems = []; const defs = [];
  const fresh = {
    var: () => `V${++nv}`,
    skolem: (arity) => { const n = `sk${++ns}`; skolems.push({ n, arity }); return n; },
    defPred: () => { const n = `$d${++nd}`; defs.push(n); return n; },
  };
  const n1 = nnf(opts.nameIff === false ? f : nameIffOperands(f), true, new Map(), fresh);
  const n2 = skolemize(n1, [], fresh);
  const raw = cnf(n2, fresh);
  const seen = new Set();
  const clauses = [];
  for (const c of raw) {
    const uniq = [];
    const ks = new Set();
    for (const l of c) { const k = litToString(l); if (!ks.has(k)) { ks.add(k); uniq.push(l); } }
    if (isTautology(uniq)) continue;
    const key = uniq.map(litToString).sort().join(' | ');
    if (seen.has(key)) continue;
    seen.add(key);
    clauses.push(uniq);
  }
  return { clauses, skolems, defs };
}
