// 有限構造上での論理式の真偽評価（タルスキ流の意味論をそのまま実装したもの）。
//
// 構造 M = {
//   size:   領域の大きさ d（領域は {0, …, d-1}）
//   consts: 定数記号 → 要素番号
//   rels:   述語記号 → 真となる要素列の集合（"0,1" のような文字列で表す）
// }

export const tupleKey = (tuple) => tuple.join(',');

export function holds(M, p, tuple) {
  const r = M.rels[p];
  return !!r && r.has(tupleKey(tuple));
}

export function evalTerm(t, M, env) {
  if (t.t === 'var') {
    if (!env.has(t.n)) throw new Error(`自由変数 ${t.n}`);
    return env.get(t.n);
  }
  if (!(t.n in M.consts)) throw new Error(`定数 ${t.n} の解釈がありません`);
  return M.consts[t.n];
}

export function evaluate(f, M, env = new Map()) {
  switch (f.t) {
    case 'true': return true;
    case 'false': return false;
    case 'atom': return holds(M, f.p, f.args.map((a) => evalTerm(a, M, env)));
    case 'not': return !evaluate(f.a, M, env);
    case 'and': return evaluate(f.a, M, env) && evaluate(f.b, M, env);
    case 'or': return evaluate(f.a, M, env) || evaluate(f.b, M, env);
    case 'imp': return !evaluate(f.a, M, env) || evaluate(f.b, M, env);
    case 'iff': return evaluate(f.a, M, env) === evaluate(f.b, M, env);
    case 'forall': case 'exists': {
      const all = f.t === 'forall';
      const ne = new Map(env);
      for (let d = 0; d < M.size; d++) {
        ne.set(f.v, d);
        if (evaluate(f.body, M, ne) !== all) return !all;
      }
      return all;
    }
    default: throw new Error(`unknown formula ${f.t}`);
  }
}
