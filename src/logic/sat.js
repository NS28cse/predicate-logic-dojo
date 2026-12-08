// 命題論理の充足可能性判定（CDCL：2 監視リテラルによる単位伝播、1UIP 節学習、
// 非時系列バックジャンプ、VSIDS 風の変数選択）。完全な決定手続きであり、必ず停止して
// 「充足割当」か「充足不能」を返す。
//
// 変数は 1..nVars、リテラルは ±変数番号。節はリテラルの配列。
// 決定は「偽」から試すので、見つかるモデルは真になる事実が少ないものになりやすい
// （反例を人に見せるときに読みやすい）。

/**
 * @param {number} nVars
 * @param {number[][]} clausesIn
 * @param {{order?: number[]}} [opts] 初期の変数優先順（先頭ほど先に決定する）
 * @returns {Int8Array|null} 充足割当（添字=変数, 1=真 / -1=偽）または null（充足不能）
 */
export function solveSAT(nVars, clausesIn, opts = {}) {
  const clauses = [];
  const units = [];
  for (const c of clausesIn) {
    const s = new Set(c);
    let taut = false;
    for (const l of s) if (s.has(-l)) { taut = true; break; }
    if (taut) continue;
    if (s.size === 0) return null;
    const arr = [...s];
    if (arr.length === 1) units.push(arr[0]); else clauses.push(arr);
  }

  const val = new Int8Array(nVars + 1);
  const level = new Int32Array(nVars + 1);
  const reason = new Int32Array(nVars + 1).fill(-1);
  const activity = new Float64Array(nVars + 1);
  const seen = new Uint8Array(nVars + 1);
  const W = Array.from({ length: 2 * nVars + 1 }, () => []);
  const wi = (l) => l + nVars;
  const watch = (ci) => { const c = clauses[ci]; W[wi(c[0])].push(ci); W[wi(c[1])].push(ci); };
  clauses.forEach((_, ci) => watch(ci));

  // 初期の優先順を活動度の小さな差として与える
  const order = opts.order || [];
  order.forEach((v, i) => { if (v >= 1 && v <= nVars) activity[v] = 1e-3 * (order.length - i) / order.length; });
  let inc = 1;

  const trail = [];
  const trailLim = [];
  let qhead = 0;
  const litVal = (l) => (l > 0 ? val[l] : -val[-l]);
  const assign = (l, why) => {
    const v = Math.abs(l);
    val[v] = l > 0 ? 1 : -1; level[v] = trailLim.length; reason[v] = why; trail.push(l);
  };

  /** 単位伝播。矛盾した節の番号を返す（なければ -1） */
  const propagate = () => {
    while (qhead < trail.length) {
      const falseLit = -trail[qhead++];
      const ws = W[wi(falseLit)];
      let i = 0; let j = 0;
      while (i < ws.length) {
        const ci = ws[i++];
        const c = clauses[ci];
        if (c[0] === falseLit) { c[0] = c[1]; c[1] = falseLit; }
        if (litVal(c[0]) === 1) { ws[j++] = ci; continue; }
        let moved = false;
        for (let k = 2; k < c.length; k++) {
          if (litVal(c[k]) !== -1) {
            c[1] = c[k]; c[k] = falseLit;
            W[wi(c[1])].push(ci);
            moved = true; break;
          }
        }
        if (moved) continue;
        ws[j++] = ci;
        const v0 = litVal(c[0]);
        if (v0 === -1) {
          while (i < ws.length) ws[j++] = ws[i++];
          ws.length = j;
          return ci;
        }
        if (v0 === 0) assign(c[0], ci);
      }
      ws.length = j;
    }
    return -1;
  };

  const bump = (v) => {
    activity[v] += inc;
    if (activity[v] > 1e100) { for (let u = 1; u <= nVars; u++) activity[u] *= 1e-100; inc *= 1e-100; }
  };

  /** 1UIP による矛盾解析。学習節とバックジャンプ先のレベルを返す */
  const analyze = (confl) => {
    const learnt = [0];
    let pathC = 0;
    let p = 0;
    let idx = trail.length - 1;
    const cur = trailLim.length;
    let ci = confl;
    do {
      const c = clauses[ci];
      for (let k = p === 0 ? 0 : 1; k < c.length; k++) {
        const q = c[k];
        const v = Math.abs(q);
        if (!seen[v] && level[v] > 0) {
          seen[v] = 1; bump(v);
          if (level[v] >= cur) pathC++; else learnt.push(q);
        }
      }
      while (!seen[Math.abs(trail[idx])]) idx--;
      p = trail[idx--];
      ci = reason[Math.abs(p)];
      seen[Math.abs(p)] = 0;
      pathC--;
    } while (pathC > 0);
    learnt[0] = -p;
    for (let k = 1; k < learnt.length; k++) seen[Math.abs(learnt[k])] = 0;
    let bt = 0;
    if (learnt.length > 1) {
      let mi = 1;
      for (let k = 2; k < learnt.length; k++) if (level[Math.abs(learnt[k])] > level[Math.abs(learnt[mi])]) mi = k;
      [learnt[1], learnt[mi]] = [learnt[mi], learnt[1]];
      bt = level[Math.abs(learnt[1])];
    }
    return { learnt, bt };
  };

  const cancelUntil = (lv) => {
    if (trailLim.length <= lv) return;
    const pos = trailLim[lv];
    while (trail.length > pos) { const v = Math.abs(trail.pop()); val[v] = 0; reason[v] = -1; }
    trailLim.length = lv;
    qhead = pos;
  };

  for (const u of units) {
    const v = litVal(u);
    if (v === -1) return null;
    if (v === 0) assign(u, -1);
  }
  if (propagate() >= 0) return null;

  // 理由節は「伝播したリテラルが先頭」になっている必要がある（監視の入れ替えで保たれる）
  for (;;) {
    const confl = propagate();
    if (confl >= 0) {
      if (trailLim.length === 0) return null;
      const { learnt, bt } = analyze(confl);
      cancelUntil(bt);
      if (learnt.length === 1) assign(learnt[0], -1);
      else {
        clauses.push(learnt);
        const ci = clauses.length - 1;
        watch(ci);
        assign(learnt[0], ci);
      }
      inc *= 1.05;
      continue;
    }
    // 次の決定変数：活動度最大の未割当変数
    let best = 0; let ba = -1;
    for (let v = 1; v <= nVars; v++) if (val[v] === 0 && activity[v] > ba) { ba = activity[v]; best = v; }
    if (best === 0) return val;
    trailLim.push(trail.length);
    assign(-best, -1);
  }
}
