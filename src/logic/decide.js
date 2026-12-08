// 論理的同値性の決定手続き。
//
// φ ≡ ψ  ⇔  θ := ¬(φ ↔ ψ) が充足不能。
//
//  (A) 反例探索: 大きさ d = 1, 2, 3, … の有限モデルで θ を満たすものを SAT で探す。
//      見つかれば φ と ψ の真偽が食い違う「世界」が具体的に得られる（同値でない）。
//  (B) 反駁証明: θ を節形式にして導出原理で空節を導く。導けたら同値。
//
// この 2 つを交互に少しずつ進める。量化の深さが 2 以下の文（したがって 2 変数論理 FO²）
// では、充足可能な文は必ず有限モデルを持つ（Mortimer 1975, Grädel–Kolaitis–Vardi 1997）
// ので (A) は同値でないとき必ず停止し、導出原理の反駁完全性により (B) は同値のとき必ず停止する。
// よってこの手続きは必ず停止し、どちらの結論にも「証拠」が付く：
//   同値でない → 反例モデル（評価器で再検査）
//   同値       → 導出による反駁（証明検査器で再検査）

import { Iff, Not, quantDepth, signature, isSentence, canonicalizeVars, equalFormula, toString } from './syntax.js';
import { evaluate } from './semantics.js';
import { findModel } from './modelfinder.js';
import { clausify } from './clausify.js';
import { Prover, checkProof } from './resolution.js';

export const FO2_DEPTH = 2;

function combinedSignature(phi, psi) {
  const sig = signature(phi);
  signature(psi, sig);
  return sig;
}

/**
 * @param phi 基準となる文
 * @param psi 比べる文
 * @param {{ maxRounds?: number, wantProof?: boolean }} opts
 *   maxRounds は暴走防止の安全弁（既定では実質無制限）。FO² の範囲では必ずそれより前に決着する。
 * @returns {{
 *   equivalent: boolean|null,
 *   method: 'syntactic'|'resolution'|'bound'|'saturation'|'countermodel'|'undecided',
 *   model?: object, phiValue?: boolean, psiValue?: boolean,
 *   proof?: Array, proofCheck?: object, inFragment: boolean, stats: object
 * }}
 */
export function decideEquivalence(phi, psi, opts = {}) {
  if (!isSentence(phi) || !isSentence(psi)) throw new Error('閉じた論理式（文）同士でなければ比較できません');
  const sig = combinedSignature(phi, psi); // 項数の不一致はここで例外
  const inFragment = Math.max(quantDepth(phi), quantDepth(psi)) <= FO2_DEPTH;
  const stats = { modelSizesTried: [], resolutionSteps: 0 };
  const done = (r) => ({ inFragment, stats, ...r });

  if (equalFormula(canonicalizeVars(phi), canonicalizeVars(psi))) {
    return done({ equivalent: true, method: 'syntactic' });
  }

  const theta = Not(Iff(phi, psi));
  const { clauses } = clausify(theta);
  const prover = new Prover(clauses);

  const minD = Math.max(1, sig.consts.size);
  const bound = smallModelBound(phi, psi, sig);
  // FO² の範囲では必ず決着するので上限は事実上なし。範囲外（手書きで量化の深さ 3 以上）
  // では停止が保証されないので、安全弁として時間を区切り、決着しなければ「判定保留」を返す。
  const maxRounds = opts.maxRounds ?? 1e9;
  const deadline = Date.now() + (opts.timeLimitMs ?? (inFragment ? Infinity : 3000));
  let budget = 60;
  for (let round = 0; round < maxRounds; round++) {
    // (A) 大きさ d の反例
    const d = minD + round;
    stats.modelSizesTried.push(d);
    const M = findModel(theta, d, sig);
    if (M) {
      return done({
        equivalent: false, method: 'countermodel', model: M,
        phiValue: evaluate(phi, M), psiValue: evaluate(psi, M),
      });
    }
    // 有限モデル性の上界が分かっている断片では、上界の大きさで反例がなければ同値
    // （等号がないので、小さいモデルがあれば要素を複製して大きさ d のモデルも作れる）
    if (bound !== null && d >= bound) {
      return done({ equivalent: true, method: 'bound', bound });
    }
    // (B) 導出
    let r = null;
    for (let left = budget; left > 0 && !r; left -= 200) {
      r = prover.run(Math.min(200, left));
      if (Date.now() > deadline) break;
    }
    stats.resolutionSteps = prover.steps;
    if (r === 'unsat') {
      const proof = prover.proof();
      const proofCheck = checkProof(clauses, proof);
      if (!proofCheck.ok) throw new Error(`内部エラー: 証明検査に失敗 (${proofCheck.reason})`);
      return done({ equivalent: true, method: 'resolution', proof, proofCheck, clauses });
    }
    if (r === 'saturated') {
      // 節集合が飽和＝充足可能＝同値でない。表示用の反例は有限モデル探索を続けて得る。
      for (let d2 = d + 1; ; d2++) {
        stats.modelSizesTried.push(d2);
        const M2 = findModel(theta, d2, sig);
        if (M2) {
          return done({
            equivalent: false, method: 'countermodel', model: M2,
            phiValue: evaluate(phi, M2), psiValue: evaluate(psi, M2),
          });
        }
        if (d2 > minD + 12) return done({ equivalent: false, method: 'saturation' });
      }
    }
    if (Date.now() > deadline) break;
    budget = Math.ceil(budget * 1.8);
  }
  return done({ equivalent: null, method: 'undecided' });
}

/**
 * 小さいモデルの上界（分かる場合のみ）。
 *  ・量化子なし: 定数の指す要素だけで十分 → max(1, 定数の数)
 *  ・1 項述語だけ（単項述語論理）: 要素は「どの述語を満たすか」の型で区別されるだけなので、
 *    定数の要素＋実現している型ごとに 1 つずつで十分 → 定数の数 + 2^(1 項述語の数)
 * それ以外（2 項関係を含む）は null（反例探索と導出の交互実行に任せる）。
 */
export function smallModelBound(phi, psi, sig) {
  const c = sig.consts.size;
  if (quantDepth(phi) === 0 && quantDepth(psi) === 0) return Math.max(1, c);
  const arities = [...sig.preds.values()];
  if (arities.every((n) => n <= 1)) {
    const k = arities.filter((n) => n === 1).length;
    if (k <= 4) return Math.max(1, c + 2 ** k);
  }
  return null;
}

/** 文 f が恒真か（≡ ⊤）。テスト用。 */
export function decideValid(f, opts) {
  return decideEquivalence(f, { t: 'true' }, opts);
}

export function describeFormula(f) { return toString(f); }
