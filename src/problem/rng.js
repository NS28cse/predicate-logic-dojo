// 再現可能な擬似乱数（mulberry32）。問題番号（シード）が同じなら同じ問題が出る。

export function makeRng(seed) {
  let a = seed >>> 0;
  const next = () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  return {
    next,
    int: (n) => Math.floor(next() * n),
    pick(xs) {
      if (!xs.length) throw new Error('空の配列から選べません');
      return xs[Math.floor(next() * xs.length)];
    },
    shuffle(xs) {
      const a2 = [...xs];
      for (let i = a2.length - 1; i > 0; i--) {
        const j = Math.floor(next() * (i + 1));
        [a2[i], a2[j]] = [a2[j], a2[i]];
      }
      return a2;
    },
    /** 重み付きで重複なしに k 個選ぶ */
    sampleWeighted(items, weightOf, k) {
      const pool = [...items];
      const out = [];
      while (out.length < k && pool.length) {
        const total = pool.reduce((s, x) => s + weightOf(x), 0);
        let r = next() * total;
        let idx = 0;
        for (; idx < pool.length - 1; idx++) { r -= weightOf(pool[idx]); if (r < 0) break; }
        out.push(pool.splice(idx, 1)[0]);
      }
      return out;
    },
  };
}

export function randomSeed() {
  return Math.floor(Math.random() * 0xffffffff) >>> 0;
}
