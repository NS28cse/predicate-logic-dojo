import { generateProblem, answerFormula, grade, problemTokens, MODES } from '../problem/generator.js';
import { describeModel, describeProof } from '../problem/explain.js';
import { randomSeed } from '../problem/rng.js';
import { parse, toString, isSentence, signature, LogicError } from '../logic/syntax.js';

const $ = (id) => document.getElementById(id);
const el = (tag, attrs = {}, ...kids) => {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === 'class') e.className = v;
    else if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (v !== undefined && v !== null && v !== false) e.setAttribute(k, v === true ? '' : v);
  }
  for (const kid of kids.flat()) if (kid !== null && kid !== undefined) e.append(kid.nodeType ? kid : String(kid));
  return e;
};

// ---------------------------------------------------------------- 状態

const STORE = 'pld-v1';
const saved = (() => { try { return JSON.parse(localStorage.getItem(STORE)) || {}; } catch { return {}; } })();
const state = {
  mode: saved.mode || 'nl2f',
  level: saved.level || 1,
  stats: saved.stats || { answered: 0, correct: 0, streak: 0, best: 0 },
  problem: null,
  choice: {},
  active: 0,
  checked: false,   // この問題で判定済み（成績に数えた）か
  solved: false,
  revealed: false,
};
const persist = () => {
  try { localStorage.setItem(STORE, JSON.stringify({ mode: state.mode, level: state.level, stats: state.stats })); } catch { /* 保存できなくても続行 */ }
};

// ---------------------------------------------------------------- 問題 ID（URL の # で共有できる）

const encodeId = (p) => `${p.level}${{ nl2f: 'a', f2nl: 'b', write: 'c' }[p.mode]}-${p.seed.toString(36)}`;
function decodeId(s) {
  const m = /^([123])([abc])-([0-9a-z]+)$/.exec(s || '');
  if (!m) return null;
  return { level: Number(m[1]), mode: { a: 'nl2f', b: 'f2nl', c: 'write' }[m[2]], seed: parseInt(m[3], 36) >>> 0 };
}

// ---------------------------------------------------------------- 出題

function newProblem(spec) {
  const mode = spec?.mode ?? (state.mode === 'mix' ? ['nl2f', 'f2nl', 'write', 'nl2f', 'f2nl'][Math.floor(Math.random() * 5)] : state.mode);
  const level = spec?.level ?? state.level;
  const seed = spec?.seed ?? randomSeed();
  state.problem = generateProblem({ seed, level, mode });
  state.choice = {};
  // 空欄の番号は文・式の中で現れる順
  state.order = state.problem.slots
    ? problemTokens(state.problem, {}).filter((t) => t.slot !== undefined).map((t) => t.slot)
    : [];
  state.active = state.order[0] ?? 0;
  state.checked = false;
  state.solved = false;
  state.revealed = false;
  history.replaceState(null, '', `#${encodeId(state.problem)}`);
  renderProblem();
  hideResult();
}

const INSTRUCTION = {
  nl2f: '次の文を表す述語論理式になるよう、空欄を埋めなさい。',
  f2nl: '次の述語論理式を表す日本語の文になるよう、空欄を埋めなさい。',
  write: '次の文を述語論理式で書きなさい（凡例の記号を使う）。',
};
const LEVEL_JA = { 1: '初級', 2: '中級', 3: '上級' };

function renderProblem() {
  const p = state.problem;
  $('p-meta').textContent = `${LEVEL_JA[p.level]} · ${MODES[p.mode]} · テーマ「${p.theme.name}」`;
  $('p-id').textContent = encodeId(p);
  $('p-instruction').textContent = INSTRUCTION[p.mode];
  const given = $('p-given');
  given.className = `given ${p.mode === 'f2nl' ? 'formula' : 'sentence'}`;
  given.textContent = p.mode === 'f2nl' ? p.targetText : p.sentence;
  $('p-writer').hidden = p.mode !== 'write';
  $('p-work').hidden = p.mode === 'write';
  $('p-palette').hidden = p.mode === 'write';
  if (p.mode === 'write') {
    $('p-input').value = '';
    updatePreview();
    setTimeout(() => $('p-input').focus(), 0);
  }
  renderWork();
  renderLegend();
  updateButtons();
}

function renderWork() {
  const p = state.problem;
  const work = $('p-work');
  if (p.mode === 'write') { work.replaceChildren(); $('p-palette').replaceChildren(); return; }
  work.className = `work ${p.mode === 'nl2f' ? 'formula' : 'sentence'}`;
  work.replaceChildren();
  const toks = problemTokens(p, state.choice);
  const order = state.order;
  for (const t of toks) {
    if (t.text !== undefined) { work.append(el('span', { class: 't' }, t.text)); continue; }
    const num = order.indexOf(t.slot) + 1;
    const cls = ['chip'];
    if (t.label !== null) cls.push('filled');
    if (state.active === t.slot && !state.solved) cls.push('active');
    // 正解（全体として同値）なら全部を正解色に。答えを見たときは各空欄が正解かどうか
    if (state.solved) cls.push('right');
    else if (state.revealed) cls.push(isSlotRight(t.slot) ? 'right' : 'wrong');
    work.append(el('button', {
      class: cls.join(' '),
      'aria-label': `空欄 ${num}${t.label ? `：${t.label}` : '（未記入）'}`,
      onclick: () => { if (!state.solved) { state.active = t.slot; renderWork(); renderPalette(); } },
    }, el('span', { class: 'num' }, num), t.label ?? el('span', { class: 'ph' }, '？')));
  }
  renderPalette();
}

function isSlotRight(id) {
  const s = state.problem.slots.find((x) => x.id === id);
  return s.correctOptions.includes(state.choice[id]);
}

function renderPalette() {
  const p = state.problem;
  const pal = $('p-palette');
  pal.className = `palette ${p.mode === 'nl2f' ? 'formula' : 'sentence'}`;
  pal.replaceChildren();
  if (state.solved || state.revealed) return;
  const slot = p.slots.find((s) => s.id === state.active);
  if (!slot) return;
  const num = state.order.indexOf(slot.id) + 1;
  pal.append(el('span', { class: 'hint' }, `空欄 ${num}:`));
  slot.options.forEach((o, i) => {
    pal.append(el('button', {
      class: `opt${state.choice[slot.id] === i ? ' sel' : ''}`,
      onclick: () => choose(i),
    }, el('span', { class: 'k' }, i + 1), o.label));
  });
}

function choose(i) {
  const p = state.problem;
  const slot = p.slots.find((s) => s.id === state.active);
  if (!slot || i >= slot.options.length || state.solved) return;
  state.choice[slot.id] = i;
  // 次の未記入の空欄へ
  const o = state.order;
  const idx = o.indexOf(slot.id);
  const next = [...o.slice(idx + 1), ...o.slice(0, idx)].find((id) => state.choice[id] === undefined);
  if (next !== undefined) state.active = next;
  hideResult();
  renderWork();
  updateButtons();
}

function moveActive(delta) {
  const p = state.problem;
  if (!p.slots) return;
  const o = state.order;
  const idx = o.indexOf(state.active);
  state.active = o[(idx + delta + o.length) % o.length];
  renderWork();
}

function renderLegend() {
  const p = state.problem;
  const used = new Set();
  try { for (const [s] of signature(p.target).preds) used.add(s); for (const c of signature(p.target).consts) used.add(c); } catch { /* */ }
  const grid = el('div', { class: 'legend-grid' },
    p.legend.map((l) => el('div', { class: used.has(l.sym) ? 'used' : '' },
      el('span', { class: 'sym' }, l.arity === 2 ? `${l.sym}(x,y)` : `${l.sym}(x)`), el('span', {}, l.gloss))),
    p.consts.map((c) => el('div', { class: used.has(c.sym) ? 'used' : '' },
      el('span', { class: 'sym' }, c.sym), el('span', {}, `定数：${c.ja}`))));
  $('legend-body').replaceChildren(grid);
}

function updateButtons() {
  const p = state.problem;
  const complete = p.mode === 'write' ? $('p-input').value.trim() !== '' : p.slots.every((s) => state.choice[s.id] !== undefined);
  $('btn-check').disabled = !complete || state.solved || state.revealed;
  $('btn-reveal').disabled = state.solved || state.revealed;
}

// ---------------------------------------------------------------- 記述モード

const KEYS = ['∀', '∃', '¬', '∧', '∨', '→', '↔', '(', ')', ',', 'x', 'y'];
function setupKeys() {
  const box = $('p-keys');
  for (const k of KEYS) {
    box.append(el('button', {
      type: 'button',
      onclick: () => {
        const inp = $('p-input');
        const s = inp.selectionStart ?? inp.value.length; const e = inp.selectionEnd ?? s;
        inp.value = inp.value.slice(0, s) + k + inp.value.slice(e);
        inp.focus(); inp.setSelectionRange(s + k.length, s + k.length);
        onInput();
      },
    }, k));
  }
  box.append(el('button', { type: 'button', onclick: () => { const inp = $('p-input'); inp.value = inp.value.slice(0, -1); inp.focus(); onInput(); } }, '⌫'));
}

function parseInput() {
  const src = $('p-input').value.trim();
  if (!src) return { empty: true };
  try {
    const f = parse(src);
    if (!isSentence(f)) return { error: '自由変数が残っています' };
    const sig = signature(f);
    const known = new Map(state.problem.legend.map((l) => [l.sym, l.arity]));
    for (const [pname, n] of sig.preds) {
      if (!known.has(pname)) return { error: `凡例にない述語 ${pname} があります` };
      if (known.get(pname) !== n) return { error: `${pname} は ${known.get(pname)} 項述語です` };
    }
    const consts = new Set(state.problem.consts.map((c) => c.sym));
    for (const c of sig.consts) if (!consts.has(c)) return { error: `凡例にない定数 ${c} があります` };
    return { f };
  } catch (e) {
    if (e instanceof LogicError) return { error: e.message };
    throw e;
  }
}

function updatePreview() {
  const pv = $('p-preview');
  const r = parseInput();
  pv.className = 'preview';
  if (r.empty) { pv.textContent = '入力すると、ここに解釈結果が出ます。'; return; }
  if (r.error) { pv.className = 'preview err'; pv.textContent = r.error; return; }
  pv.replaceChildren('解釈: ', el('span', { class: 'formula-text' }, toString(r.f)));
}
function onInput() { updatePreview(); hideResult(); updateButtons(); }

// ---------------------------------------------------------------- 判定

function hideResult() { $('result').hidden = true; }

function check() {
  const p = state.problem;
  if (state.solved || state.revealed) return;
  let formula;
  if (p.mode === 'write') {
    const r = parseInput();
    if (!r.f) { updatePreview(); return; }
    formula = r.f;
  } else {
    if (!p.slots.every((s) => state.choice[s.id] !== undefined)) return;
    formula = answerFormula(p, state.choice);
  }
  const t0 = performance.now();
  const verdict = grade(p, formula);
  const ms = performance.now() - t0;
  if (!state.checked) {
    state.checked = true;
    state.stats.answered++;
    if (verdict.equivalent) {
      state.stats.correct++; state.stats.streak++;
      state.stats.best = Math.max(state.stats.best, state.stats.streak);
    } else state.stats.streak = 0;
    persist(); renderStats();
  }
  if (verdict.equivalent) state.solved = true;
  showVerdict(verdict, ms);
  renderWork();
  updateButtons();
  if (state.solved) $('btn-next').focus();
}

function reveal() {
  const p = state.problem;
  if (state.solved || state.revealed) return;
  state.revealed = true;
  if (!state.checked) { state.checked = true; state.stats.answered++; state.stats.streak = 0; persist(); renderStats(); }
  if (p.slots) for (const s of p.slots) state.choice[s.id] = s.options.findIndex((o) => JSON.stringify(o.value) === JSON.stringify(s.answer));
  const box = $('result');
  box.className = 'card result info';
  box.replaceChildren(
    el('div', { class: 'verdict' }, el('span', { class: 'big' }, '模範解答')),
    el('div', { class: 'line' }, el('span', { class: 'lab' }, '文'), el('span', { class: 'sentence-text' }, p.sentence)),
    el('div', { class: 'line' }, el('span', { class: 'lab' }, '論理式'), el('span', { class: 'formula-text' }, p.targetText)),
  );
  box.hidden = false;
  renderWork();
  updateButtons();
  $('btn-next').focus();
}

const tv = (b) => el('span', { class: `tv ${b ? 't' : 'f'}` }, b ? '真' : '偽');

function showVerdict(v, ms) {
  const p = state.problem;
  const box = $('result');
  const parts = [];
  const yourLines = [];
  if (p.mode === 'f2nl') {
    yourLines.push(el('div', { class: 'line' }, el('span', { class: 'lab' }, 'あなたの文'), el('span', { class: 'sentence-text' }, workText())));
    yourLines.push(el('div', { class: 'line' }, el('span', { class: 'lab' }, 'その意味'), el('span', { class: 'formula-text' }, v.answerText)));
  } else {
    yourLines.push(el('div', { class: 'line' }, el('span', { class: 'lab' }, 'あなたの式'), el('span', { class: 'formula-text' }, v.answerText)));
  }

  if (v.equivalent) {
    box.className = 'card result ok';
    const same = v.method === 'syntactic';
    parts.push(el('div', { class: 'verdict' },
      el('span', { class: 'big' }, '正解'),
      el('span', { class: 'how' }, same
        ? '正解の式と（束縛変数の名前を除いて）一致しました。'
        : `正解の式と論理的に同値であることを証明しました（導出 ${v.proof.length} ステップ・検査済み、${ms.toFixed(0)} ms）。`)));
    parts.push(...yourLines);
    if (!same) {
      parts.push(el('div', { class: 'line' }, el('span', { class: 'lab' }, '模範の式'), el('span', { class: 'formula-text' }, p.targetText)));
      parts.push(proofDetails(v));
    }
    if (p.mode !== 'f2nl') parts.push(el('div', { class: 'line' }, el('span', { class: 'lab' }, '文'), el('span', { class: 'sentence-text' }, p.sentence)));
  } else if (v.equivalent === false) {
    box.className = 'card result ng';
    parts.push(el('div', { class: 'verdict' },
      el('span', { class: 'big' }, '不正解'),
      el('span', { class: 'how' }, v.model
        ? `正解と真偽が食い違う世界（要素 ${v.model.size} 個）を見つけました（${ms.toFixed(0)} ms）。`
        : '節集合が飽和したため同値ではありません。')));
    parts.push(...yourLines);
    if (v.model) parts.push(worldView(v));
    parts.push(el('p', { class: 'line', style: 'color: var(--ink-3); font-size: 13px' }, '空欄を選び直して、もう一度判定できます。'));
  } else {
    box.className = 'card result info';
    parts.push(el('div', { class: 'verdict' }, el('span', { class: 'big' }, '判定保留'),
      el('span', { class: 'how' }, '安全上の上限に達しました。式を簡単にしてみてください。')));
  }
  box.replaceChildren(...parts);
  box.hidden = false;
}

function workText() {
  return problemTokens(state.problem, state.choice)
    .map((t) => (t.text !== undefined ? t.text : t.label === '（なし）' ? '' : t.label))
    .join('');
}

function worldView(v) {
  const p = state.problem;
  const W = describeModel(v.model, { consts: p.consts, legend: p.legend, formulas: [p.target, v.answer] });
  const box = el('div', {});
  box.append(el('h4', {}, `反例の世界：個体は ${W.elements.join('、')} の ${W.d} 個だけ`));
  if (W.unary.length) {
    box.append(el('div', { class: 'scroll' }, el('table', { class: 'world' },
      el('thead', {}, el('tr', {}, el('th', {}, ''), W.unary.map((u) => el('th', { class: 'p', title: u.gloss }, u.p)))),
      el('tbody', {}, W.elements.map((name, i) => el('tr', {}, el('th', {}, name),
        W.unary.map((u) => el('td', { class: u.values[i] ? 'yes' : 'no' }, u.values[i] ? '○' : '×'))))))));
  }
  for (const b of W.binary) {
    box.append(el('div', { class: 'rel' }, el('span', { class: 'p' }, `${b.p}(x,y)`), `（${b.gloss}）：`,
      b.pairs.length ? b.pairs.map(([x, y]) => el('span', { class: 'pair' }, `${x} → ${y}`)) : el('span', { style: 'color:var(--ink-3)' }, '成り立つ組はなし')));
  }
  box.append(el('div', { class: 'line', style: 'margin-top:8px' },
    'この世界で：正解の式は ', tv(v.phiValue), '、あなたの', p.mode === 'f2nl' ? '文' : '式', 'は ', tv(v.psiValue), '。'));
  return box;
}

function proofDetails(v) {
  const steps = describeProof(v.proof);
  return el('details', {},
    el('summary', {}, `証明を見る（¬(正解 ↔ 解答) から空節 □ を導出）`),
    el('ol', { class: 'proof' }, steps.map((s) => el('li', {}, s.clause, el('span', { class: 'why' }, s.why)))),
    el('p', { style: 'font-size:12px;color:var(--ink-3)' },
      'sk は スコーレム関数、$d は節形式への変換で導入した補助述語です。各ステップは親節から計算し直して検査済みです。'));
}

// ---------------------------------------------------------------- 画面

function renderStats() {
  $('st-answered').textContent = state.stats.answered;
  $('st-correct').textContent = state.stats.correct;
  $('st-streak').textContent = state.stats.streak;
  $('st-best').textContent = state.stats.best;
}

function renderSegs() {
  for (const b of $('mode-seg').querySelectorAll('button')) b.setAttribute('aria-checked', String(b.dataset.mode === state.mode));
  for (const b of $('level-seg').querySelectorAll('button')) b.setAttribute('aria-checked', String(Number(b.dataset.level) === state.level));
}

function toast(msg) {
  let t = document.querySelector('.toast');
  if (!t) { t = el('div', { class: 'toast', role: 'status' }); document.body.append(t); }
  t.textContent = msg; t.classList.add('show');
  clearTimeout(toast.timer); toast.timer = setTimeout(() => t.classList.remove('show'), 1600);
}

function init() {
  setupKeys();
  renderStats();
  renderSegs();
  $('mode-seg').addEventListener('click', (e) => {
    const b = e.target.closest('button'); if (!b) return;
    state.mode = b.dataset.mode; persist(); renderSegs(); newProblem();
  });
  $('level-seg').addEventListener('click', (e) => {
    const b = e.target.closest('button'); if (!b) return;
    state.level = Number(b.dataset.level); persist(); renderSegs(); newProblem();
  });
  $('btn-check').addEventListener('click', check);
  $('btn-reveal').addEventListener('click', reveal);
  $('btn-next').addEventListener('click', () => newProblem());
  $('btn-copy').addEventListener('click', async () => {
    try { await navigator.clipboard.writeText(location.href); toast('この問題へのリンクをコピーしました'); } catch { toast(location.href); }
  });
  $('p-input').addEventListener('input', onInput);
  $('p-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); check(); } });
  document.addEventListener('keydown', (e) => {
    if (e.target instanceof HTMLInputElement || e.metaKey || e.ctrlKey || e.altKey) return;
    // ボタンにフォーカスがあるときの Enter はそのボタンの操作に任せる
    if (e.key === 'Enter' && e.target instanceof HTMLButtonElement) return;
    const p = state.problem;
    if (e.key === 'Enter') {
      if (state.solved || state.revealed) newProblem(); else check();
      e.preventDefault();
    } else if (e.key === 'n' || e.key === 'N') newProblem();
    else if (p.slots && /^[1-9]$/.test(e.key)) choose(Number(e.key) - 1);
    else if (p.slots && e.key === 'ArrowRight') moveActive(1);
    else if (p.slots && e.key === 'ArrowLeft') moveActive(-1);
  });
  window.addEventListener('hashchange', () => {
    const spec = decodeId(location.hash.slice(1));
    if (spec && (!state.problem || encodeId(state.problem) !== location.hash.slice(1))) newProblem(spec);
  });
  const spec = decodeId(location.hash.slice(1));
  if (spec) {
    // 共有リンクの問題に合わせて設定の表示もそろえる
    state.level = spec.level;
    if (state.mode !== 'mix') state.mode = spec.mode;
    renderSegs();
  }
  newProblem(spec || undefined);
}

init();
