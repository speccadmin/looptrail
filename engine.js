/* Loop Trail engine: grid model, random Hamiltonian cycles, logic solver and
   uniqueness-checked puzzle generator. Works in the page, in a Web Worker
   and in Node (for tests). */
(function (root) {
  'use strict';

  function rng(seed) {
    let s = Math.abs(Math.floor(seed)) % 2147483647;
    if (s <= 0) s += 2147483646;
    return () => (s = (s * 16807) % 2147483647) / 2147483647;
  }

  function shuffle(a, rand) {
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(rand() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  // Dots are r*C+c. Edges: all horizontal first, then all vertical.
  function makeGrid(R, C) {
    const V = R * C, eu = [], ev = [], inc = Array.from({ length: V }, () => []);
    const edgeAt = new Int32Array(V * V).fill(-1);
    const add = (a, b) => {
      const e = eu.length;
      eu.push(a); ev.push(b); inc[a].push(e); inc[b].push(e);
      edgeAt[a * V + b] = e; edgeAt[b * V + a] = e;
    };
    for (let r = 0; r < R; r++) for (let c = 0; c < C - 1; c++) add(r * C + c, r * C + c + 1);
    for (let r = 0; r < R - 1; r++) for (let c = 0; c < C; c++) add(r * C + c, (r + 1) * C + c);
    const sq = [];
    for (let r = 0; r < R - 1; r++) for (let c = 0; c < C - 1; c++) {
      const p = r * C + c;
      sq.push([edgeAt[p * V + p + 1], edgeAt[(p + C) * V + p + C + 1], edgeAt[p * V + p + C], edgeAt[(p + 1) * V + p + C + 1]]);
    }
    return { R, C, V, E: eu.length, eu, ev, inc, edgeAt, sq, edge: (a, b) => edgeAt[a * V + b] };
  }

  /* ---------- random Hamiltonian cycle ---------- */

  // 0: not flippable, 1: top+bottom on, 2: left+right on
  function flipKind(on, q) {
    if (on[q[0]] && on[q[1]] && !on[q[2]] && !on[q[3]]) return 1;
    if (on[q[2]] && on[q[3]] && !on[q[0]] && !on[q[1]]) return 2;
    return 0;
  }
  function flip(on, q) { for (const e of q) on[e] ^= 1; }

  function labelCycles(g, on) {
    const comp = new Int32Array(g.V).fill(-1);
    let n = 0;
    for (let v = 0; v < g.V; v++) {
      if (comp[v] >= 0) continue;
      const st = [v]; comp[v] = n;
      while (st.length) {
        const x = st.pop();
        for (const e of g.inc[x]) {
          if (!on[e]) continue;
          const y = g.eu[e] === x ? g.ev[e] : g.eu[e];
          if (comp[y] < 0) { comp[y] = n; st.push(y); }
        }
      }
      n++;
    }
    return { comp, n };
  }

  function randomCycle(g, rand) {
    const { R, C } = g, on = new Uint8Array(g.E);
    // every 2x2 block starts as its own little loop
    for (let r = 0; r < R; r += 2) for (let c = 0; c < C; c += 2) flip(on, g.sq[r * (C - 1) + c]);
    // join blocks along a random spanning tree
    const BR = R / 2, BC = C / 2, parent = Array.from({ length: BR * BC }, (_, i) => i);
    const find = x => (parent[x] === x ? x : (parent[x] = find(parent[x])));
    const links = [];
    for (let r = 0; r < BR; r++) for (let c = 0; c < BC; c++) {
      if (c < BC - 1) links.push([r * BC + c, r * BC + c + 1, (2 * r) * (C - 1) + 2 * c + 1]);
      if (r < BR - 1) links.push([r * BC + c, (r + 1) * BC + c, (2 * r + 1) * (C - 1) + 2 * c]);
    }
    for (const [a, b, s] of shuffle(links, rand)) {
      const fa = find(a), fb = find(b);
      if (fa !== fb) { parent[fa] = fb; flip(on, g.sq[s]); }
    }
    // mix: random square flips, re-merging whenever a flip splits the loop
    const iters = g.V * 30;
    for (let it = 0; it < iters; it++) {
      const si = Math.floor(rand() * g.sq.length), q = g.sq[si];
      if (!flipKind(on, q)) continue;
      flip(on, q);
      const { comp, n } = labelCycles(g, on);
      if (n === 1) continue;
      const cands = [];
      for (let j = 0; j < g.sq.length; j++) {
        if (j === si) continue;
        const k = flipKind(on, g.sq[j]);
        if (!k) continue;
        const e1 = g.sq[j][k === 1 ? 0 : 2], e2 = g.sq[j][k === 1 ? 1 : 3];
        if (comp[g.eu[e1]] !== comp[g.eu[e2]]) cands.push(j);
      }
      if (cands.length) flip(on, g.sq[cands[Math.floor(rand() * cands.length)]]);
      else flip(on, q);
    }
    return on;
  }

  /* ---------- solver ---------- */
  // state.s[e]: 0 unknown, 1 line, 2 no line. end[v]: other end of v's path.

  function newState(g) {
    return { s: new Int8Array(g.E), end: Int32Array.from({ length: g.V }, (_, i) => i), n: 0 };
  }
  function clone(st) { return { s: st.s.slice(), end: st.end.slice(), n: st.n }; }

  function onDeg(g, st, v) {
    let d = 0;
    for (const e of g.inc[v]) if (st.s[e] === 1) d++;
    return d;
  }

  function setEdge(g, st, e, val, q) {
    const cur = st.s[e];
    if (cur === val) return true;
    if (cur !== 0) return false;
    const u = g.eu[e], v = g.ev[e];
    if (val === 1) {
      if (onDeg(g, st, u) >= 2 || onDeg(g, st, v) >= 2) return false;
      st.s[e] = 1;
      const a = st.end[u], b = st.end[v];
      st.n++;
      if (a === v) {
        if (st.n !== g.V) return false; // loop closed too early
      } else {
        st.end[a] = b; st.end[b] = a;
        if (st.n < g.V - 1) {
          const x = g.edgeAt[a * g.V + b];
          if (x >= 0 && st.s[x] === 0) { st.s[x] = 2; q.push(a, b); }
        }
      }
    } else st.s[e] = 2;
    q.push(u, v);
    return true;
  }

  function propagate(g, st, q) {
    while (q.length) {
      const v = q.pop(), I = g.inc[v];
      let on = 0, unk = 0;
      for (const e of I) { const x = st.s[e]; if (x === 1) on++; else if (x === 0) unk++; }
      if (on > 2 || on + unk < 2) return false;
      if (!unk) continue;
      if (on === 2) { for (const e of I) if (st.s[e] === 0 && !setEdge(g, st, e, 2, q)) return false; }
      else if (on + unk === 2) { for (const e of I) if (st.s[e] === 0 && !setEdge(g, st, e, 1, q)) return false; }
    }
    return true;
  }

  function connected(g, st) {
    const seen = new Uint8Array(g.V), stack = [0];
    seen[0] = 1;
    let cnt = 1;
    while (stack.length) {
      const v = stack.pop();
      for (const e of g.inc[v]) {
        if (st.s[e] === 2) continue;
        const w = g.eu[e] === v ? g.ev[e] : g.eu[e];
        if (!seen[w]) { seen[w] = 1; cnt++; stack.push(w); }
      }
    }
    return cnt === g.V;
  }

  function init(g, onEdges) {
    const st = newState(g), q = [];
    for (const e of onEdges) if (!setEdge(g, st, e, 1, q)) return null;
    for (let v = 0; v < g.V; v++) q.push(v);
    return propagate(g, st, q) ? st : null;
  }

  function tryVal(g, st, e, val) {
    const c = clone(st), q = [];
    return setEdge(g, c, e, val, q) && propagate(g, c, q) && connected(g, c) ? c : null;
  }

  // level 0: local rules only; level 1: also one-step "what if" trials
  function logicSolve(g, onEdges, level) {
    const st = init(g, onEdges);
    if (!st) return { ok: false, solved: false, s: null };
    if (level >= 1) {
      let changed = true;
      while (changed) {
        changed = false;
        for (let e = 0; e < g.E; e++) {
          if (st.s[e] !== 0) continue;
          let force = 0;
          if (!tryVal(g, st, e, 1)) force = 2;
          else if (!tryVal(g, st, e, 2)) force = 1;
          if (force) {
            const q = [];
            if (!setEdge(g, st, e, force, q) || !propagate(g, st, q)) return { ok: false, solved: false, s: st.s };
            changed = true;
          }
        }
      }
    }
    let solved = true;
    for (let e = 0; e < g.E; e++) if (st.s[e] === 0) { solved = false; break; }
    return { ok: true, solved, s: st.s };
  }

  // How a person would solve it: local rules until stuck, then one "what if"
  // trial, then local rules again. Returns trials needed, or -1 if stuck.
  function trials(g, onEdges) {
    const st = init(g, onEdges);
    if (!st) return -1;
    let n = 0;
    for (;;) {
      let found = 0, fe = -1;
      for (let e = 0; e < g.E && !found; e++) {
        if (st.s[e] !== 0) continue;
        if (!tryVal(g, st, e, 1)) { found = 2; fe = e; }
        else if (!tryVal(g, st, e, 2)) { found = 1; fe = e; }
      }
      if (!found) break;
      const q = [];
      if (!setEdge(g, st, fe, found, q) || !propagate(g, st, q)) return -1;
      n++;
    }
    for (let e = 0; e < g.E; e++) if (st.s[e] === 0) return -1;
    return n;
  }

  function countSolutions(g, onEdges, limit = 2, maxNodes = 200000) {
    const st0 = init(g, onEdges), sols = [];
    let nodes = 0, aborted = false;
    if (!st0) return { count: 0, sols, nodes, aborted };
    const rec = st => {
      if (sols.length >= limit || aborted) return;
      if (++nodes > maxNodes) { aborted = true; return; }
      if (!connected(g, st)) return;
      let best = -1, bestScore = 99;
      for (let v = 0; v < g.V; v++) {
        let on = 0, unk = 0;
        for (const e of g.inc[v]) { const x = st.s[e]; if (x === 1) on++; else if (x === 0) unk++; }
        if (!unk) continue;
        const score = on === 1 ? unk : unk + 2;
        if (score < bestScore) { bestScore = score; best = v; if (score <= 2) break; }
      }
      if (best < 0) { if (st.n === g.V) sols.push(st.s.slice()); return; }
      let e = -1;
      for (const x of g.inc[best]) if (st.s[x] === 0) { e = x; break; }
      for (const val of [1, 2]) {
        const c = clone(st), q = [];
        if (setEdge(g, c, e, val, q) && propagate(g, c, q)) rec(c);
      }
    };
    rec(st0);
    return { count: sols.length, sols, nodes, aborted };
  }

  /* ---------- generator ---------- */

  // Easy: local rules only. Medium: a few trials. Hard: as many as it takes.
  const maxTrials = (level, size) => (level === 0 ? 0 : level === 1 ? Math.max(2, size >> 2) : Infinity);

  // Medium must need at least one trial, Hard more than Medium allows.
  function generate(opts) {
    const { size, level } = opts, seed = opts.seed >>> 0 || 1;
    const floor = level === 0 ? 0 : level === 1 ? 1 : maxTrials(1, size) + 1;
    let best = null;
    for (let k = 0; k < 8; k++) {
      const p = build(size, level, (seed + k * 7919) % 2147483647 || 1);
      p.seed = seed;
      if (!best || p.trials > best.trials) best = p;
      if (p.trials >= floor) return p;
    }
    return best;
  }

  function build(size, level, seed) {
    const rand = rng(seed), g = makeGrid(size, size);
    const on = randomCycle(g, rand);
    const sol = [];
    for (let e = 0; e < g.E; e++) if (on[e]) sol.push(e);
    const clues = new Set();
    // add clues until local rules alone solve it
    for (let guard = 0; guard < g.E; guard++) {
      const r = logicSolve(g, [...clues], 0);
      if (r.solved) break;
      const cands = sol.filter(e => r.s[e] === 0);
      if (!cands.length) break;
      clues.add(cands[Math.floor(rand() * cands.length)]);
    }
    // then remove every clue the chosen difficulty can do without
    const cap = maxTrials(level, size);
    for (const e of shuffle([...clues], rand)) {
      clues.delete(e);
      const t = trials(g, [...clues]);
      if (t < 0 || t > cap) clues.add(e);
    }
    return { size, level, seed, clues: [...clues].sort((a, b) => a - b), sol, trials: trials(g, [...clues]) };
  }

  /* ---------- puzzle IDs ---------- */
  // Each puzzle has a 7-digit ID that fixes its size, difficulty and seed, so
  // the same ID always draws the same puzzle. Slots: 8 sizes (4-18) x 4 levels
  // (one spare) x 281,250 numbers. An affine scramble makes neighbouring IDs
  // look unrelated, and most typos land on an empty slot and are rejected.
  // Changing generate() or build() changes what every ID draws.
  const ID_M = 9000000, ID_A = 7654321, ID_B = 3141593;
  const ID_INV = (() => {
    let r0 = ID_M, r1 = ID_A, t0 = 0, t1 = 1;
    while (r1) { const q = Math.floor(r0 / r1); [r0, r1] = [r1, r0 - q * r1]; [t0, t1] = [t1, t0 - q * t1]; }
    return ((t0 % ID_M) + ID_M) % ID_M;
  })();

  function makeId(size, level, n) {
    const x = (Math.abs(Math.floor(n)) % (ID_M / 32)) * 32 + level * 8 + (size / 2 - 2);
    return String(1000000 + (ID_A * x + ID_B) % ID_M);
  }

  // Accepts spaces, dashes and the like. Returns null for anything that is not an ID.
  function parseId(text) {
    const d = String(text == null ? '' : text).replace(/\D/g, '');
    if (!/^[1-9]\d{6}$/.test(d)) return null;
    const x = (ID_INV * ((+d - 1000000 - ID_B + ID_M) % ID_M)) % ID_M;
    const size = 4 + 2 * (x % 8), level = Math.floor(x / 8) % 4;
    if (level > 2) return null;
    // integer hash of the slot, so every ID gets its own random stream
    let h = Math.imul(x ^ (x >>> 16), 0x45d9f3b);
    h = Math.imul(h ^ (h >>> 16), 0x45d9f3b);
    h ^= h >>> 16;
    return { id: d, size, level, seed: (h >>> 0) % 2147483646 + 1 };
  }

  function fromId(text) {
    const q = parseId(text);
    if (!q) return null;
    const p = generate(q);
    p.id = q.id;
    return p;
  }

  const api = { rng, makeGrid, randomCycle, logicSolve, countSolutions, generate, labelCycles, trials, makeId, parseId, fromId };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.LoopTrail = api;

  // Web Worker mode
  if (typeof importScripts === 'function' && typeof document === 'undefined') {
    root.onmessage = ev => {
      const t = Date.now();
      const p = generate(ev.data);
      p.ms = Date.now() - t;
      p.req = ev.data.req;
      root.postMessage(p);
    };
  }
})(typeof self !== 'undefined' ? self : this);
