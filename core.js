// Game core: values for states with >=7 cards come from values.json; smaller states are solved here.
(function (G) {
  const pop = m => { let c = 0; while (m) { m &= m - 1; c++; } return c; };
  const byPop = Array.from({ length: 11 }, () => []);
  for (let m = 0; m < 1024; m++) byPop[pop(m)].push(m);
  const rank = new Int32Array(1024);
  byPop.forEach(l => l.forEach((m, i) => (rank[m] = i)));
  const off = {}; let o = 0;
  for (let n = 10; n >= 7; n--) { off[n] = o; o += byPop[n].length ** 2 * 16; }
  let table = null;
  const memo = new Map();

  function load(b64) {
    const bin = atob(b64), u = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i);
    table = new Float64Array(u.buffer);
  }

  function cmp(a, b) {
    if (a === b) return 0;
    const hi = Math.max(a, b), lo = Math.min(a, b);
    const w = hi - lo >= 3 ? hi : lo;
    return w === a ? 1 : -1;
  }

  function V(a, b, f, s) {
    if (a === 0) return 0.5;
    const n = pop(a);
    if (n >= 7) return table[off[n] + (rank[a] * byPop[n].length + rank[b]) * 16 + f * 4 + s];
    const k = ((a << 10 | b) << 4) | (f << 2) | s;
    let v = memo.get(k);
    if (v === undefined) {
      const M = matrix(a, b, f, s);
      v = solve(M.A, M.ra.length, M.ca.length, false).v;
      memo.set(k, v);
    }
    return v;
  }

  function child(a, b, f, s, firstF) {
    if (f >= 4) return 1;
    if (s >= 4) return 0;
    return firstF ? V(a, b, f, s) : 1 - V(b, a, s, f);
  }

  function actions(S, O) {
    const out = [];
    for (let c = 1; c <= 10; c++) if (S >> (c - 1) & 1) {
      out.push([c, 0]);
      for (let y = 1; y <= 10; y++) if (O >> (y - 1) & 1) out.push([c, y]);
    }
    return out;
  }

  // Row player = first decider F, column player = second decider S. Entry = P(F wins match).
  function matrix(sF, sS, f, s) {
    const ra = actions(sF, sS), ca = actions(sS, sF);
    const A = new Float64Array(ra.length * ca.length);
    for (let i = 0; i < ra.length; i++) for (let j = 0; j < ca.length; j++) {
      const [cf, gf] = ra[i], [cs, gs] = ca[j];
      const nF = sF & ~(1 << (cf - 1)), nS = sS & ~(1 << (cs - 1));
      let v;
      if (gf) v = gf === cs ? child(nF, nS, f + 2, s, 1) : child(nF, nS, f, s + 1, 0);
      else if (gs) v = gs === cf ? child(nF, nS, f, s + 2, 0) : child(nF, nS, f + 1, s, 1);
      else {
        const r = cmp(cf, cs);
        v = r > 0 ? child(nF, nS, f + 1, s, 1) : r < 0 ? child(nF, nS, f, s + 1, 0)
          : nF === 0 ? 0.5 : V(nF, nS, f, s);
      }
      A[i * ca.length + j] = v;
    }
    return { ra, ca, A };
  }

  // Zero-sum matrix game by simplex (Bland's rule). Row player maximises.
  function solve(A, m, n, want) {
    let mn = Infinity, mx = -Infinity;
    for (const v of A) { if (v < mn) mn = v; if (v > mx) mx = v; }
    if (mx - mn < 1e-12) {
      const x = new Float64Array(m), y = new Float64Array(n); x[0] = 1; y[0] = 1;
      return { v: mn, x, y };
    }
    const shift = 1 - mn, R = m, C = n + m, W = C + 1;
    const T = new Float64Array((R + 1) * W);
    for (let i = 0; i < m; i++) {
      for (let j = 0; j < n; j++) T[i * W + j] = A[i * n + j] + shift;
      T[i * W + n + i] = 1; T[i * W + C] = 1;
    }
    for (let j = 0; j < n; j++) T[R * W + j] = -1;
    const basis = new Int32Array(m); for (let i = 0; i < m; i++) basis[i] = n + i;
    const eps = 1e-7;
    for (let it = 0; it < 100000; it++) {
      let pc = -1;
      for (let j = 0; j < C; j++) if (T[R * W + j] < -eps) { pc = j; break; }
      if (pc < 0) break;
      let pr = -1, best = Infinity;
      for (let i = 0; i < R; i++) {
        const a = T[i * W + pc];
        if (a > eps) {
          if (T[i * W + C] < 0) T[i * W + C] = 0;
          const r = T[i * W + C] / a;
          if (pr < 0 || r < best - 1e-12 || (Math.abs(r - best) <= 1e-12 && basis[i] < basis[pr])) { best = r; pr = i; }
        }
      }
      if (pr < 0) break;
      const p = T[pr * W + pc];
      for (let j = 0; j < W; j++) T[pr * W + j] /= p;
      for (let i = 0; i <= R; i++) if (i !== pr) {
        const fct = T[i * W + pc];
        if (fct !== 0) for (let j = 0; j < W; j++) T[i * W + j] -= fct * T[pr * W + j];
      }
      basis[pr] = pc;
    }
    const sum = T[R * W + C];
    const out = { v: 1 / sum - shift };
    if (want) {
      out.y = new Float64Array(n); out.x = new Float64Array(m);
      for (let i = 0; i < R; i++) if (basis[i] < n) out.y[basis[i]] = T[i * W + C] / sum;
      for (let i = 0; i < m; i++) out.x[i] = Math.max(0, T[R * W + n + i] / sum);
    }
    return out;
  }

  // Full analysis of a position from "my" point of view.
  function analyse(mine, theirs, myScore, theirScore, iAmFirst) {
    const [sF, sS, f, s] = iAmFirst ? [mine, theirs, myScore, theirScore] : [theirs, mine, theirScore, myScore];
    const M = matrix(sF, sS, f, s);
    const r = solve(M.A, M.ra.length, M.ca.length, true);
    const acts = iAmFirst ? M.ra : M.ca, p = iAmFirst ? r.x : r.y;
    const opp = iAmFirst ? M.ca : M.ra, q = iAmFirst ? r.y : r.x;
    const sum = a => a.reduce((t, v) => t + v, 0);
    const norm = (acts, p) => { const t = sum(p); return Array.from(p, v => v / t); };
    return {
      win: iAmFirst ? r.v : 1 - r.v,
      mine: summarise(acts, norm(acts, p)),
      theirs: summarise(opp, norm(opp, q)),
    };
  }

  function summarise(acts, p) {
    const cards = {};
    acts.forEach(([c, g], i) => {
      const e = cards[c] || (cards[c] = { card: c, p: 0, guess: 0, targets: {} });
      e.p += p[i];
      if (g) { e.guess += p[i]; e.targets[g] = (e.targets[g] || 0) + p[i]; }
    });
    return Object.values(cards);
  }

  // Raw round game: matrix, both equilibrium strategies, value for F.
  function raw(sF, sS, f, s) {
    const M = matrix(sF, sS, f, s);
    const r = solve(M.A, M.ra.length, M.ca.length, true);
    const nz = a => { const t = a.reduce((u, v) => u + v, 0); return Array.from(a, v => v / t); };
    return { ra: M.ra, ca: M.ca, A: M.A, x: nz(r.x), y: nz(r.y), v: r.v };
  }

  G.Game = { load, analyse, raw, V, pop, cmp };
})(typeof window !== 'undefined' ? window : globalThis);
