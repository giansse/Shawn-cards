// Adaptive AI: starts from the equilibrium strategy, models the human from past rounds,
// and leans toward a best response only as far as a fixed worst-case safety budget allows.
(function (G) {
  const Game = G.Game;
  const has = (m, c) => (m >> (c - 1)) & 1;
  const cardsOf = m => { const o = []; for (let c = 10; c >= 1; c--) if (has(m, c)) o.push(c); return o; }; // high→low
  const rankOf = (m, c) => cardsOf(m).indexOf(c);
  const bucket = c => (c <= 3 ? 0 : c <= 6 ? 1 : 2);

  const fresh = () => ({
    games: [],            // per finished game: array of cards the human played, by round
    cur: [],              // current game's cards so far
    rank: new Array(10).fill(0), rankN: 0,
    gYes: [0, 0, 0], gN: [0, 0, 0],      // guess decisions by own-card bucket (low/mid/high)
    tRank: new Array(10).fill(0), tN: 0, // guess target as rank among the AI's cards
    rounds: 0,
    llr: 0,               // evidence that the model predicts the human better than the equilibrium does
  });

  function create(saved) {
    let M = fresh();
    if (saved) try { M = Object.assign(fresh(), saved); } catch (e) {}
    const DMAX = 0.05;
    let lastPred = null; // max win-probability the AI risks per round versus a perfect counter-player

    // Predicted distribution over the human's actions in this round.
    function predict(acts, eq, hand, aiHand, round) {
      // equilibrium marginals per card, equilibrium guess rate and targets per card
      const eqC = {}, eqG = {}, eqT = {};
      acts.forEach(([c, g], i) => {
        eqC[c] = (eqC[c] || 0) + eq[i];
        if (g) { eqG[c] = (eqG[c] || 0) + eq[i]; (eqT[c] = eqT[c] || {})[g] = (eqT[c][g] || 0) + eq[i]; }
      });
      const hc = cardsOf(hand), n = hc.length;
      // card scores as pseudo-counts
      const sc = {};
      const rankTot = M.rankN;
      for (const c of hc) {
        let s = 4 * (eqC[c] || 0);
        let age = 0;
        for (let k = M.games.length - 1; k >= 0 && age < 12; k--, age++) {
          if (M.games[k][round] === c) s += 2.5 * Math.pow(0.85, age);
        }
        if (rankTot > 0) s += Math.min(rankTot, 25) * 0.4 * (M.rank[rankOf(hand, c)] / rankTot);
        sc[c] = s;
      }
      const tot = Object.values(sc).reduce((a, b) => a + b, 0) || 1;
      const aiCards = cardsOf(aiHand);
      const w = 0.7 * Math.min(M.tN, 15) / 15;
      // target weights per card: equilibrium targets blended with observed target ranks
      const tw = {};
      acts.forEach(([c, g], i) => {
        if (!g) return;
        const et = eqG[c] > 1e-9 ? (eqT[c][g] || 0) / eqG[c] : 1 / aiCards.length;
        const ot = M.tN ? M.tRank[aiCards.indexOf(g)] / M.tN : 1 / aiCards.length;
        tw[i] = (1 - w) * et + w * ot;
      });
      const twSum = {};
      acts.forEach(([c, g], i) => { if (g) twSum[c] = (twSum[c] || 0) + tw[i]; });
      const q = acts.map(([c, g], i) => {
        const pc = sc[c] / tot;
        const eqRate = eqC[c] > 1e-6 ? (eqG[c] || 0) / eqC[c] : 0.2;
        const b = bucket(c);
        const rate = (eqRate * 3 + M.gYes[b]) / (3 + M.gN[b]);
        if (!g) return pc * (1 - rate);
        return pc * rate * (twSum[c] > 0 ? tw[i] / twSum[c] : 0);
      });
      const qs = q.reduce((a, b) => a + b, 0);
      return q.map(v => v / qs);
    }

    // Choose the AI's action. state from the AI's view.
    function decide({ ai, me, sAi, sMe, aiFirst, round }, adaptive) {
      const R = aiFirst ? Game.raw(ai, me, sAi, sMe) : Game.raw(me, ai, sMe, sAi);
      const m = R.ra.length, n = R.ca.length;
      const myActs = aiFirst ? R.ra : R.ca, hisActs = aiFirst ? R.ca : R.ra;
      const eqMine = aiFirst ? R.x : R.y, eqHis = aiFirst ? R.y : R.x;
      const vAI = aiFirst ? R.v : 1 - R.v;
      // payoff for AI: action i of mine vs action j of his
      const pay = (i, j) => (aiFirst ? R.A[i * n + j] : 1 - R.A[j * n + i]);
      let p = eqMine.slice(), info = { conf: 0, lambda: 0, predict: null };
      const conf = (1 - Math.exp(-M.rounds / 12)) * (1 - Math.exp(-Math.max(0, M.llr) / 3));
      info.conf = conf;
      const q = predict(hisActs, eqHis, me, ai, round);
      // most likely human card, for display
      const pcard = {}; hisActs.forEach(([c], j) => (pcard[c] = (pcard[c] || 0) + q[j]));
      info.predict = Object.entries(pcard).sort((a, b) => b[1] - a[1])[0];
      const ecard = {}, mg = {}, eg = {};
      hisActs.forEach(([c, g], j) => { ecard[c] = (ecard[c] || 0) + eqHis[j]; if (g) { mg[c] = (mg[c] || 0) + q[j]; eg[c] = (eg[c] || 0) + eqHis[j]; } });
      lastPred = { pcard, ecard, mg, eg };
      if (adaptive && conf > 0.02) {
        const ev = myActs.map((_, i) => q.reduce((t, qj, j) => t + qj * pay(i, j), 0));
        let br = 0; ev.forEach((v, i) => { if (v > ev[br]) br = i; });
        const evEq = eqMine.reduce((t, pi, i) => t + pi * ev[i], 0);
        const gain = ev[br] - evEq;
        let worst = Infinity; for (let j = 0; j < hisActs.length; j++) worst = Math.min(worst, pay(br, j));
        const exposure = vAI - worst;
        const delta = DMAX * conf;
        let lam = exposure > 1e-9 ? Math.min(1, delta / exposure) : 1;
        lam *= Math.max(0, Math.min(1, gain / 0.04));
        info.lambda = lam;
        p = p.map((v, i) => (1 - lam) * v + (i === br ? lam : 0));
      }
      let r = Math.random(), k = 0;
      for (; k < p.length - 1; k++) { if (r < p[k]) break; r -= p[k]; }
      const [card, guess] = myActs[k];
      return { card, guess, info };
    }

    // Record what the human did this round.
    // hadChoice: the human actually got to decide whether to guess.
    function observe({ me, ai, round, card, hadChoice, guess }) {
      const rk = rankOf(me, card);
      M.rank[rk]++; M.rankN++;
      M.cur[round] = card;
      if (hadChoice) {
        const b = bucket(card);
        M.gN[b]++;
        if (guess) { M.gYes[b]++; M.tRank[cardsOf(ai).indexOf(guess)]++; M.tN++; }
      }
      M.rounds++;
      if (lastPred) {
        const P = lastPred, fl = v => Math.max(v, 0.02);
        let d = Math.log(fl(P.pcard[card] || 0) / fl(P.ecard[card] || 0));
        if (hadChoice) {
          const pm = (P.mg[card] || 0) / fl(P.pcard[card] || 0), pe = (P.eg[card] || 0) / fl(P.ecard[card] || 0);
          d += guess ? Math.log(fl(pm) / fl(pe)) : Math.log(fl(1 - pm) / fl(1 - pe));
        }
        M.llr = Math.max(-5, Math.min(30, M.llr * 0.97 + d));
        lastPred = null;
      }
      // slow decay so old habits fade
      if (M.rankN > 60) { M.rank = M.rank.map(v => v * 0.98); M.rankN *= 0.98; }
    }
    function endGame() { if (M.cur.length) M.games.push(M.cur); if (M.games.length > 30) M.games.shift(); M.cur = []; }
    function reset() { M = fresh(); }
    function dump() { return JSON.parse(JSON.stringify(M)); }
    return { decide, observe, endGame, reset, dump, get rounds() { return M.rounds; } };
  }

  G.AI = { create };
})(typeof window !== 'undefined' ? window : globalThis);
