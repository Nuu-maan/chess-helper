// node userscript/test/modes_test.js - SuperHuman-like, Brilliant and Tricky helpers
const assert = require('assert');
const C = require('../chess-helper.user.js');
const board = (fen) => C.boardFromFen(fen).board || C.boardFromFen(fen);
const sq = C.sqFromName;

// sacrifice: Bxh7+ offers a bishop for a pawn; a quiet move and an even trade offer nothing
const greek = board('rnbq1rk1/pppn1ppp/4p3/3pP3/1b1P4/2NB1N2/PPP2PPP/R1BQK2R w KQ - 0 7');
assert.strictEqual(C.sacrificeOf(greek, 'd3h7', 'w'), 2);
assert.ok(C.sacrificeOf(greek, 'e1g1', 'w') <= 0);
const trade = board('4k3/8/2p5/3n4/8/2N5/8/4K3 w - - 0 1');
assert.ok(C.sacrificeOf(trade, 'c3d5', 'w') <= 0);
// a pinned piece cannot capture
const pin = board('4k3/4n3/8/3P4/8/8/8/4R1K1 b - - 0 1');
assert.strictEqual(C.exchangeGain(pin, sq('d5'), 'b'), 0);
assert.strictEqual(C.grabMove(pin, 'b'), '');
assert.strictEqual(C.grabMove(board('4k3/8/8/3q4/8/8/8/3RK3 w - - 0 1'), 'w'), 'd1d5');

const start = 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
assert.strictEqual(C.childFen(start, board(start), 'e2e4').fen.split(' ').slice(1, 4).join(' '), 'b KQkq e3');

// SuperHuman-like: 1000 games of 40 moves; every position offers moves from best to very bad
const cands = [30, 20, 0, -20, -60, -120, -220, -300, -450, -900].map((cp, i) => ({move: ['e2e4', 'd2d4', 'g1f3', 'c2c4', 'e2e3', 'b1c3', 'g2g3', 'b2b3', 'a2a3', 'h2h4'][i], cp, mate: null}));
let low = 1, high = 0, accLow = 100, accHigh = 0;
for (let g = 0; g < 1000; g++) {
    const m = new C.Meter();
    for (let i = 0; i < 40; i++) {
        const p = C.superHumanPick(board(start), cands, m, Math.random);
        m.add(p.accuracy, p.blunder);
    }
    low = Math.min(low, m.blunders / m.n); high = Math.max(high, m.blunders / m.n);
    accLow = Math.min(accLow, m.mean()); accHigh = Math.max(accHigh, m.mean());
}
assert.ok(low >= 0.2 && high <= 0.45, 'blunder share ' + low + ' - ' + high);
assert.ok(accLow >= 70 && accHigh <= 80, 'accuracy ' + accLow + ' - ' + accHigh);
assert.strictEqual(C.superHumanPick(board(start), [{move: 'e2e4', mate: 1, cp: null}, cands[5]], new C.Meter(), () => 0).index, 0);

// Tricky learning: taking the bait raises its odds, refusing it marks the position
const trick = {key: 'k e2e4', baits: [{kind: 'grab', move: 'a7a6'}]};
const took = C.learnTrick(null, trick, 'a7a6'), refused = C.learnTrick(null, trick, 'h7h6');
assert.ok(C.trickOdds(took, 'grab') > C.trickOdds(null, 'grab'));
assert.ok(C.trickOdds(refused, 'grab') < C.trickOdds(null, 'grab'));
assert.deepStrictEqual(refused.refused, ['k e2e4']);

console.log('modes ok: blunders ' + Math.round(low * 100) + '-' + Math.round(high * 100) + ' %, accuracy ' + accLow.toFixed(1) + '-' + accHigh.toFixed(1));
