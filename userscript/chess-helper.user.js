// ==UserScript==
// @name         Super Chess - best move on any chess website (no AI)
// @namespace    https://github.com/hhhhhahajnzannzj/chess-helper
// @version      2.11.0
// @description  Reads the board of the page (any chess website), finds the move with Stockfish 19 or Patricia 5.1 (Aggressive) in your browser and draws the boxes and the arrow on the board. Traps and gambits, Human-Like (elo adapts to a higher-rated opponent), block other squares, Auto move on any page with a free-text delay box (Human, 1s, 0.5s: Human plays with natural varying timing, faster on easy moves and bullet pace on a low clock; a number of seconds is exact), Turn sound, opening name, PC / Mobile layout, Smart Clock (risk), Danger check, Safe-Move mode, opening + top replies. The engine search was upgraded (stronger narrow MultiPV search, deeper check of close moves, wider Best/Mid/Worst pass, more hash and think time). The helper window opens by itself.
// @author       Super Chess
// @license      GPL-3.0-or-later
// @match        *://*/*
// @run-at       document-start
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        unsafeWindow
// @connect      cdn.jsdelivr.net
// @connect      unpkg.com
// @connect      raw.githubusercontent.com
// @connect      github.com
// @connect      lichess.org
// @connect      tablebase.lichess.ovh
// @downloadURL  https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/chess-helper.user.js
// @updateURL    https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/chess-helper.user.js
// ==/UserScript==

/*
 * Chess Helper for websites.
 *
 *  - It reads the pieces from the page itself (the web page's own board), so nothing is screenshotted and no AI is used. It works
 *    on chess.com and lichess.org and on other chess websites whose board is made of HTML/SVG pieces (not a canvas picture).
 *  - Stockfish 19 (lite, WebAssembly, one thread, the build Chess.com sponsors) and Patricia 5.1 (built for the browser from
 *    this project's repository) run IN YOUR BROWSER. They are downloaded once and kept in the browser.
 *  - On YOUR turn the blue boxes and the arrow show the move. With Auto move ON the helper also plays the suggested move on the
 *    board by itself, on any page that has a board (the switch is remembered on this browser). After your move it waits for your opponent.
 *  - It sends nothing about you anywhere. On a page without a chess board it does nothing.
 *
 * Use it at your own risk: the big chess sites forbid engine help and auto-play in games against other people, and can close the account.
 * Stockfish.js is GPL-3.0 (c) the Stockfish developers and Chess.com, LLC; Patricia is MIT (c) Adam Kulju.
 */
(function () {
    'use strict';

    // ====================================================================== pure logic (also tested with Node)
    // Board = array of 64 characters, index 0 = a8 ... 63 = h1 (row 0 = rank 8). Upper case = White, lower case = Black, '.' = empty.
    const FILES = 'abcdefgh';
    const START_BOARD = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR'.split('');
    const PIECE_NAMES = {p: 'Pawn', n: 'Knight', b: 'Bishop', r: 'Rook', q: 'Queen', k: 'King'};

    const idx = (file, rank) => (7 - rank) * 8 + file;                 // file 0..7 (a..h), rank 0..7 (1..8)
    const fileOf = (i) => i % 8;
    const rankOf = (i) => 7 - Math.floor(i / 8);
    const sqName = (i) => FILES[fileOf(i)] + (rankOf(i) + 1);
    const sqFromName = (s) => idx(FILES.indexOf(s[0]), Number(s[1]) - 1);
    const colorOf = (ch) => (ch === '.' ? null : (ch === ch.toUpperCase() ? 'w' : 'b'));
    const other = (c) => (c === 'w' ? 'b' : 'w');
    const sameBoard = (a, b) => !!a && !!b && a.length === b.length && a.every((v, i) => v === b[i]);

    /** Is the king of this colour attacked? (used to find out whose turn it is, and to refuse impossible boards) */
    function kingAttacked(board, color) {
        const king = color === 'w' ? 'K' : 'k';
        const k = board.indexOf(king);
        if (k < 0) return false;
        const kf = fileOf(k), kr = rankOf(k);
        const enemy = (ch, set) => ch !== '.' && colorOf(ch) !== color && set.indexOf(ch.toLowerCase()) >= 0;
        // pawns: a White king is attacked by Black pawns above it (rank + 1), a Black king by White pawns below it
        const pr = color === 'w' ? kr + 1 : kr - 1;
        for (const df of [-1, 1]) {
            const f = kf + df;
            if (f >= 0 && f < 8 && pr >= 0 && pr < 8 && enemy(board[idx(f, pr)], 'p')) return true;
        }
        for (const [df, dr] of [[1, 2], [2, 1], [-1, 2], [-2, 1], [1, -2], [2, -1], [-1, -2], [-2, -1]]) {
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'n')) return true;
        }
        for (let df = -1; df <= 1; df++) {
            for (let dr = -1; dr <= 1; dr++) {
                if (!df && !dr) continue;
                const f = kf + df, r = kr + dr;
                if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'k')) return true;
            }
        }
        const rays = [[1, 0, 'rq'], [-1, 0, 'rq'], [0, 1, 'rq'], [0, -1, 'rq'], [1, 1, 'bq'], [1, -1, 'bq'], [-1, 1, 'bq'], [-1, -1, 'bq']];
        for (const [df, dr, set] of rays) {
            let f = kf + df, r = kr + dr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                const ch = board[idx(f, r)];
                if (ch !== '.') {
                    if (enemy(ch, set)) return true;
                    break;
                }
                f += df;
                r += dr;
            }
        }
        return false;
    }

    /** The colour of the pieces that ARRIVED on a square between two boards (= the side that just moved), or null when unclear. */
    function moverOf(prev, cur) {
        let w = false, b = false;
        for (let i = 0; i < 64; i++) {
            if (cur[i] !== '.' && cur[i] !== prev[i]) {
                if (colorOf(cur[i]) === 'w') w = true;
                else b = true;
            }
        }
        return w === b ? null : (w ? 'w' : 'b');
    }

    /** The colour that just moved according to the highlighted last-move squares (exactly one of them holds a piece), or null. */
    function moverFromLast(board, last) {
        if (!last || last.length !== 2) return null;
        const occupied = last.filter((i) => board[i] !== '.');
        return occupied.length === 1 ? colorOf(board[occupied[0]]) : null;
    }

    function boardIsSane(board) {
        let wk = 0, bk = 0, n = 0;
        for (const ch of board) {
            if (ch === 'K') wk++;
            else if (ch === 'k') bk++;
            if (ch !== '.') n++;
        }
        if (wk !== 1 || bk !== 1 || n > 32) return false;
        for (let f = 0; f < 8; f++) {
            for (const r of [0, 7]) {
                const ch = board[idx(f, r)];
                if (ch === 'P' || ch === 'p') return false;
            }
        }
        return true;
    }

    /**
     * Follows the game from board to board: whose turn it is, which castlings are still possible, the en passant square.
     * (a page shows pieces only, so this is worked out from what was seen.)
     */
    class PositionTracker {
        constructor() {
            this.reset();
        }

        reset() {
            this.prev = null;
            this.turn = null;
            this.turnGuessed = false;
            this.lost = {K: false, Q: false, k: false, q: false};
            this.ep = '-';
        }

        /**
         * The FEN of a position that is predicted (after `uci` was played from `board`): the same castling and en-passant fields that
         * observe() will produce when the page really shows it. Nothing is changed.
         */
        predictFen(board, uci, turn) {
            const after = applyUci(board, uci);
            const need = {K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r']};
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (!this.lost[key] && after[ki] === kc && after[ri] === rc) rights += key;
            }
            let ep = '-';
            const mv = parseUci(uci);
            if (mv) {
                const pc = after[mv.to];
                if ((pc === 'P' || pc === 'p') && fileOf(mv.from) === fileOf(mv.to) && Math.abs(rankOf(mv.from) - rankOf(mv.to)) === 2) {
                    if ((pc === 'P') === (turn === 'b')) ep = sqName(idx(fileOf(mv.from), (rankOf(mv.from) + rankOf(mv.to)) / 2));
                }
            }
            return {fen: boardToFen(after, turn, rights, ep), board: after};
        }

        /**
         * @param board  the 64 characters
         * @param last   indexes of the squares the page highlights as the last move (may be empty)
         * @param bottom the colour at the bottom of the screen ('w' or 'b')
         * @returns {fen, turn, turnGuessed} or null when the board is impossible
         */
        observe(board, last, bottom) {
            if (!boardIsSane(board)) return null;
            const atStart = sameBoard(board, START_BOARD);
            if (atStart) {
                this.reset();
                this.turn = 'w';
            } else if (this.prev && !sameBoard(this.prev, board)) {
                let changed = 0, before = 0, after = 0;
                for (let i = 0; i < 64; i++) {
                    if (this.prev[i] !== board[i]) changed++;
                    if (this.prev[i] !== '.') before++;
                    if (board[i] !== '.') after++;
                }
                if (changed > 4 || after > before) {            // a jump in the move list, a take-back or another game: forget the old castling memory
                    this.lost = {K: false, Q: false, k: false, q: false};
                    this.ep = '-';
                }
                const mover = moverOf(this.prev, board);
                this.turn = mover ? other(mover) : null;
                this.turnGuessed = false;
            }
            // the page's own "last move" squares are the best clue: the piece that stands on one of them has just moved
            const hint = moverFromLast(board, last);
            if (hint) {
                this.turn = other(hint);
                this.turnGuessed = false;
            }
            if (!this.turn) {
                this.turn = bottom || 'w';                      // no clue at all: assume it is the turn of the side at the bottom
                this.turnGuessed = true;
            }
            if (kingAttacked(board, other(this.turn))) {        // the side that is NOT to move cannot be in check: the turn was wrong
                if (kingAttacked(board, this.turn)) return null;
                this.turn = other(this.turn);
                this.turnGuessed = true;
            }
            // castling rights: gone for good as soon as a king or a rook was seen away from its home square
            const need = {K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r']};
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (board[ki] !== kc || board[ri] !== rc) this.lost[key] = true;
                if (!this.lost[key]) rights += key;
            }
            // en passant: the last move was a pawn that went two squares
            this.ep = '-';
            if (last && last.length === 2) {
                for (const [a, b] of [[last[0], last[1]], [last[1], last[0]]]) {
                    const pc = board[b];
                    if ((pc === 'P' || pc === 'p') && fileOf(a) === fileOf(b) && Math.abs(rankOf(a) - rankOf(b)) === 2 && board[a] === '.') {
                        const mid = idx(fileOf(a), (rankOf(a) + rankOf(b)) / 2);
                        if ((pc === 'P') === (this.turn === 'b')) this.ep = sqName(mid);
                    }
                }
            }
            this.prev = board.slice();
            return {fen: boardToFen(board, this.turn, rights, this.ep), turn: this.turn, turnGuessed: this.turnGuessed};
        }
    }

    /**
     * The move (UCI) that turns `prev` into `cur`, or null when it was not exactly one move (a jump, a take-back, another game).
     */
    function inferMove(prev, cur) {
        const mover = moverOf(prev, cur);
        if (!mover) return null;
        const froms = [], tos = [];
        for (let i = 0; i < 64; i++) {
            if (prev[i] !== '.' && colorOf(prev[i]) === mover && prev[i] !== cur[i]) froms.push(i);
            if (cur[i] !== '.' && colorOf(cur[i]) === mover && cur[i] !== prev[i]) tos.push(i);
        }
        for (const f of froms) {
            for (const t of tos) {
                if (f === t) continue;
                const pc = prev[f];
                let promo = '';
                if ((pc === 'P' || pc === 'p') && (rankOf(t) === 7 || rankOf(t) === 0) && cur[t].toLowerCase() !== 'p') promo = cur[t].toLowerCase();
                const uci = sqName(f) + sqName(t) + promo;
                if (sameBoard(applyUci(prev, uci), cur)) return uci;
            }
        }
        return null;
    }

    const PIECE_POINTS = {p: 1, n: 3, b: 3, r: 5, q: 9, k: 0};
    /** Material of one colour in pawns (for the "brilliant" check of move classification). */
    function materialOf(board, color) {
        let m = 0;
        for (const c of board) if (c !== '.' && colorOf(c) === color) m += PIECE_POINTS[c.toLowerCase()] || 0;
        return m;
    }

    function boardToFen(board, turn, rights, ep) {
        const rows = [];
        for (let r = 0; r < 8; r++) {
            let s = '', empty = 0;
            for (let f = 0; f < 8; f++) {
                const ch = board[r * 8 + f];
                if (ch === '.') {
                    empty++;
                } else {
                    if (empty) s += empty;
                    empty = 0;
                    s += ch;
                }
            }
            if (empty) s += empty;
            rows.push(s);
        }
        return rows.join('/') + ' ' + turn + ' ' + (rights || '-') + ' ' + (ep || '-') + ' 0 1';
    }

    /** "e2e4" / "e7e8q" -> {from, to, promo} */
    function parseUci(m) {
        if (!m || m.length < 4 || m === '(none)' || m === '0000') return null;
        return {from: sqFromName(m.slice(0, 2)), to: sqFromName(m.slice(2, 4)), promo: m[4] || ''};
    }

    function describeMove(board, mv) {
        const pc = board[mv.from];
        const name = PIECE_NAMES[(pc || 'p').toLowerCase()] || 'Piece';
        const take = board[mv.to] !== '.' ? ' takes' : ' to';
        return 'Move the ' + name + ' ' + sqName(mv.from) + take + ' ' + sqName(mv.to) + (mv.promo ? ' (becomes ' + (PIECE_NAMES[mv.promo] || mv.promo) + ')' : '');
    }

    function evalText(cp, mate, turn) {
        if (mate !== null && mate !== undefined) {
            const m = Math.abs(mate);
            return (mate > 0 ? 'Checkmate in ' : 'You get mated in ') + m + (m === 1 ? ' move' : ' moves');
        }
        if (cp === null || cp === undefined) return '';
        const v = cp / 100;
        return 'Eval ' + (v >= 0 ? '+' : '') + v.toFixed(2) + ' for the side to move';
    }

    /** Parses one UCI "info" line: {cp, mate, pv[]} or null */
    function parseInfo(line) {
        if (line.indexOf('info ') !== 0 || line.indexOf(' score ') < 0) return null;
        const t = line.split(/\s+/);
        const out = {cp: null, mate: null, pv: [], multipv: 1};
        for (let i = 0; i < t.length; i++) {
            if (t[i] === 'multipv') out.multipv = Number(t[i + 1]);
            else if (t[i] === 'cp') out.cp = Number(t[i + 1]);
            else if (t[i] === 'mate') out.mate = Number(t[i + 1]);
            else if (t[i] === 'pv') {
                out.pv = t.slice(i + 1);
                break;
            }
        }
        return out;
    }

    /** A move on a board: returns the new board (castling and en passant are handled). Used to rate moves, never to play them. */
    function applyUci(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return board.slice();
        const b = board.slice();
        const pc = b[mv.from];
        const isPawn = pc === 'P' || pc === 'p', isKing = pc === 'K' || pc === 'k';
        if (isPawn && fileOf(mv.from) !== fileOf(mv.to) && b[mv.to] === '.') b[idx(fileOf(mv.to), rankOf(mv.from))] = '.';      // en passant
        if (isKing && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) {                                                         // castling: the rook jumps too
            const rank = rankOf(mv.from), kingSide = fileOf(mv.to) > fileOf(mv.from);
            b[idx(kingSide ? 5 : 3, rank)] = b[idx(kingSide ? 7 : 0, rank)];
            b[idx(kingSide ? 7 : 0, rank)] = '.';
        }
        b[mv.to] = mv.promo ? (colorOf(pc) === 'w' ? mv.promo.toUpperCase() : mv.promo.toLowerCase()) : pc;
        b[mv.from] = '.';
        return b;
    }

    /** How "natural" a move looks to a person: captures, castling, promotions and checks are a little more likely (see HumanLike). */
    function naturalness(board, uci) {
        let p = 1.0;
        try {
            const mv = parseUci(uci);
            if (!mv) return p;
            const pc = board[mv.from];
            const isPawn = pc === 'P' || pc === 'p';
            if (board[mv.to] !== '.' || (isPawn && fileOf(mv.from) !== fileOf(mv.to))) p *= 1.35;
            if ((pc === 'K' || pc === 'k') && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) p *= 1.2;
            if (mv.promo) p *= 1.3;
            if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) p *= 1.25;
        } catch (e) { /* a damaged move: no preference */ }
        return p;
    }


    // ====================================================================== Human-Like and "Type your elo" (a port of the app's HumanLike / Strength)
    const Rng = {
        gauss(rnd) {
            let u = 0, v = 0;
            while (u === 0) u = rnd();
            while (v === 0) v = rnd();
            return Math.sqrt(-2.0 * Math.log(u)) * Math.cos(2.0 * Math.PI * v);
        }
    };
    const MATE_SCORE = 30000;
    const ACC = {TARGET: 77.5, LOW: 70, HIGH: 85, DEFAULT_ELO: 1500, ELO_MIN: 100, ELO_MAX: 3000, ELO_FULL: 2700};

    /** The score of an engine line in centipawns from the mover's view; a mate counts as +-(30000 - moves). */
    function lineScore(l) {
        if (l.mate !== null && l.mate !== undefined) return l.mate > 0 ? MATE_SCORE - l.mate : -MATE_SCORE + Math.abs(l.mate);
        return l.cp === null || l.cp === undefined ? 0 : l.cp;
    }

    /** Lichess win chance (0..100) of a score in centipawns. */
    function winPct(cp) {
        const c = Math.max(-1000, Math.min(1000, cp));
        return 50 + 50 * (2 / (1 + Math.exp(-0.00368208 * c)) - 1);
    }

    /** Lichess accuracy (0..100) of a move that lost this many points of win chance. */
    function moveAccuracy(winLoss) {
        const a = 103.1668 * Math.exp(-0.04354 * Math.max(0, winLoss)) - 3.1669;
        return Math.max(0, Math.min(100, a));
    }

    /**
     * How much a Human-Like slip may cost. The accuracy is only given away when the game is already clearly won: in an equal or a worse
     * position every move is played (almost) as well as it can be, so a piece is never thrown away. Win chances are in percent points.
     */
    function safeLimits(elo, bestWin, bestCp) {
        const k = elo <= 1000 ? 1.0 : elo >= 2400 ? 0.7 : 1.0 - 0.3 * (elo - 1000) / 1400;      // a stronger rating slips a little less
        let cap, floor;
        if (bestWin >= 85) { cap = 16; floor = 72; }
        else if (bestWin >= 75) { cap = 14; floor = 64; }
        else if (bestWin >= 60) { cap = 12; floor = 0; }
        else if (bestWin >= 45) { cap = 10; floor = 0; }
        else { cap = 4; floor = 0; }
        return {cap: Math.min(cap * k, 16), floor, cp: bestCp > 300 ? 260 : 160};          // never a blunder: a slip costs at most 16 win-chance points (a mistake, move accuracy about 48 %), and only in a position that can take it
    }

    function clampElo(e) {
        return Math.max(ACC.ELO_MIN, Math.min(ACC.ELO_MAX, e));
    }

    /**
     * The rating Human-Like plays like. When the opponent's rating (read from the page) is higher than mine, it plays just below
     * the opponent's (enemy 2500, me 2000 -> 2450); otherwise like my own rating. 0 = not known.
     */
    function humanEloFor(me, opp) {
        const m = Number(me) >= ACC.ELO_MIN ? clampElo(Number(me)) : 0;
        const o = Number(opp) >= ACC.ELO_MIN ? clampElo(Number(opp)) : 0;
        if (o > 0 && (m === 0 || o > m)) return clampElo(Math.max(m, o - 50));
        return m;
    }

    /** The rating the helper plays like: a rating picked by hand wins; otherwise (auto) the page's ratings, adapted to the opponent. */
    function effectiveElo(me, opp, ratingSetting) {
        if (ratingSetting && ratingSetting !== 'auto') {
            const n = parseInt(ratingSetting, 10);
            return Number.isFinite(n) && n >= ACC.ELO_MIN ? Math.min(n, ACC.ELO_MAX) : 0;
        }
        return humanEloFor(me, opp);
    }

    /** The noise (centipawns) the typed elo adds to every move's score. */
    function sigmaOf(elo) {
        if (elo >= ACC.ELO_FULL) return 0;
        return 12 + 380 * Math.exp(-(elo - 400) / 520.0);
    }

    function randomChance(elo) {
        if (elo >= 1000) return 0;
        return Math.max(0, (1000 - elo) / 600.0 * 0.30);
    }

    function lossCap(elo) {
        if (elo <= 600) return 75;
        if (elo >= 2600) return 24;
        const t = [[600, 75], [1000, 62], [1400, 48], [1800, 38], [2200, 30], [2600, 24]];
        for (let i = 1; i < t.length; i++) {
            if (elo <= t[i][0]) {
                const f = (elo - t[i - 1][0]) / (t[i][0] - t[i - 1][0]);
                return t[i - 1][1] + f * (t[i][1] - t[i - 1][1]);
            }
        }
        return 24;
    }

    function blurOf(elo) {
        return Math.max(0.5, sigmaOf(Math.min(elo, ACC.ELO_FULL)) / 22.0);
    }

    /** Remembers the accuracy of the moves chosen so far in this game. */
    class Meter {
        constructor() {
            this.reset();
        }

        reset() {
            this.sum = 0;
            this.n = 0;
            this.blunders = 0;
            this.blunderTarget = 0.27 + Math.random() * 0.08;                        // SuperHuman-like: this game's share of blunders
            this.last = 100;
            this.target = ACC.LOW + 2 + Math.random() * 6;                            // every game has its own form (71..77 % aimed; what is reached is a little higher), so it does not always end at the same number
        }

        add(a, blunder) {
            if (blunder) this.blunders++;
            this.sum += a;
            this.last = a;
            this.n++;
        }

        mean() {
            return this.n === 0 ? (this.target || ACC.TARGET) : this.sum / this.n;
        }
    }

    /**
     * "Type your elo" alone (Human-Like OFF): a noisy pick, the lower the elo the bigger the noise.
     * @param cands [{move, cp, mate}] best first
     * @returns index into cands
     */
    function strengthPick(cands, elo, rnd) {
        const n = cands.length;
        if (n <= 1 || elo >= ACC.ELO_FULL) return 0;
        const sc = cands.map(lineScore);
        if (sc[0] >= MATE_SCORE - 1) return 0;                          // a mate in one is always played
        const rc = randomChance(elo);
        if (rc > 0 && rnd() < rc) {
            const i = Math.floor(rnd() * n);
            if (sc[i] > -MATE_SCORE + 200) return i;
        }
        const sg = sigmaOf(elo), cap = elo < 1600 ? 1500 : 3000;
        let best = 0, bestV = -1e18;
        for (let i = 0; i < n; i++) {
            const s = Math.max(-cap, Math.min(cap, sc[i]));
            const v = s + Rng.gauss(rnd) * sg;
            if (v > bestV) {
                bestV = v;
                best = i;
            }
        }
        return best;
    }

    /** The expected accuracy when a move is picked with the weight prior * exp(-slip * beta) (a negative beta even prefers the bigger slips). */
    function expectedAcc(ok, seen, prior, acc, beta) {
        let s = 0, a = 0;
        for (let i = 0; i < ok.length; i++) {
            if (!ok[i]) continue;
            const w = prior[i] * Math.exp(-seen[i] * beta);
            s += w;
            a += w * acc[i];
        }
        return s <= 0 ? 100 : a / s;
    }

    /**
     * Human-Like: picks a move that a person of this elo could play, and keeps the accuracy of the whole game between 70 and 85 %.
     * @param board  the 64-character board (to know captures and checks)
     * @param cands  [{move, cp, mate}] best first (the engine's MultiPV lines)
     * @param elo    the typed elo (0 = none typed: the default profile is used)
     * @param meter  accuracy of this game so far (read only here)
     * @param boost  optional function(move) -> factor that makes a move more likely (Aggressive uses it)
     * @returns {index, accuracy}
     */
    function humanPick(board, cands, elo, meter, rnd, boost) {
        const n = cands.length;
        if (n <= 1) return {index: 0, accuracy: 100};
        const e = elo <= 0 ? ACC.DEFAULT_ELO : clampElo(elo);
        const sc = cands.map(lineScore);
        if (sc[0] >= MATE_SCORE - 1) return {index: 0, accuracy: 100};
        const best = winPct(sc[0]);
        const loss = [], acc = [], seen = [], prior = [], ok = [];
        const bl = Math.min(4, blurOf(e));                                    // the rating changes the slips a little, it does not make the play dumber
        const safe = safeLimits(e, best, sc[0]);
        if (meter.last < 62) safe.cap = Math.min(safe.cap, 2.5);                // after a slip the next move is near the best: slips are spread out, like a person's
        let okCount = 0;
        for (let i = 0; i < n; i++) {
            loss[i] = Math.max(0, best - winPct(sc[i]));
            acc[i] = moveAccuracy(loss[i]);
            // a slip is allowed only when it keeps the game: small win-chance loss, no real material loss, never a mate against us
            ok[i] = i === 0 || (loss[i] <= safe.cap && winPct(sc[i]) >= safe.floor && sc[0] - sc[i] <= safe.cp && sc[i] > -MATE_SCORE + 200);
            if (ok[i]) okCount++;
            seen[i] = Math.max(0, loss[i] + (i === 0 ? 0 : Rng.gauss(rnd) * bl));
            prior[i] = naturalness(board, cands[i].move) * (boost ? boost(cands[i].move) : 1);
        }
        if (okCount < 2) return {index: 0, accuracy: acc[0]};
        const gain = Math.min(8.0, 0.15 * meter.n);
        const tgt = meter.target || ACC.TARGET;
        let steer = tgt + gain * (tgt - meter.mean());                        // behind the target: play more accurately
        steer = Math.max(60, Math.min(99.5, steer));                         // only a short correction goes low: the target of the game itself is 74-81 %
        // find the weight that gives the wanted accuracy (the accuracy grows with beta)
        const BMIN = -0.8, BMAX = 4;
        let beta;
        if (steer >= expectedAcc(ok, seen, prior, acc, BMAX)) beta = BMAX;
        else if (steer <= expectedAcc(ok, seen, prior, acc, BMIN)) beta = BMIN;
        else {
            let lo = BMIN, hi = BMAX;
            for (let k = 0; k < 45; k++) {
                const mid = (lo + hi) / 2;
                if (expectedAcc(ok, seen, prior, acc, mid) < steer) lo = mid;
                else hi = mid;
            }
            beta = (lo + hi) / 2;
        }
        let total = 0;
        const w = [];
        for (let i = 0; i < n; i++) {
            w[i] = ok[i] ? prior[i] * Math.exp(-seen[i] * beta) : 0;
            total += w[i];
        }
        let pick = 0;
        if (total > 0) {
            let x = rnd() * total;
            for (let i = 0; i < n; i++) {
                x -= w[i];
                if (x <= 0 && w[i] > 0) {
                    pick = i;
                    break;
                }
            }
        }
        return {index: pick, accuracy: acc[pick]};
    }


    // ====================================================================== SuperHuman-like, Brilliant and Tricky (pure parts, tested with Node)
    // A blunder is what the game review calls one: the move loses 20 or more points of win chance.
    const SUPER = {BLUNDER: 20, MAX_LOSS: 55, RATE_LOW: 0.2, RATE_HIGH: 0.45, ACC_AIM: 75};

    /**
     * SuperHuman-like: 20-45 % of the moves are blunders, the average move accuracy stays 70-80 %.
     * @returns {index, accuracy, blunder}
     */
    function superHumanPick(board, cands, meter, rnd) {
        const sc = cands.map(lineScore);
        if (cands.length <= 1 || sc[0] >= MATE_SCORE - 1) return {index: 0, accuracy: 100, blunder: false};        // a mate in one is played
        const best = winPct(sc[0]);
        const loss = sc.map((x) => Math.max(0, best - winPct(x)));
        const acc = loss.map(moveAccuracy);
        const safe = [], bad = [];
        for (let i = 0; i < cands.length; i++) {
            if (i > 0 && sc[i] <= -MATE_SCORE + 200) continue;                                // never a move that gets mated by force
            if (loss[i] < SUPER.BLUNDER) safe.push(i);
            else if (loss[i] <= SUPER.MAX_LOSS) bad.push(i);
        }
        const n = meter.n + 1, target = meter.blunderTarget;
        let chance = target + 0.35 * (target * meter.n - meter.blunders) + (meter.n ? 0.03 * (meter.mean() - SUPER.ACC_AIM) : 0);
        if (meter.n >= 3 && (meter.blunders + 1) / n > SUPER.RATE_HIGH) chance = 0;
        else if (meter.n >= 5 && meter.blunders / n < SUPER.RATE_LOW) chance = 1;
        const blunder = bad.length > 0 && rnd() < chance;
        const pool = blunder ? bad : safe;
        // the accuracy this move should have so that the game's average lands on the aim
        let want = SUPER.ACC_AIM * n - (meter.n ? meter.mean() * meter.n : 0);
        if (!blunder) want = Math.max(want, 62);
        want = Math.max(35, Math.min(99, want));
        // a blunder that still leaves a game (win chance 20+) is preferred: a lost position has nothing left to blunder
        const w = pool.map((i) => naturalness(board, cands[i].move) * Math.exp(-Math.abs(acc[i] - want) / 6) * (blunder && best - loss[i] < 20 ? 0.1 : 1));
        let x = rnd() * w.reduce((a, b) => a + b, 0), pick = pool[pool.length - 1];
        for (let k = 0; k < pool.length; k++) {
            x -= w[k];
            if (x <= 0) { pick = pool[k]; break; }
        }
        return {index: pick, accuracy: acc[pick], blunder};
    }

    const VALUE = {p: 1, n: 3, b: 3, r: 5, q: 9, k: 100};

    /** What the side `color` can win by capturing on `sq` (static exchange, cheapest attacker first, king safety respected). */
    function exchangeGain(board, sq, color) {
        const victim = board[sq];
        if (victim === '.' || colorOf(victim) === color) return 0;
        let from = -1;
        for (const i of attackersOf(board, sq, color)) {
            const b = board.slice();
            b[sq] = b[i];
            b[i] = '.';
            if (kingAttacked(b, color)) continue;                                             // pinned, or the king would step into check
            if (from < 0 || VALUE[board[i].toLowerCase()] < VALUE[board[from].toLowerCase()]) from = i;
        }
        if (from < 0) return 0;
        const b = board.slice();
        b[sq] = b[from];
        b[from] = '.';
        return Math.max(0, VALUE[victim.toLowerCase()] - exchangeGain(b, sq, other(color)));
    }

    /** The opponent's most winning capture on this board: {gain, sq}. */
    function bestGrab(board, color) {
        let gain = 0, sq = -1;
        for (let i = 0; i < 64; i++) {
            if (board[i] === '.' || colorOf(board[i]) === color) continue;
            const g = exchangeGain(board, i, color);
            if (g > gain) { gain = g; sq = i; }
        }
        return {gain, sq};
    }

    /** How many points of material the move offers: what the opponent can then win, minus what the move itself captured. */
    function sacrificeOf(board, uci, turn) {
        const mv = parseUci(uci);
        if (!mv || board[mv.from] === '.') return 0;
        const took = board[mv.to] === '.' ? 0 : VALUE[board[mv.to].toLowerCase()];
        return bestGrab(applyUci(board, uci), other(turn)).gain - took;
    }

    /** The capture a person would reach for, as a move of `color`: the biggest static win, cheapest piece. '' when there is none. */
    function grabMove(board, color) {
        const g = bestGrab(board, color);
        if (g.sq < 0) return '';
        const from = attackersOf(board, g.sq, color).filter((i) => {
            const b = board.slice();
            b[g.sq] = b[i];
            b[i] = '.';
            return !kingAttacked(b, color);
        }).sort((a, b) => VALUE[board[a].toLowerCase()] - VALUE[board[b].toLowerCase()])[0];
        if (from === undefined) return '';
        const promo = board[from].toLowerCase() === 'p' && (rankOf(g.sq) === 0 || rankOf(g.sq) === 7) ? 'q' : '';
        return sqName(from) + sqName(g.sq) + promo;
    }

    /** The FEN after `uci`: the other side to move, castling rights and the en-passant square brought up to date. */
    function childFen(fen, board, uci) {
        const part = fen.split(' '), turn = part[1], mv = parseUci(uci);
        const after = applyUci(board, uci);
        const need = {K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r']};
        const rights = ['K', 'Q', 'k', 'q'].filter((c) => (part[2] || '').indexOf(c) >= 0 && after[need[c][0]] === need[c][1] && after[need[c][2]] === need[c][3]).join('');
        let ep = '-';
        const pc = after[mv.to];
        if ((pc === 'P' || pc === 'p') && Math.abs(rankOf(mv.from) - rankOf(mv.to)) === 2) ep = sqName(idx(fileOf(mv.from), (rankOf(mv.from) + rankOf(mv.to)) / 2));
        return {fen: boardToFen(after, other(turn), rights, ep), board: after};
    }

    /** What the opponent did against earlier tricks: how often he took the bait, per kind of bait. */
    function trickOdds(stats, kind) {
        const prior = kind === 'grab' ? [2, 5] : [1, 3];                                      // before anything is seen: 40 % grabs, 33 % first-glance move
        const s = (stats && stats[kind]) || [0, 0];
        return (s[0] + prior[0]) / (s[1] + prior[1]);
    }

    /** Records the opponent's reply to a trick. Returns the new statistics; positions where the bait was refused are remembered. */
    function learnTrick(stats, trick, reply) {
        const out = {grab: [0, 0], glance: [0, 0], refused: []};
        Object.assign(out, stats || {});
        let took = false;
        for (const b of trick.baits) {
            const s = out[b.kind] || [0, 0];
            out[b.kind] = [s[0] + (b.move === reply ? 1 : 0), s[1] + 1];
            if (b.move === reply) took = true;
        }
        if (!took) out.refused = out.refused.filter((k) => k !== trick.key).concat(trick.key).slice(-200);
        return out;
    }

    // ====================================================================== 2.7 features: pure helpers (also tested with Node)
    // 1) 7-piece Lichess tablebase: exact result as "TB win in N / TB draw / TB loss in N"
    const TB_URL = 'https://tablebase.lichess.ovh/standard';
    const TB_MAX_PIECES = 7;
    function pieceCount(board) {
        let n = 0;
        for (const ch of board || []) if (ch !== '.' && ch !== ' ') n++;
        return n;
    }
    /** Lichess tablebase JSON -> "TB win in N" / "TB loss in N" / "TB draw" (category is for the side to move). */
    function tablebaseText(json) {
        if (!json || !json.category) return '';
        const cat = String(json.category).toLowerCase();
        if (cat === 'draw' || cat === 'cursed-win' || cat === 'blessed-loss' || cat === 'unknown') return 'TB draw';
        const win = cat === 'win';
        if (!win && cat !== 'loss') return 'TB draw';
        const plies = Number.isFinite(Number(json.dtz)) ? Math.abs(Number(json.dtz)) : (Number.isFinite(Number(json.dtm)) ? Math.abs(Number(json.dtm)) : 0);
        const n = Math.max(1, Math.ceil(plies / 2));
        return win ? 'TB win in ' + n : 'TB loss in ' + n;
    }
    /** Asks the Lichess tablebase for a FEN (only 7 pieces or fewer). getText is injectable for tests. */
    async function tablebaseLookup(fen, getText) {
        if (pieceCount(boardFromFen(fen)) > TB_MAX_PIECES) return {text: '', json: null};
        const get = getText || ((url) => gmGet(url, 'text'));
        const raw = await get(TB_URL + '?fen=' + encodeURIComponent(fen));
        const json = typeof raw === 'string' ? JSON.parse(raw) : raw;
        return {text: tablebaseText(json), json};
    }
    /** A FEN's first field as a 64-square board (for the piece count and tests). */
    function boardFromFen(fen) {
        const b = [];
        for (const ch of String(fen || '').split(' ')[0]) {
            if (ch === '/') continue;
            if (/\d/.test(ch)) { for (let i = 0; i < +ch; i++) b.push('.'); }
            else b.push(ch);
        }
        return b;
    }

    // 2) Danger check: hanging piece, fork, pin or mate in 2 (red "Danger" tag)
    const PIECE_VALUE = {p: 1, n: 3, b: 3, r: 5, q: 9, k: 100};
    /** Does the piece on square `from` attack square `to` (ignoring legality/own king)? */
    function attacksSquare(board, from, to) {
        if (from === to || from < 0 || from > 63 || to < 0 || to > 63) return false;
        const pc = board[from];
        if (!pc || pc === '.') return false;
        const kind = pc.toLowerCase(), color = colorOf(pc);
        const ff = fileOf(from), fr = rankOf(from), tf = fileOf(to), tr = rankOf(to);
        const df = tf - ff, dr = tr - fr;
        if (kind === 'p') return tr === fr + (color === 'w' ? 1 : -1) && Math.abs(df) === 1;
        if (kind === 'n') return (Math.abs(df) === 1 && Math.abs(dr) === 2) || (Math.abs(df) === 2 && Math.abs(dr) === 1);
        if (kind === 'k') return Math.max(Math.abs(df), Math.abs(dr)) === 1;
        const slide = (sf, sr) => {
            let f = ff + sf, r = fr + sr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                if (f === tf && r === tr) return true;
                if (board[idx(f, r)] !== '.') return false;
                f += sf;
                r += sr;
            }
            return false;
        };
        if ((kind === 'b' || kind === 'q') && Math.abs(df) === Math.abs(dr) && df !== 0) return slide(Math.sign(df), Math.sign(dr));
        if ((kind === 'r' || kind === 'q') && ((df === 0) !== (dr === 0))) return slide(Math.sign(df), Math.sign(dr));
        return false;
    }
    function attackersOf(board, sq, color) {
        const out = [];
        for (let i = 0; i < 64; i++) {
            const ch = board[i];
            if (ch !== '.' && colorOf(ch) === color && attacksSquare(board, i, sq)) out.push(i);
        }
        return out;
    }
    /** Is this piece pinned to its own king (taking it away would expose the king to check)? */
    function pinnedToKing(board, sq, color) {
        const pc = board[sq];
        if (!pc || pc === '.' || pc.toLowerCase() === 'k') return false;
        const b = board.slice();
        b[sq] = '.';
        return kingAttacked(b, color);
    }
    /**
     * Flags dangers for the side to move: a hanging piece, a fork, a pin, or mate in 2 (from the engine lines/mate when given).
     * @returns {danger, tags, text}
     */
    function dangerTags(board, turn, opts) {
        const o = opts || {};
        const opp = other(turn), tags = [];
        let worstHang = null;
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            const att = attackersOf(board, i, opp);
            if (!att.length) continue;
            const def = attackersOf(board, i, turn);
            const val = PIECE_VALUE[pc.toLowerCase()] || 0;
            const lowestAtt = Math.min(...att.map((a) => PIECE_VALUE[board[a].toLowerCase()] || 0));
            if ((!def.length || lowestAtt < val) && (!worstHang || val > worstHang.val)) worstHang = {sq: i, pc, val};
        }
        if (worstHang) tags.push('hanging ' + (PIECE_NAMES[worstHang.pc.toLowerCase()] || 'piece') + ' on ' + sqName(worstHang.sq));
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== opp || pc.toLowerCase() === 'k') continue;
            const hits = [];
            for (let j = 0; j < 64; j++) {
                const q = board[j];
                if (!q || q === '.' || colorOf(q) !== turn || q.toLowerCase() === 'k') continue;
                if (attacksSquare(board, i, j)) hits.push({j, v: PIECE_VALUE[q.toLowerCase()] || 0});
            }
            if (hits.length >= 2 && hits.filter((h) => h.v >= 3).length >= 2) tags.push('fork: ' + sqName(i) + ' attacks ' + hits.map((h) => sqName(h.j)).join(', '));
        }
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            if (pinnedToKing(board, i, turn)) tags.push('pinned ' + (PIECE_NAMES[pc.toLowerCase()] || 'piece') + ' on ' + sqName(i));
        }
        let mateThreat = o.mate !== undefined && o.mate !== null ? o.mate : null;
        const lines = o.lines || [];
        if (mateThreat === null && lines.length) {
            const mates = lines.map((l) => l && l.mate).filter((m) => m !== null && m !== undefined);
            if (mates.length && mates.every((m) => m < 0 && Math.abs(m) <= 2)) mateThreat = -Math.max(...mates.map((m) => Math.abs(m)));
        }
        if (mateThreat !== null && mateThreat < 0 && Math.abs(mateThreat) <= 2) tags.push('mate in ' + Math.abs(mateThreat));
        return {danger: tags.length > 0, tags, text: tags.length ? 'Danger: ' + tags.slice(0, 3).join('; ') : ''};
    }

    // 3) Safe-Move mode: when ahead pick the lowest-risk move, never a trick/gambit
    function safePick(lines, bookCands, opts) {
        const o = opts || {};
        if (!lines || !lines.length) return null;
        const top = lineScore(lines[0]);
        const ahead = (lines[0].mate !== null && lines[0].mate !== undefined && lines[0].mate > 0) || top >= (o.minCp === undefined ? 150 : o.minCp);
        if (!ahead) return null;
        const book = new Set((bookCands || []).map((c) => c && c.move));
        const ok = lines.filter((l) => l && l.move && !book.has(l.move) && lineScore(l) >= top - 30);
        const pick = ok[0] || lines.find((l) => l && l.move && !book.has(l.move) && lineScore(l) > -MATE_SCORE + 200) || null;
        if (!pick) return null;
        return {move: pick.move, line: pick, cp: pick.cp, mate: pick.mate,
            note: 'Safe-Move: the lowest-risk move (you are ahead' + (pick.move === lines[0].move ? '' : ', not a trick') + ')'};
    }

    // 4) Opening name plus the top opponent replies
    /** Short notation of a move ("Nf3", "exd5", "O-O"): an approximation for display and tests. */
    function shortMove(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return '';
        const pc = board[mv.from];
        if (!pc || pc === '.') return '';
        const kind = pc.toLowerCase();
        const cap = board[mv.to] !== '.' || (kind === 'p' && fileOf(mv.from) !== fileOf(mv.to));
        let t;
        if (kind === 'k' && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) t = fileOf(mv.to) > fileOf(mv.from) ? 'O-O' : 'O-O-O';
        else t = (kind === 'p' ? (cap ? FILES[fileOf(mv.from)] : '') : kind.toUpperCase()) + (cap ? 'x' : '') + sqName(mv.to) + (mv.promo ? '=' + mv.promo.toUpperCase() : '');
        if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) t += '+';
        return t;
    }
    function topReplies(board, lines, n) {
        const out = [];
        for (const l of (lines || [])) {
            if (out.length >= (n || 3)) break;
            if (!l || !l.move) continue;
            out.push(shortMove(board, l.move) || l.move);
        }
        return out;
    }
    function openingLineText(board, turn, lines, name) {
        const nm = name !== undefined ? name : (typeof gambits !== 'undefined' && gambits.openingName ? gambits.openingName(board, turn) : '');
        const reps = topReplies(board, lines, 2);
        const parts = [];
        if (nm) { const eco = openingEco(nm); parts.push('Opening: ' + nm + (eco ? ' (ECO ' + eco + ')' : '')); }
        if (reps.length) parts.push('Opponent top replies: ' + reps.join(', '));
        return parts.join(' · ');
    }

    // 5) Opponent profile: move speed and blunder rate this game -> traps or solid moves
    function opponentProfile(plies, times) {
        const list = (plies || []).filter((p) => p);
        const n = list.length;
        const bad = list.filter((p) => p.cls === 'blunder' || p.cls === 'mistake' || p.cls === 'miss' || (p.loss !== undefined && p.loss >= 10)).length;
        const rate = n ? Math.round(100 * bad / n) : 0;
        const ts = (times || []).filter((t) => Number.isFinite(t) && t >= 0);
        const avg = ts.length ? Math.round((ts.reduce((a, b) => a + b, 0) / ts.length) * 10) / 10 : null;
        const fast = avg !== null && avg <= 5;
        const style = (rate >= 20 || fast) ? 'traps' : 'solid';
        return {moves: n, blunders: bad, blunderRate: rate, avgMoveSec: avg, style,
            text: 'Opponent profile: ' + (avg === null ? 'speed not seen yet' : avg.toFixed(1) + ' s/move') + ' · blunder rate ' + rate + '% (' + bad + '/' + n + ') → ' + (style === 'traps' ? 'traps' : 'solid moves')};
    }

    // 6) Smart clock: more time on critical moves, instant under 10 s, anti-flag in bullet
    function smartClockMs(baseMs, timeLeft, opts) {
        const o = opts || {};
        const b = Math.max(40, Math.round(Number(baseMs) || 200));
        const tl = timeLeft === null || timeLeft === undefined ? null : Number(timeLeft);
        if (tl === null || !Number.isFinite(tl) || tl < 0) return b;
        if (tl < 10) return Math.max(30, Math.min(80, Math.floor(tl * 1000 / 6)));          // under 10 s: instant
        if (tl <= 60 || o.bullet) return Math.max(40, Math.min(b, Math.floor(tl * 1000 / 45) - 60));   // bullet: anti-flag
        if (o.critical) return Math.min(30000, Math.round(b * 1.8));                       // critical: more time
        if (o.easy) return Math.max(60, Math.round(b * 0.5));
        return b;
    }

    /**
     * Smart Clock for the Auto move delay: the less time is left on YOUR clock, the shorter the wait, like a premove.
     * 15 s or more: the delay you typed. Under 15 s: 40 % (0.5 s -> 0.2 s). Under 10 s: 20 % (0.1 s). 5 s or less: 4 % (0.02 s).
     * Unknown clock: the delay you typed. Never longer than the typed delay, never below 10 ms.
     */
    function smartDelayMs(baseMs, secLeft) {
        const b = Math.max(0, Number(baseMs) || 0);
        if (!b || secLeft === null || secLeft === undefined || !Number.isFinite(Number(secLeft)) || secLeft < 0) return b;
        const f = secLeft <= 5 ? 0.04 : secLeft < 10 ? 0.2 : secLeft < 15 ? 0.4 : 1;
        return f === 1 ? b : Math.max(10, Math.round(b * f));
    }

    // 6b) Auto move delay: a free text box ("1s", "0.5s", "0.05s")
    /**
     * Parses the Auto move delay text: "1s" / "0.5s" / "0.05s" / "300ms" is an exact time in seconds (or milliseconds; a bare number
     * is seconds), "0"/blank/"off" is no delay. Returns {ms}, or null for text that is not a delay (the box then keeps the old value).
     */
    function parseAutoDelay(text) {
        const raw = String(text === null || text === undefined ? '' : text).trim().toLowerCase().replace(/,/g, '.');
        if (!raw || raw === '0' || raw === '0s' || raw === 'none' || raw === 'off' || raw === 'no') return {ms: 0};
        const m = /^(\d+(?:\.\d+)?)\s*(ms|msec|s|sec|secs|second|seconds)?$/.exec(raw);
        if (!m) return null;
        const v = parseFloat(m[1]);
        if (!Number.isFinite(v)) return null;
        const ms = (m[2] === 'ms' || m[2] === 'msec') ? v : v * 1000;
        return {ms: Math.max(0, Math.min(60000, Math.round(ms)))};
    }
    /** The text the Auto move delay box shows for a saved setting: "0.5s", "1s", "0.01s", "0s". */
    function autoDelayText(ms) {
        const sec = Math.max(0, Number(ms) || 0) / 1000;
        if (!sec) return '0s';
        return (Math.round(sec * 1000) / 1000) + 's';
    }
    /** The saved Auto move delay as {ms}. An old version stored only the milliseconds (a number). */
    function autoDelayModel() {
        const n = Number(settings.autoDelay);
        return {ms: Number.isFinite(n) && n > 0 ? Math.min(60000, Math.round(n)) : 0};
    }
    // 7) Live eval bar with a mate counter (always White's perspective; non-linear win% scaling; 100% only for forced mate)
    function evalBarModel(cp, mate, turn) {
        let whitePct = 50, label = '0.0';
        if (mate !== null && mate !== undefined) {
            const whiteMate = turn === 'w' ? mate : -mate;
            whitePct = whiteMate > 0 ? 100 : 0;
            label = (whiteMate > 0 ? 'M' : '-M') + Math.abs(whiteMate);
        } else if (cp !== null && cp !== undefined) {
            const whiteCp = turn === 'w' ? cp : -cp;
            whitePct = Math.max(2, Math.min(98, Math.round(winPct(whiteCp))));                 // non-linear; +10 pawns saturates below 100%, only mate reaches 100
            const pawns = whiteCp / 100;
            label = Math.abs(pawns) < 0.05 ? '0.0' : ((pawns > 0 ? '+' : '') + pawns.toFixed(1));
        }
        return {whitePct, blackPct: 100 - whitePct, label, mate: mate === null || mate === undefined ? null : mate};
    }

    // 8) Premove hint: same best reply for the opponent's top 2 moves
    // Analysis game extras: plain-words coach notes and engine-line text (our own wording, no copied chess.com text)
    function coachNote(ply) {
        if (!ply) return '';
        const mv = ply.board && ply.move ? describeMove(ply.board, parseUci(ply.move)) : 'This move';
        const best = ply.best && ply.best !== ply.move && ply.board ? describeMove(ply.board, parseUci(ply.best)) : '';
        const hadMate = ply.hadMate !== null && ply.hadMate !== undefined && ply.hadMate > 0 ? ply.hadMate : null;
        const oppMate = ply.oppMate !== null && ply.oppMate !== undefined && ply.oppMate > 0 ? ply.oppMate : null;
        switch (ply.cls) {
            case 'brilliant': return 'A standout move. Replay the best reply to see why it works.' + (ply.sacrifice ? ' It gives up material, but the sacrifice works.' : '');
            case 'great': return 'You found a key move in a tricky position.';
            case 'tricky': return 'A tricky move: it leaves the opponent only one good reply.';
            case 'best': return 'You found the best move. ' + mv + ' was Stockfish\'s top choice.';
            case 'excellent': return 'Almost as strong as the engine\'s top choice.' + (best ? ' ' + best + ' does a little more.' : '');
            case 'good': return 'A solid move, though the engine found a stronger option.' + (best ? ' Instead of this move, ' + best + ' would have been stronger.' : '');
            case 'book': return mv + ' follows a known opening line.';
            case 'inaccuracy': return 'A small slip.' + (best ? ' ' + best + ' would have kept a better position.' : '');
            case 'mistake': return 'This makes your position noticeably worse.' + (best ? ' Compare it with ' + best + '.' : '');
            case 'miss': {
                if (hadMate) return 'You had a forced mate in ' + hadMate + (best ? ', starting with ' + best : '') + '.';
                return 'A missed chance: this move fails to punish the opponent\'s mistake.' + (best ? ' ' + best + ' kept the advantage.' : '');
            }
            case 'blunder': {
                if (oppMate) return 'This allows your opponent to force mate in ' + oppMate + '.';
                if (hadMate) return 'You had a forced mate in ' + hadMate + (best ? ', starting with ' + best : '') + '.';
                return 'This sharply worsens your position.' + (best ? ' Try ' + best + ' and compare what happens next.' : '');
            }
            default: return ((typeof REVIEW_LABELS !== 'undefined' && REVIEW_LABELS[ply.cls]) || 'Move rated') + '.';
        }
    }
    /** The first moves of an engine line in short notation: "Nf3 Nc6 Bb5". */
    function pvLineText(board, pv, n) {
        let b = board.slice(), out = [];
        for (const u of (pv || []).slice(0, n || 6)) {
            const s = shortMove(b, u);
            if (!s) break;
            out.push(s);
            b = applyUci(b, u);
        }
        return out.join(' ');
    }

    // Opening ECO codes (approximate public ECO assignments for the book's openings; used only for display)
    const OPENING_ECO = [
        [/albin/i, 'D08'], [/benko/i, 'A57'], [/blackburne/i, 'C41'], [/blackmar/i, 'D00'], [/budapest/i, 'A52'],
        [/center game/i, 'C21'], [/danish/i, 'C21'], [/staunton/i, 'A82'], [/elephant/i, 'C40'], [/englund/i, 'A40'],
        [/evans/i, 'C51'], [/falkbeer/i, 'C31'], [/fishing pole/i, 'C41'], [/fried liver/i, 'C57'], [/goring/i, 'C44'],
        [/icelandic/i, 'B01'], [/italian/i, 'C50'], [/kieseritzky/i, 'C39'], [/muzio/i, 'C37'], [/lasker/i, 'D08'],
        [/latvian/i, 'C40'], [/legal/i, 'C41'], [/marshall/i, 'C89'], [/max lange/i, 'C56'], [/siberian/i, 'B21'],
        [/smith-morra/i, 'B21'], [/morra/i, 'B21'], [/poisoned pawn/i, 'B97'], [/ponziani/i, 'C44'], [/queen\'s gambit/i, 'D20'],
        [/scandinavian/i, 'B01'], [/schliemann/i, 'C63'], [/scotch/i, 'C45'], [/stafford/i, 'C40'], [/traxler/i, 'C57'],
        [/frankenstein/i, 'C27'], [/vienna/i, 'C27'], [/wing gambit/i, 'B20']
    ];
    function openingEco(name) {
        const s = String(name || '');
        if (!s) return '';
        for (const [re, eco] of OPENING_ECO) if (re.test(s)) return eco;
        return '';
    }
    // ====================================================================== per-site adapter: chess.com
    function visible(rect) {
        return rect.width >= 120 && rect.height >= 120 && rect.bottom > 0 && rect.right > 0;
    }

    function readChessCom() {
        const el = document.querySelector('wc-chess-board, chess-board');
        if (!el) return null;
        const rect = el.getBoundingClientRect();
        if (!visible(rect)) return null;
        const flipped = el.classList.contains('flipped');
        const board = new Array(64).fill('.');
        const cw = rect.width / 8, chh = rect.height / 8;
        let count = 0;
        for (const p of el.querySelectorAll('.piece')) {
            let code = null, sq = null;
            for (const c of p.classList) {
                if (/^[wb][pnbrqk]$/.test(c)) code = c;
                else {
                    const m = /^square-([1-8])([1-8])$/.exec(c);
                    if (m) sq = [Number(m[1]) - 1, Number(m[2]) - 1];
                }
            }
            const ds = p.getAttribute('data-square') || p.getAttribute('data-sq');
            if (!sq && ds && /^[a-h][1-8]$/.test(ds)) sq = [FILES.indexOf(ds[0]), Number(ds[1]) - 1];
            if (!code) {
                const dp = p.getAttribute('data-piece');
                if (dp && /^[wb][pnbrqk]$/i.test(dp)) code = dp.toLowerCase();
            }
            if (!sq && cw > 0 && chh > 0) {                                  // no square class (newer board layout): read it from the piece position
                const r = p.getBoundingClientRect();
                const col = Math.floor((r.left + r.width / 2 - rect.left) / cw), row = Math.floor((r.top + r.height / 2 - rect.top) / chh);
                if (col >= 0 && col < 8 && row >= 0 && row < 8) sq = [flipped ? 7 - col : col, flipped ? 7 - row : row];
            }
            if (!code || !sq) continue;
            board[idx(sq[0], sq[1])] = code[0] === 'w' ? code[1].toUpperCase() : code[1];
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const h of el.querySelectorAll('.highlight')) {
            for (const c of h.classList) {
                const m = /^square-([1-8])([1-8])$/.exec(c);
                if (m) last.push(idx(Number(m[1]) - 1, Number(m[2]) - 1));
            }
        }
        return {board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el, rect, kind: 'chess.com'};
    }

    const chessComAdapter = {
        id: 'chess.com',
        match(host) { return /(^|\.)chess\.com$/.test(String(host || '').toLowerCase()); },
        read: readChessCom
    };
    // ====================================================================== per-site adapter: lichess.org
    function readLichess() {
        let cb = document.querySelector('.main-board cg-board');
        if (!cb) {
            let best = null, bw = 0;
            for (const c of document.querySelectorAll('cg-board')) {
                const w = c.getBoundingClientRect().width;
                if (w > bw) {
                    bw = w;
                    best = c;
                }
            }
            cb = best;
        }
        if (!cb) return null;
        const rect = cb.getBoundingClientRect();
        if (!visible(rect)) return null;
        const wrap = cb.closest('.cg-wrap');
        const flipped = !!(wrap && wrap.classList.contains('orientation-black'));
        const cw = rect.width / 8, chh = rect.height / 8;
        const toIdx = (el) => {
            const r = el.getBoundingClientRect();
            const c = Math.floor((r.left + r.width / 2 - rect.left) / cw);
            const rw = Math.floor((r.top + r.height / 2 - rect.top) / chh);
            if (c < 0 || c > 7 || rw < 0 || rw > 7) return -1;
            return flipped ? (7 - rw) * 8 + (7 - c) : rw * 8 + c;
        };
        const board = new Array(64).fill('.');
        const roles = {pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k'};
        let count = 0;
        for (const p of cb.querySelectorAll('piece')) {
            const cl = p.classList;
            if (cl.contains('ghost') || cl.contains('dragging')) return null;           // a piece is being carried: wait
            if (cl.contains('fading')) continue;                                         // a captured piece fading out is already gone from the position
            let sliding = -1;
            if (cl.contains('anim')) {                                                   // Lichess slides the piece for about 0.25 s: its own element already knows the square it is going to
                const k = p.cgKey;                                                       // (Chessground's key; not visible from an isolated script sandbox, then the old wait applies)
                if (typeof k !== 'string' || !/^[a-h][1-8]$/.test(k)) return null;
                sliding = sqFromName(k);
            }
            const white = cl.contains('white'), black = cl.contains('black');
            let role = null;
            for (const c of cl) if (roles[c]) role = roles[c];
            if (!role || white === black) continue;
            const i = sliding >= 0 ? sliding : toIdx(p);
            if (i < 0) continue;
            board[i] = white ? role.toUpperCase() : role;
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const s of cb.querySelectorAll('square.last-move')) {
            const i = toIdx(s);
            if (i >= 0) last.push(i);
        }
        return {board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el: cb, rect, kind: 'lichess'};
    }

    const lichessAdapter = {
        id: 'lichess.org',
        match(host) { return /(^|\.)lichess\.org$/.test(String(host || '').toLowerCase()); },
        read: readLichess
    };
    // ====================================================================== per-site adapter: generic (any other chess website)
    // Find the pieces by what the page says about them, then lay them on an 8 x 8 grid
    const PIECE_SELECTOR = [
        '[data-piece]', '[data-pc]', '[data-figure]', '[data-chess-piece]', '[data-role]', 'piece', 'chess-piece', 'img[alt]', 'img[src]',
        '[class*="piece" i]', '[class*="figure" i]', '[class*="chessman" i]', '[class*="pawn" i]', '[class*="knight" i]',
        '[class*="bishop" i]', '[class*="rook" i]', '[class*="queen" i]', '[class*="king" i]',
        '.wp,.wn,.wb,.wr,.wq,.wk,.bp,.bn,.bb,.br,.bq,.bk', 'svg[aria-label]', '[aria-label*="pawn" i],[aria-label*="knight" i],[aria-label*="bishop" i],[aria-label*="rook" i],[aria-label*="queen" i],[aria-label*="king" i]'
    ].join(',');
    const GLYPHS = {'♔': 'K', '♕': 'Q', '♖': 'R', '♗': 'B', '♘': 'N', '♙': 'P', '♚': 'k', '♛': 'q', '♜': 'r', '♝': 'b', '♞': 'n', '♟': 'p'};
    const WORD_TYPE = {pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k', horse: 'n'};

    /** "wP", "white-knight", "Chess_qdt45.svg", "bk", "P" ... -> 'P' (White pawn) / 'n' (Black knight), or null */
    function pieceFromText(str) {
        if (!str) return null;
        const s = String(str);
        if (s.length > 160) return null;
        let m = /(^|[\s\/_.\-:])(white|black|light|dark)[\s_\-]?(pawn|knight|bishop|rook|queen|king)(?![a-z])/i.exec(s)
            || /(^|[\s\/_.\-:])(pawn|knight|bishop|rook|queen|king)[\s_\-]?(white|black)(?![a-z])/i.exec(s);
        if (m) {
            const a = m[2].toLowerCase(), b = m[3].toLowerCase();
            const colorWord = WORD_TYPE[a] ? b : a, typeWord = WORD_TYPE[a] ? a : b;
            const white = colorWord === 'white' || colorWord === 'light';
            const t = WORD_TYPE[typeWord];
            return white ? t.toUpperCase() : t;
        }
        m = /Chess_([kqrbnp])([ld])t\d*/i.exec(s);                                                  // the Wikipedia piece set
        if (m) return m[2].toLowerCase() === 'l' ? m[1].toUpperCase() : m[1].toLowerCase();
        m = /(^|[\s\/_.\-:])([wb])[\s_\-]?([pnbrqk])(?![a-z])/i.exec(s);                          // wP, w-p, bK, piece-wn
        if (m && (m[2] === m[2].toLowerCase() || m[3] === m[3].toUpperCase() || /^[WB][PNBRQK]$/.test(m[2] + m[3]))) {
            return m[2].toLowerCase() === 'w' ? m[3].toUpperCase() : m[3].toLowerCase();
        }
        m = /^[\s]*([pnbrqkPNBRQK])[\s]*$/.exec(s);                                                  // a FEN letter on its own
        if (m) return m[1];
        return null;
    }

    function pieceOfElement(el) {
        const attrs = ['data-piece', 'data-pc', 'data-figure', 'data-chess-piece', 'data-role', 'aria-label', 'alt', 'title'];
        const role = el.getAttribute && el.getAttribute('data-role');
        const colorAttr = el.getAttribute && (el.getAttribute('data-color') || el.getAttribute('data-side') || el.getAttribute('data-player'));
        if (role && colorAttr) {
            const t = WORD_TYPE[String(role).toLowerCase()] || (/^[pnbrqk]$/i.test(role) ? role.toLowerCase() : null);
            const c = String(colorAttr).toLowerCase();
            if (t && (c === 'white' || c === 'w' || c === 'black' || c === 'b')) return c[0] === 'w' ? t.toUpperCase() : t;
        }
        for (const a of attrs) {
            const v = el.getAttribute && el.getAttribute(a);
            const p = v ? pieceFromText(v) : null;
            if (p) return p;
        }
        let cls = '';
        if (typeof el.className === 'string') cls = el.className;
        else if (el.className && typeof el.className.baseVal === 'string') cls = el.className.baseVal;
        if (cls) {
            for (const tok of cls.split(/\s+/)) {
                const p = pieceFromText(tok);
                if (p && tok.length > 1) return p;
            }
            const p2 = pieceFromText(cls.replace(/\s+/g, ' '));
            if (p2 && /piece|figure|chessman/i.test(cls)) return p2;
        }
        const src = el.currentSrc || (el.getAttribute && (el.getAttribute('src') || el.getAttribute('href') || el.getAttribute('xlink:href')));
        if (src) {
            const file = String(src).split('?')[0].split('#')[0].split('/').slice(-2).join('/');
            const p = pieceFromText(file);
            if (p) return p;
        }
        try {
            const bg = getComputedStyle(el).backgroundImage;
            if (bg && bg !== 'none') {
                const mm = /url\(["']?([^"')]+)/.exec(bg);
                if (mm) {
                    const p = pieceFromText(mm[1].split('?')[0].split('/').slice(-2).join('/'));
                    if (p) return p;
                }
            }
        } catch (e) { /* ignore */ }
        const txt = el.children && el.children.length === 0 ? (el.textContent || '').trim() : '';
        if (txt.length === 1 && GLYPHS[txt]) return GLYPHS[txt];
        return null;
    }

    const genericState = {container: null, flipMemory: null};

    function squareish(r) {
        return r.width >= 120 && Math.abs(r.width - r.height) <= Math.max(6, r.width * 0.04);
    }

    function genericCandidates(root) {
        const out = [];
        let list;
        try {
            list = root.querySelectorAll(PIECE_SELECTOR);
        } catch (e) {
            return out;
        }
        let looked = 0;
        for (const el of list) {
            if (++looked > 700) break;                                              // a huge page: look at the first few hundred matches only
            const r = el.getBoundingClientRect();
            if (r.width < 12 || r.height < 12 || r.width > 260 || r.height > 260) continue;
            const ratio = r.width / r.height;
            if (ratio < 0.6 || ratio > 1.6) continue;
            if (r.bottom <= 0 || r.right <= 0) continue;
            const pc = pieceOfElement(el);
            if (!pc) continue;
            out.push({el, rect: r, pc});
        }
        // text glyph boards (a table of unicode pieces) when nothing else was found
        if (out.length < 4) {
            try {
                const walker = document.createTreeWalker(root === document ? document.body : root, NodeFilter.SHOW_TEXT);
                let n, seen = 0;
                while ((n = walker.nextNode()) && seen < 400) {
                    const t = n.nodeValue && n.nodeValue.trim();
                    if (t && t.length === 1 && GLYPHS[t] && n.parentElement) {
                        const el = n.parentElement, r = el.getBoundingClientRect();
                        if (r.width >= 12 && r.height >= 12) out.push({el, rect: r, pc: GLYPHS[t]});
                        seen++;
                    }
                }
            } catch (e) { /* ignore */ }
        }
        return out;
    }

    /** The smallest near-square element that holds most of the pieces = the board. */
    function findBoardContainer(cands) {
        const score = new Map();
        for (const c of cands) {
            let a = c.el.parentElement, depth = 0;
            while (a && depth < 8) {
                const r = a.getBoundingClientRect();
                if (squareish(r) && r.width <= 1400) score.set(a, (score.get(a) || 0) + 1);
                a = a.parentElement;
                depth++;
            }
        }
        let best = null, bestCount = 0;
        for (const [el, n] of score) {
            if (n > bestCount || (n === bestCount && best && el.getBoundingClientRect().width < best.getBoundingClientRect().width)) {
                best = el;
                bestCount = n;
            }
        }
        return bestCount >= 2 ? best : null;
    }

    const FLIP_RE = /(^|[\s_\-])(flipped|is-flipped|flip|reversed|rotated|orientation[\s_\-]?black|black[\s_\-]?(bottom|side|orientation|perspective)|bottom[\s_\-]?black|player[\s_\-]?black|view[\s_\-]?black)($|[\s_\-])/i;

    function orientationHints(container) {
        let a = container, d = 0;
        while (a && d < 5) {
            const cls = typeof a.className === 'string' ? a.className : '';
            if (FLIP_RE.test(cls)) return true;
            for (const name of ['data-orientation', 'orientation', 'data-flipped', 'data-flip', 'data-side', 'data-perspective', 'data-color']) {
                const v = a.getAttribute && a.getAttribute(name);
                if (v !== null && v !== undefined && /^(black|b|true|1|flipped|reversed)$/i.test(String(v))) return true;
            }
            a = a.parentElement;
            d++;
        }
        return false;
    }

    /** true when the files run h..a / ranks 1..8 downwards (from the coordinate labels), false for the normal view, null when there are none */
    function orientationFromLabels(container, rect) {
        const found = {};
        const pad = rect.width * 0.12;
        const area = container.parentElement || container;
        let list;
        try {
            list = area.querySelectorAll('*');
        } catch (e) {
            return null;
        }
        let n = 0;
        for (const el of list) {
            if (++n > 700) break;
            if (el.children.length > 0) continue;
            const t = (el.textContent || '').trim();
            if (!/^([1-8]|[a-h])$/.test(t)) continue;
            const r = el.getBoundingClientRect();
            if (r.left < rect.left - pad || r.right > rect.right + pad || r.top < rect.top - pad || r.bottom > rect.bottom + pad) continue;
            if (!(t in found)) found[t] = {x: r.left + r.width / 2, y: r.top + r.height / 2};
        }
        if (found['1'] && found['8'] && Math.abs(found['1'].y - found['8'].y) > rect.height * 0.4) return found['1'].y < found['8'].y;
        if (found['a'] && found['h'] && Math.abs(found['a'].x - found['h'].x) > rect.width * 0.4) return found['a'].x > found['h'].x;
        return null;
    }

    function lastMoveCells(container, rect, cell, toIdx, exclude) {
        const cells = new Set();
        let list;
        try {
            list = container.querySelectorAll('[class*="last" i],[class*="highlight" i],[class*="hl" i],[class*="from" i],[class*="move" i],[class*="mark" i]');
        } catch (e) {
            return [];
        }
        let n = 0;
        for (const el of list) {
            if (++n > 300) break;
            if (exclude.has(el)) continue;
            const r = el.getBoundingClientRect();
            if (r.width < cell * 0.8 || r.width > cell * 1.25 || r.height < cell * 0.8 || r.height > cell * 1.25) continue;
            const cls = typeof el.className === 'string' ? el.className : '';
            if (!/(last|high|hl|from|to\b|move|mark)/i.test(cls)) continue;
            const i = toIdx(r);
            if (i >= 0) cells.add(i);
        }
        return cells.size === 2 ? Array.from(cells) : [];
    }

    function readGeneric() {
        let cands;
        const cached = genericState.container;
        if (cached && cached.isConnected) {
            cands = genericCandidates(cached);
            if (cands.length < 2) {
                genericState.container = null;
                return null;
            }
        } else {
            genericState.container = null;
            cands = genericCandidates(document);
            if (cands.length < 4) return null;
        }
        const container = cached && cached.isConnected ? cached : findBoardContainer(cands);
        if (!container) return null;
        const rect = container.getBoundingClientRect();
        if (!squareish(rect)) {
            genericState.container = null;
            return null;
        }
        genericState.container = container;
        const cell = rect.width / 8;
        // 1) place every piece on a cell; refuse while one is between two cells (a move animation) or two pieces share a cell
        const grid = new Array(64).fill(null);
        let count = 0, wSum = 0, wN = 0, bSum = 0, bN = 0;
        const pieceEls = new Set();
        for (const c of cands) {
            if (!container.contains(c.el)) continue;
            const cx = c.rect.left + c.rect.width / 2, cy = c.rect.top + c.rect.height / 2;
            const col = Math.floor((cx - rect.left) / cell), row = Math.floor((cy - rect.top) / cell);
            if (col < 0 || col > 7 || row < 0 || row > 7) continue;
            const dx = (cx - rect.left) / cell - col - 0.5, dy = (cy - rect.top) / cell - row - 0.5;
            if (Math.abs(dx) > 0.3 || Math.abs(dy) > 0.3) return null;               // still moving
            const at = row * 8 + col;
            if (grid[at] && grid[at] !== c.pc) return null;                           // two different pieces on one square: a ghost or an animation
            if (!grid[at]) {
                grid[at] = c.pc;
                count++;
                if (c.pc === c.pc.toUpperCase()) { wSum += row; wN++; } else { bSum += row; bN++; }
            }
            pieceEls.add(c.el);
        }
        if (count < 2) return null;
        // 2) which colour is at the bottom?
        let flipped = orientationFromLabels(container, rect);
        if (flipped === null) {
            if (orientationHints(container)) flipped = true;
            else if (wN && bN) {
                const diff = wSum / wN - bSum / bN;                                       // White pieces sit lower on the screen (bigger row number) in the normal view
                if (Math.abs(diff) >= 1.0 || genericState.flipMemory === null) {
                    genericState.flipMemory = diff < 0;
                }
                flipped = genericState.flipMemory;
            } else {
                flipped = genericState.flipMemory === null ? false : genericState.flipMemory;
            }
        } else {
            genericState.flipMemory = flipped;
        }
        const board = new Array(64).fill('.');
        for (let at = 0; at < 64; at++) {
            if (!grid[at]) continue;
            board[flipped ? 63 - at : at] = grid[at];
        }
        const toIdx = (r) => {
            const col = Math.floor((r.left + r.width / 2 - rect.left) / cell), row = Math.floor((r.top + r.height / 2 - rect.top) / cell);
            if (col < 0 || col > 7 || row < 0 || row > 7) return -1;
            return flipped ? 63 - (row * 8 + col) : row * 8 + col;
        };
        const last = lastMoveCells(container, rect, cell, toIdx, pieceEls);
        return {board, last, bottom: flipped ? 'b' : 'w', flipped, el: container, rect, kind: 'generic'};
    }

    const genericAdapter = {
        id: 'generic',
        match() { return true; },
        read: readGeneric
    };
    // ====================================================================== board reader registry (isolated per-site adapters)
    // Each site lives in its own adapter module (30a chess.com, 30b lichess.org, 30c generic). A change or an error in one
    // adapter cannot break another: every adapter call is wrapped, and the next matching adapter answers instead.
    const SITE_ADAPTERS = [chessComAdapter, lichessAdapter, genericAdapter];
    let SITE_ADAPTER_ERRORS = [];
    function runAdapters(adapters, host, opts) {
        const o = opts || {};
        const errors = [];
        const list = o.siteAdapters === false ? adapters.filter((a) => a.id === 'generic') : adapters;
        for (const a of list) {
            let matched = false;
            try { matched = a.match ? !!(a.match(host)) : true; } catch (e) { errors.push(a.id + ' match: ' + errText(e)); continue; }
            if (!matched) continue;
            try {
                const rd = a.read();
                if (rd) { rd.adapter = a.id; return {rd, adapter: a.id, errors}; }
            } catch (e) { errors.push(a.id + ': ' + errText(e)); }
        }
        return {rd: null, adapter: null, errors};
    }
    function readBoard() {
        if (window.__chApp) return window.__chApp.read();
        let host = '';
        try { host = location.hostname; } catch (e) { /* no location */ }
        const r = runAdapters(SITE_ADAPTERS, host, {siteAdapters: settings.siteAdapters !== false});
        SITE_ADAPTER_ERRORS = r.errors;
        return r.rd;
    }
    // ====================================================================== what the page shows besides the board: ratings, clocks, the result of the game
    /** "8:02" / "0:09.4" / "1:02:03" / "09.4" -> seconds, or null. */
    function parseClockText(text) {
        const t = String(text || '').trim();
        let m = /^(\d{1,2}):(\d{2}):(\d{2})(?:[.,](\d))?$/.exec(t);
        if (m) return +m[1] * 3600 + +m[2] * 60 + +m[3] + (m[4] ? +m[4] / 10 : 0);
        m = /^(\d{1,3}):(\d{2})(?:[.,](\d{1,2}))?$/.exec(t);
        if (m) return +m[1] * 60 + +m[2] + (m[3] ? +('0.' + m[3]) : 0);
        m = /^(\d{1,2})[.,](\d)$/.exec(t);
        if (m) return +m[1] + +m[2] / 10;
        return null;
    }

    /** "(1319)" / "1319" / "1319?" / "1319 ▲" -> 1319, or null (only 100..3500 counts as a rating). */
    function parseRatingText(text) {
        const t = String(text || '').trim();
        if (t.length > 14) return null;
        const m = /^\(?\s*(\d{3,4})\s*\)?[?+*\s▲▼↑↓+-]*\d{0,3}$/.exec(t);
        if (!m) return null;
        const n = +m[1];
        return n >= 100 && n <= 3500 ? n : null;
    }

    /**
     * The result of the game from the text of a "game over" box (English and Indonesian words).
     * @returns {how, winner} or null. winner: 'me' | 'opp' | 'w' | 'b' | 'draw' | null (unknown); how: checkmate | resign | timeout | draw | abandon | over
     */
    function classifyResultText(text) {
        const t = String(text || '').replace(/\s+/g, ' ').trim().toLowerCase();
        if (!t || t.length > 600) return null;
        if (/(offer|offered|tawar|tawaran)/.test(t) && !/(drawn|game (is )?a draw|agreed|disepakati|berakhir seri)/.test(t)) return null;
        let how = null, winner = null;
        const has = (re) => re.test(t);
        if (has(/checkmate|skakmat|skak mat|mated/)) how = 'checkmate';
        if (has(/ran out of time|on time|time ?out|out of time|waktu habis|kehabisan waktu|habis waktu/)) how = how || 'timeout';
        if (has(/resign|menyerah|gave up/)) how = 'resign';
        if (has(/abandon|aborted|ditinggalkan|dibatalkan/)) how = how || 'abandon';
        if (has(/\bdraw(n)?\b|stalemate|repetition|insufficient|\bseri\b|remis|kebuntuan|fifty|50[- ]move/)) {
            how = how && how !== 'abandon' ? how : 'draw';
            if (how === 'draw') winner = 'draw';
        }
        if (winner !== 'draw') {
            if (has(/opponent (has )?resigned|lawan (telah )?menyerah|your opponent (has )?(left|abandon)/)) winner = 'me';
            else if (has(/you (have )?resigned|anda (telah )?menyerah|kamu (telah )?menyerah/)) winner = 'opp';
            else if (has(/you (won|win)\b|you are victorious|you have won|anda menang|kamu menang|anda memenangkan/)) winner = 'me';
            else if (has(/you (lost|lose)\b|you were checkmated|anda kalah|kamu kalah|you ran out of time|you have lost/)) winner = 'opp';
            else if (has(/white (is )?victorious|white (won|wins)|putih menang|1-0/)) winner = 'w';
            else if (has(/black (is )?victorious|black (won|wins)|hitam menang|0-1/)) winner = 'b';
            else if (has(/white resigned|putih menyerah|white ran out|white left/)) winner = 'b';
            else if (has(/black resigned|hitam menyerah|black ran out|black left/)) winner = 'w';
            else if (has(/\bwon\b|\bwins\b|victor|menang/)) winner = null;
        }
        if (!how && !winner) return null;
        return {how: how || 'over', winner};
    }

    const _visible = (e) => {
        const r = e.getBoundingClientRect();
        if (r.width <= 0 || r.height <= 0) return null;
        try {
            const cs = getComputedStyle(e);
            if (cs.display === 'none' || cs.visibility === 'hidden') return null;
        } catch (err) { /* keep it */ }
        return r;
    };

    /**
     * Numbers next to the board. `rd.el` is the board element. Returns the value of the player at the bottom and the one at the top
     * (null when not found). `pick` turns an element's text into a number or null.
     */
    function _pagePair(rd, selector, pick) {
        if (rd.kind === 'app') return window.__chApp.pair(pick);
        const b = rd.el.getBoundingClientRect();
        const cy = (b.top + b.bottom) / 2;
        let bottom = null, top = null, bd = 1e9, td = 1e9;
        let nodes;
        try { nodes = document.querySelectorAll(selector); } catch (e) { return {bottom: null, top: null}; }
        for (const e of nodes) {
            if (e.children.length > 4) continue;
            const text = e.textContent;
            if (!text || text.length > 16) continue;
            const v = pick(text);
            if (v === null) continue;
            const r = _visible(e);
            if (!r) continue;
            const x = (r.left + r.right) / 2, y = (r.top + r.bottom) / 2;
            if (x < b.left - 120 || x > b.right + 520) continue;
            if (y >= cy) {
                const d = Math.abs(y - b.bottom);
                if (y <= b.bottom + 200 && d < bd) { bd = d; bottom = v; }
            } else {
                const d = Math.abs(y - b.top);
                if (y >= b.top - 200 && d < td) { td = d; top = v; }
            }
        }
        return {bottom, top};
    }

    /** {me, opp}: the ratings of the two players; "me" is the side the helper plays. */
    function readRatings(rd, meAtBottom) {
        const p = _pagePair(rd, '[class*="rating" i], [data-cy*="rating" i], rating, [class*="tagline" i] span, [class*="user-link" i] + *', parseRatingText);
        return meAtBottom ? {me: p.bottom, opp: p.top} : {me: p.top, opp: p.bottom};
    }

    /** {me, opp}: the seconds left on the two clocks (null when the page shows no clock). */
    function readClocks(rd, meAtBottom) {
        const p = _pagePair(rd, '[class*="clock" i], [data-cy*="clock" i], [class*="timer" i], time, [class*="time" i]', parseClockText);
        return meAtBottom ? {me: p.bottom, opp: p.top} : {me: p.top, opp: p.bottom};
    }

    /** The result box of the page, when the game is over: {how, winner, text} or null. */
    function readResult() {
        let nodes;
        try {
            nodes = document.querySelectorAll('[class*="game-over" i], [class*="gameover" i], [class*="game-result" i], [data-cy*="game-over" i], [class*="board-modal" i], [class*="result" i], .status, [role="dialog"], [class*="modal" i]');
        } catch (e) { return null; }
        let n = 0;
        for (const e of nodes) {
            if (++n > 80) break;
            const text = e.innerText;
            if (!text || text.length > 500) continue;
            if (!_visible(e)) continue;
            const c = classifyResultText(text);
            if (c) return Object.assign({text: text.replace(/\s+/g, ' ').trim().slice(0, 120)}, c);
        }
        return null;
    }

    // ====================================================================== chess variants (the engine only knows normal chess)
    const VARIANT_WORDS = [[/crazyhouse|bughouse|chess ?house/i, 'Crazyhouse'], [/chess ?960|fischer ?random|freestyle chess/i, 'Chess960'], [/king of the hill/i, 'King of the Hill'],
        [/three[- ]check|3[- ]check/i, 'Three-check'], [/anti-?chess|losing chess|suicide chess/i, 'Antichess'], [/\batomic\b/i, 'Atomic'], [/\bhorde\b/i, 'Horde'], [/racing kings/i, 'Racing Kings']];
    /** The variant named in a page title, an address or a game headline, or null. */
    function variantFromText(text) {
        const t = String(text || '');
        for (const [re, name] of VARIANT_WORDS) if (re.test(t)) return name;
        return null;
    }
    /** The variant a board position gives away, or null: a Horde board (more than 8 white pawns) or a Chess960 start (the usual pieces on the first rows, but not in the usual order). */
    function variantFromBoard(board) {
        let wp = 0;
        for (const c of board) if (c === 'P') wp++;
        if (wp > 8) return 'Horde';
        const row = (r) => board.slice(r * 8, r * 8 + 8).join('');
        if (row(1) === 'pppppppp' && row(6) === 'PPPPPPPP' && board.slice(16, 48).every((c) => c === '.')) {
            const black = row(0), white = row(7);
            const sorted = (x) => x.split('').sort().join('');
            if (white === black.toUpperCase() && sorted(white) === sorted('RNBQKBNR') && white !== 'RNBQKBNR' && white.indexOf('R') < white.indexOf('K') && white.lastIndexOf('R') > white.indexOf('K')) return 'Chess960';
        }
        return null;
    }
    // ====================================================================== traps and gambits (the trap book)
    /**
     * Every line: [side that plays the gambit, name, moves]. Our moves carry a letter: t = at most 0.30 pawns worse than the engine's best
     * move when the book was made, g = at most 0.70, x = at most 1.10. The opponent's moves are plain. Made with the real Stockfish 19 by
     * engines/build-gambit-book.js; every move is checked again with the live engine before it is played.
     */
    // <book>
    const GAMBIT_DATA = [
        ["w","Albin Counter trap","d2d4:t c7c6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t d5c4"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t b8c6 c1f4:t c6b4 b1a3:t a7a6 e1c1:t"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t b8c6 c1f4:t c8e6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5c4 d1d8:t e8d8 g1f3:t c8e6"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g b8c6 e3d4:g d8d4 d1d4:t c6d4 f1d3:t d4c6 c1f4:t c6b4 d3e4:t f7f5"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g b8c6 e3d4:g f8b4 b1c3:t d8d4 d1d4:t c6d4 f1d3:t c8e6 c1e3:t e8c8"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t b4c5 g1f3:t b8c6 e3d4:t c5d4 f3d4:g d8d4 d2c3:t d4d1"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t b4c5 g1f3:t d4e3 f2e3:t g8h6 b2b4:t c5e7 f1e2:t b8d7"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t d5d4 e2e3:g f8b4 c1d2:t d4e3"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t f8b4"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e5 d4e5:t g8e7"],
        ["w","Albin Counter trap","d2d4:t d7d5 c2c4:t e7e6"],
        ["w","Albin Counter trap","d2d4:t e7e6"],
        ["w","Albin Counter trap","d2d4:t g8f6"],
        ["b","Albin Countergambit","d2d4 d7d5:t c1f4"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g b1c3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g c4d5"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t a2a3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t b1d2"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t b1d2 g8e7:t a2a3 e7g6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t b1d2 g8e7:t d2b3 e7f5:t e2e4 d4e3:t d1d8 c6d8:t f2e3 d8c6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b1d2 d8d7:t a2a3 g8e7:t b2b4 e7g6:t c1b2 f8e7:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b1d2 d8d7:t f1g2 e8c8:t e1g1 e6h3:t g2h3 d7h3:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x b2b3 f7f6:t e5f6 f8b4:g c1d2 d8f6:t a2a3 b4d6:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g1f3 b8c6:t g2g3 c8e6:x f1g2 f7f6:t e1g1 f6e5:t d1b3 e6c8:t e2e3 f8e7:t"],
        ["b","Albin Countergambit","d2d4 d7d5:t c2c4 e7e5:g e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t e2e3"],
        ["b","Albin Countergambit","d2d4 d7d5:t g1f3"],
        ["b","Albin Countergambit","e2e3"],
        ["b","Albin Countergambit","e2e4"],
        ["b","Albin Countergambit","g1f3"],
        ["b","Benko Gambit","c2c4"],
        ["b","Benko Gambit","d2d4 g8f6:t c1f4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4c5"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c1g5"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t a2a4 d8a5:t c1d2 f8g7:t e2e4 a6f1:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t e2e4 a6f1:t e1f1 d7d6:t g2g3 f8g7:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t b1c3 g7g6:t e2e4 a6f1:t e1f1 d7d6:t h2h3 b8d7:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t e2e3 a6f1:t e1f1 e7e6:t b1c3 f6d5:t c3d5 e6d5:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5a6 c8a6:t g2g3 g7g6:t b1c3 f8g7:t g1h3 d8b6:t f1g2 e8g8:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5b6 c8b7:t a2a4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t b5b6 c8b7:t b1c3 e7e6:t e2e4 e6d5:t e4d5 d7d6:t g2g4 h7h6:t"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t c4b5 a7a6:t e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g d4d5 b7b5:t g2g4"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t c2c4 c7c5:g g1f3"],
        ["b","Benko Gambit","d2d4 g8f6:t e2e3"],
        ["b","Benko Gambit","d2d4 g8f6:t g1f3"],
        ["b","Benko Gambit","e2e4"],
        ["b","Benko Gambit","g1f3"],
        ["b","Blackburne Shilling Gambit","d2d4"],
        ["b","Blackburne Shilling Gambit","e2e3"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t b1c3"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t d1h5"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t d2d4"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x e1g1"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t d1e2 g7g6:t d2d3 f8g7:t e1g1 g8e7:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t d1e2 g7g6:t e1g1 f8g7:t f2f4 g8e7:t f4f5 d7d5:t c4b3 g6f5:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t e1g1 g8f6:t d2d3 d7d5:t e4d5 c8g4:t f2f3 g4d7:t f1e1 f8e7:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3d4 e5d4:t e1g1 g8f6:t f1e1 d7d6:t c2c3 f8e7:t c3d4 d6d5:t e4d5 f6d5:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3e5 d8g5:t c4f7 e8d8:t e1g1 g5e5:t d2d3 g8h6:t f7d5 c7c6:t c2c3 d4f3:t"],
        ["b","Blackburne Shilling Gambit","e2e4 e7e5:t g1f3 b8c6:t f1c4 c6d4:x f3e5 d8g5:t e5f7"],
        ["b","Blackburne Shilling Gambit","g1f3"],
        ["w","Blackmar-Diemer Gambit","d2d4:t c7c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t c8f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t e7e5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t f7f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t c7c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t c8f5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t c7c6 f1d3:t c8g4 h2h3:t g4f3 d1f3:t d8d4 c1e3:t"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t c7c6 f1d3:t g7g6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t b8c6 a2a3:t a7a6 c1e3:t f8e7 h2h3:t e8g8"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t c7c5 c1g5:t c5d4 g5f6:x d8f6 c3e4:t f6e7"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t e7e6 f1d3:t f8e7 a2a3:t e8g8 d1e2:t b8c6 c1e3:t f6d5"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t g7g6 f1c4:t b8c6 d4d5:t c6a5 c4e2:t b7b6 c1f4:t f8g7"],
        ["w","Blackmar-Diemer Gambit","d2d4:t d7d5 e2e4:x d5e4 b1c3:t g8f6 f2f3:t e4f3 g1f3:t g7g6 f1c4:t f8g7 c1g5:t e8g8 e1g1:t c8g4 d1d3:t b8c6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t e7e6"],
        ["w","Blackmar-Diemer Gambit","d2d4:t g8f6"],
        ["b","Budapest Gambit","c2c4"],
        ["b","Budapest Gambit","d2d4 g8f6:t c1f4"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t b1c3 g7g5:t f4c1"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t b1c3 g7g5:t f4g3 g4e5:t e2e3 d7d6:t h2h4 g5g4:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1c3 b4c3:t b2c3 d8e7:t d1d5 f7f6:t e5f6 g4f6:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t a2a3 b4d2:g d1d2 e8g8:t d2d5 f8e8:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t e2e3 g4e5:t f1e2 e5f3:t e2f3 c6e5:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t b1d2 d8e7:t e2e3 g4e5:t f3e5 c6e5:t f1e2 d7d6:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t c1f4 b8c6:t g1f3 f8b4:t f4d2 b4c5:t e2e3 e8g8:t b1c3 f8e8:t c3d5 c6e5:t"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t c2c4 e7e5:g d4e5 f6g4:t g1f3"],
        ["b","Budapest Gambit","d2d4 g8f6:t e2e3"],
        ["b","Budapest Gambit","d2d4 g8f6:t g1f3"],
        ["b","Budapest Gambit","e2e4"],
        ["b","Budapest Gambit","g1f3"],
        ["w","Center Game Gambit","e2e4:t c7c5"],
        ["w","Center Game Gambit","e2e4:t c7c6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t b8c6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t d7d6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t d8h4"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t d7d5 d1d5:g d8d5 e4d5:t b8d7 g1f3:t d7b6 c4b5:t c8d7"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t d7d5 d1d5:g f8b4 b1d2:t d8d5 e4d5:t g8f6 b2f6:t g7f6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t b8c6 d1b3:t d8e7 e1c1:t c6a5 c4f7:t e8f8"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t d8e7 g1e2:t g8f6 e4e5:t e7e5 e1g1:t e8g8"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t g8f6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t d7d5 e5f6:t f8b4 b2c3:t b4c3 b1c3:t"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f8b4 e1f1:x d7d5 e5f6:t d5c4 d1e2:g c8e6"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g f8b4"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d7d5"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d8e7"],
        ["w","Center Game Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t g8f6"],
        ["w","Center Game Gambit","e2e4:t e7e6"],
        ["w","Danish Gambit","e2e4:t c7c5"],
        ["w","Danish Gambit","e2e4:t c7c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t d7d6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t d8e7"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t b8c6 d1b3:t d8e7 e1c1:t g8f6 c3d5:t f6d5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t f8b4 b1c3:t g8f6 e4e5:t d7d5 e5f6:t d8f6 c4b5:t c7c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f6e4 b1c3:t e4c3 d1f3:g d8e7 b2c3:t b8c6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g c3b2 c1b2:t g8f6 e4e5:t f8b4 b2c3:t b4c3 b1c3:t d7d5 e5f6:t d5c4"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g c8e6"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g d8d5 e4d5:t c3b2 c1b2:t g8f6 b2f6:t g7f6 g1f3:t c8g4"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g d7d5 d1d5:g d8d5 e4d5:t c3c2 b1c3:t c8f5 g1f3:t"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d4c3 f1c4:g f8c5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d7d5"],
        ["w","Danish Gambit","e2e4:t e7e5 d2d4:t e5d4 c2c3:t d8e7"],
        ["w","Danish Gambit","e2e4:t e7e6"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g c2c4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1f4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t e4f6 e7f6:t g5e3 b8c6:t c2c3 e6e5:t d4e5 c6e5:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t e4g3 e8g8:t g1f3 c7c5:t d4c5 h7h6:t g5f6 e7f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t g5f6 e7f6:t d1h5 g7g6:t h5h6 b7b6:t g1f3 c8b7:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g c3e4 f8e7:t g5f6 e7f6:t g1f3 e8g8:t d1d2 d7d5:t e4f6 d8f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g f2f3 h7h6:t g5f6 d8f6:t f3e4 f8b4:t g1f3 c7c5:t a2a3 b4c3:g"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t c1g5 e7e6:g g5f6 d8f6:t"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t b1c3 g8f6:t f2f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t c1f4"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t c1g5"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g e2e4 f5e4:t f2f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g g1f3"],
        ["b","Dutch Staunton trap","d2d4 f7f5:g g2g3"],
        ["b","Dutch Staunton trap","e2e3"],
        ["b","Dutch Staunton trap","e2e4"],
        ["b","Dutch Staunton trap","g1f3"],
        ["b","Elephant Gambit","c2c4"],
        ["b","Elephant Gambit","d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t b1c3"],
        ["b","Elephant Gambit","e2e4 e7e5:t d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t f1e2"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g d2d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t b1c3 f8e7:t c3e4 f6d5:t c2c4 d5f4:t e2e3 f4e6:t d2d4 f7f5:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t b1c3 f8e7:t d5d6 e4f3:x d6e7 d8e7:t e2e7 e8e7:t d2d3 b8c6:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t d2d3 f8b4:x c2c3 e8g8:t d3e4 b4c5:t c1g5 c7c6:t d5c6 b8c6:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t f3g5 d8d5:g d2d3 f8b4:t c2c3 e8g8:t c3b4 e4d3:t e2d3 f8e8:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t d1e2 g8f6:t f3g5 d8d5:g h2h4 b8c6:t b1c3 d5e5:t g5e4 c6d4:t"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t f3d4"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g e4d5 e5e4:t f3e5"],
        ["b","Elephant Gambit","e2e4 e7e5:t g1f3 d7d5:g f3e5"],
        ["b","Elephant Gambit","g1f3"],
        ["w","Elephant Trap watcher","d2d4:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t d5c4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t a7a6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t f8b4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t d7b6 g5f6:x d8f6 d5e6:t"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t c7c6 f1d3:t f8d6 d1c2:t h7h6 g5f6:x d7f6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t c7c6 f1d3:t f8e7 h2h3:t f6e4 g5e7:t d8e7"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t f8e7 g5f4:t a7a6 g1f3:t b7b5 a2a3:t e8g8"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t e6d5 e2e3:t h7h6 g5f6:g d7f6 g1f3:t f8d6 f1d3:t c7c6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t h7h6 g5f6:t d7f6 d5e6:t c8e6 g1f3:t c7c6 d1c2:t f8d6"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t b8d7 c4d5:t h7h6 g5f6:t d8f6 d5e6:t f6e6 g1f3:t f8b4 e2e3:t e8g8"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t d5c4"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t e7e6 b1c3:t g8f6 c1g5:t f8e7"],
        ["w","Elephant Trap watcher","d2d4:t d7d5 c2c4:t g8f6"],
        ["w","Elephant Trap watcher","d2d4:t e7e6"],
        ["w","Elephant Trap watcher","d2d4:t g8f6"],
        ["b","Elephant Trap","c2c4"],
        ["b","Elephant Trap","d2d4 d7d5:t c1f4"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t c3d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t d1c2 h7h6:t c3d5 c7c6:t g5f6 d7f6:t d5f6 d8f6:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t c4d5 e6d5:t e2e3 h7h6:t g5f4 c7c6:t f1d3 f8b4:t h2h3 e8g8:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t e2e3 c7c6:t a2a3 h7h6:t g5h4 f8e7:t d1c2 b7b6:t c4d5 f6d5:g"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t e2e3 c7c6:t c4d5 e6d5:t f1d3 h7h6:t g5f4 f8b4:t h2h3 e8g8:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t g1f3 h7h6:t g5f6"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c1g5 b8d7:t g1f3 h7h6:t g5h4 d5c4:t e2e3 a7a6:t a2a4 f8e7:t"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t c4d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t b1c3 g8f6:t g1f3"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t c4d5"],
        ["b","Elephant Trap","d2d4 d7d5:t c2c4 e7e6:t g1f3"],
        ["b","Elephant Trap","d2d4 d7d5:t e2e3"],
        ["b","Elephant Trap","d2d4 d7d5:t g1f3"],
        ["b","Elephant Trap","e2e4"],
        ["b","Elephant Trap","g1f3"],
        ["b","Englund Gambit","c2c4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t b1c3"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t c1f4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t e2e4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t c1f4"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t e2e4 c7c6:t c1e3 e5g4:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g b1c3 c6e5:t e2e4 c7c6:t f3e5 e7e5:t f2f4 e5e7:t f1e2 f7f5:t e4e5 d7d6:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1f4 e7b4:t f4d2 b4b2:t b1c3 f8b4:t a1b1 b2c3:x d2c3 b4c3:t f3d2 d7d6:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1f4 e7b4:t f4d2 b4b2:t d2c3"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1g5 f7f6:t e5f6 g7f6:x g5e3 b7b6:t b1c3 c8b7:t c3d5 e7d6:t e3f4 c6e5:t"],
        ["b","Englund Gambit","d2d4 e7e5:x d4e5 b8c6:t g1f3 d8e7:g c1g5 f7f6:t e5f6 g7f6:x g5f4 e7b4:t f4d2 b4b2:t b1c3 f8b4:t a1b1 b2a3:t"],
        ["b","Englund Gambit","e2e4"],
        ["b","Englund Gambit","g1f3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t c1f4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t c3d5 e7d8:t g1f3 c7c6:t d5e3 g8f6:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t c3d5 e7d8:t g2g3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t b1c3 d8e7:t g1f3"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t e2e4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t b1c3 b8c6:t c1g5 h7h6:t g5h4 c8e6:t e2e3 g7g5:t h4g3 d6g3:g"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t b1c3 b8c6:t c3b5 e8g8:t b5d6 c7d6:t e2e3 f8e8:t f1e2 d6d5:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t c1g5 h7h6:t g5f6 d8f6:t d1d4 f6d4:t f3d4 c7c5:t d4b3 c8f5:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t e5d6 f8d6:t g1f3 g8f6:t c1g5 h7h6:t g5h4 d8e7:t e2e3 b8c6:t f1b5 g7g5:t h4g3 d6g3:t"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t f2f4"],
        ["b","Englund, Hartlaub","d2d4 e7e5:x d4e5 d7d6:t g1f3"],
        ["b","Englund, Hartlaub","e2e3"],
        ["b","Englund, Hartlaub","e2e4"],
        ["b","Englund, Hartlaub","g1f3"],
        ["w","Evans Gambit","e2e4:t c7c5"],
        ["w","Evans Gambit","e2e4:t c7c6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t a5b6 f3e5:t c6e5 d4e5:t g8e7 d1h5:t d7d5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t b7b5 c4b5:t c6d4 f3d4:t e5d4 d1d4:t d8f6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t e5d4 e1g1:t d7d6 d1b3:t d8e7 e4e5:t d6e5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4a5 d2d4:t e5d4 e1g1:t g8f6 e4e5:t d7d5 e5f6:t d5c4"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4d6 d2d4:t g8f6 f3g5:t"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4d6 d2d4:t h7h6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4e7 d2d4:t c6a5 c4e2:t d7d6 d1a4:t c7c6 d4e5:t d6e5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5b4 c2c3:t b4e7 d2d4:t e5d4 d1b3:t c6a5 c4f7:t e8f8 b3a4:t f8f7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c5e7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5 b2b4:g c6b4"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Evans Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Evans Gambit","e2e4:t e7e6"],
        ["b","Falkbeer Countergambit","d2d4"],
        ["b","Falkbeer Countergambit","e2e3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t d2d4"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g d2d3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t b1c3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d1e2 c8g4:t e2e3 f6d5:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d1e2 c8g4:t g1f3 d8e7:g d3e4 f6e4:t b1d2 e4d2:t e2e7 f8e7:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t c1e3 d8h4:t g2g3 e4g3:t g1f3 h4h5:t h2g3 h5h1:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t d1e2 d8d5:t b1d2 f7f5:t d2e4 f5e4:t c1e3 c8e6:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t g1f3 f8c5:t d1e2 c8f5:t b1c3 d8e7:t c1e3 c5e3:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g d2d3 g8f6:t d3e4 f6e4:t g1f3 f8c5:t f1d3 e4f2:t d1e2 d8e7:t e2e7 e8e7:t"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g e4d5 e5e4:g f1c4"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t f2f4 d7d5:g g1f3"],
        ["b","Falkbeer Countergambit","e2e4 e7e5:t g1f3"],
        ["b","Falkbeer Countergambit","g1f3"],
        ["b","Fishing Pole Trap","d2d4"],
        ["b","Fishing Pole Trap","e2e3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t d1h5"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t d2d4"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t d2d3 f8b4:t b1c3"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t b5c6 d7c6:t d2d3 f8b4:t b1d2 f6d7:t a2a3 b4d6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t b5c6 d7c6:t a2a4 e8g8:t e1g1 f8e8:t b1a3 f6d7:t a3c4 b7b6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t b5c6 d7c6:t c1g5 d8d6:t g5d2 c8e6:t e1g1 e8c8:t d1e1 e6g4:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t c2c3 e8g8:t b1d2 f8e8:t a2a4 a7a6:t b5c4 d7d5:t e4d5 f6d5:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t d2d3 f8c5:t c2c3 e8g8:t e1g1 d7d5:t e4d5 d8d5:t b5c4 d5d6:t b2b4 c5b6:t"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1b5 g8f6:t e1g1"],
        ["b","Fishing Pole Trap","e2e4 e7e5:t g1f3 b8c6:t f1c4"],
        ["b","Fishing Pole Trap","g1f3"],
        ["w","Fried Liver Attack","e2e4:t c7c5"],
        ["w","Fried Liver Attack","e2e4:t c7c6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b8 c4d3:t a7a5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t d7d6 d4d5:t c6b8 c4d3:t b8d7 c2c4:t"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7 d2d4:t e5d4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t b7b5 c4b5:t d8d5 b5c6:t d5c6 d1f3:t c6c2 f3a8:t c2c1"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t c6d4 c2c3:t b7b5 c3d4:t b5c4 d4e5:t d8d5 e5f6:g d5g5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t c6d4 c2c3:t h7h6 g5f7:t e8f7 c3d4:t e5d4 d5d6:g f7g6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e6 b1c3:t c6b4"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e6 b1c3:t c6d4 c4d5:t e6d7"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 f3g5:t d7d5 e4d5:t f6d5 g5f7:t e8f7 d1f3:t f7e8 c4d5:t d8f6 d5c6:t f6c6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Fried Liver Attack","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Fried Liver Attack","e2e4:t e7e6"],
        ["w","Goring Gambit","e2e4:t c7c5"],
        ["w","Goring Gambit","e2e4:t c7c6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t c6d4"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3b2 c1b2:t f8b4 b1c3:t g8f6 e1g1:t b4c3 b2c3:t e8g8"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3b2 c1b2:t g8f6 e1g1:t f8e7 f3g5:g e8g8 e4e5:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3c2 d1c2:t d7d6 e1g1:t c8e6 c4e6:t f7e6 f3g5:t"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t c3c2 d1c2:t g8f6 e4e5:t d7d5 c4b5:t f6d7 b5c6:t b7c6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t f8b4 e1g1:t c3b2 c1b2:t g8f6 f3g5:t e8g8 e4e5:t c6e5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d4c3 f1c4:t f8b4 e1g1:t g8f6 e4e5:t c3b2 c1b2:t f6h5 d1d5:t e8g8"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 c2c3:g g8f6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Goring Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Goring Gambit","e2e4:t e7e6"],
        ["b","Icelandic Gambit","c2c4"],
        ["b","Icelandic Gambit","d2d4"],
        ["b","Icelandic Gambit","e2e4 d7d5:g d2d3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g b1c3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t d2d3 b8c6:t g1f3 b4c3:g b2c3 d8e7:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t f1e2 d8e7:t g1f3 b4c3:g b2c3 e6c4:t d2d3 c4a6:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t b1c3 f8b4:t g1f3 e8g8:g f1e2 c7c5:t e1g1 b8c6:t a2a3 b4c3:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t f1e2"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t g1f3 c7c5:t b1c3 b8c6:t f1e2 d8d7:t d2d3 h7h6:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g d5e6 c8e6:t g1f3 c7c5:t f1e2 b8c6:t b1c3 d8d7:t d2d3 h7h6:t c1e3 f6g4:t"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t c2c4 e7e6:g g1f3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t f1b5"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4d5 g8f6:t g1f3"],
        ["b","Icelandic Gambit","e2e4 d7d5:g e4e5"],
        ["b","Icelandic Gambit","g1f3"],
        ["w","Italian Rousseau","e2e4:t c7c5"],
        ["w","Italian Rousseau","e2e4:t c7c6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d7d6 f3g5:t d8e7"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d7d6 f3g5:t g8h6 e1g1:t c8g4 f2f3:t f8e7 f3g4:t e7g5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d8f6 e1g1:t f6d6 c1d2:t f8e7 b1c3:t d6g6 c3d5:t e7d8"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t d8f6 e1g1:t h7h6 b1c3:t g8e7 c3d5:t e7d5 e4d5:t c6e7"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t d7d5 e4d5:t c6a5 c4b5:g c7c6 d5c6:t d8d1"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t d7d5 e4d5:t f6d5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f5e4 d3e4:t g8f6 f3g5:t f8c5 g5f7:g c5f2 e1f2:t f6e4 f2e3:t d8h4"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t a7a6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t d7d6 a4a5:t a7a6 b1c3:t"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t f8e7 a2a4:t d7d6 a4a5:t f5f4"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f7f5 d2d3:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Italian Rousseau","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Italian Rousseau","e2e4:t e7e6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t c7c5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t c7c6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g b8c6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g d7d6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t f8e7"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g d7d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t d8e7 d2d4:t d7d6 e5g4:t e7e4 d1e2:t e4e2 f1e2:t h7h5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t d8e7 d2d4:t g8f6 f1c4:t d7d5 e4d5:t b8d7 c1f4:t d7e5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t f8g7 d2d4:t d7d6 e5f7:g e8f7 f1c4:g f7e8 b1c3:t"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t f8g7 d2d4:t g8f6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t b8c6 d2d4:t d7d5 e4d5:t c6e5 d4e5:t d8e7"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8d6 d2d4:t e8g8 c1f4:t f6h5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8d6 d2d4:t f6h5 e1g1:t e8g8"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g7g5 h2h4:g g5g4 f3e5:t g8f6 f1c4:t d7d5 e4d5:t f8g7 d2d4:t e8g8 c1f4:t f6d5"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e5 f2f4:g e5f4 g1f3:t g8f6"],
        ["w","King's Gambit, Kieseritzky","e2e4:t e7e6"],
        ["w","King's Gambit, Muzio","e2e4:t c7c5"],
        ["w","King's Gambit, Muzio","e2e4:t c7c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x b8c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x d7d6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t d7d6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t f8e7"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x b8c6 d2d4:t f8g7 h2h4:t h7h6 h4g5:g h6g5 h1h8:t g7h8 e4e5:t d7d5"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x b8c6 d2d4:t g5g4 c1f4:g g4f3 d1f3:t d8h4 f4g3:x h4f6 f3f6:t g8f6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x f8g7 b1c3:t"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t d7d5 e4d5:t f8g7 d1e2:t g8e7 f3e5:t e8g8 b1c3:t c7c6"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t d7d5 e4d5:t g4f3 d1f3:t f8d6 d2d4:t g8e7 c1f4:t d6f4"],
        ["w","King's Gambit, Muzio","e2e4:t e7e5 f2f4:x e5f4 g1f3:t g7g5 f1c4:x g5g4 e1g1:t g4f3 d1f3:t d8f6 d2d3:t b8c6 c1f4:t d7d6 b1c3:t f6g7"],
        ["w","King's Gambit, Muzio","e2e4:t e7e6"],
        ["b","Lasker Trap","c2c4"],
        ["b","Lasker Trap","d2d4 d7d5:t c1f4"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g b1c3"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g c4d5"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t b1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t b1d2 d4e3:t f2e3 d8h4:t g2g3 h4e4:t g1f3 b8c6:t a2a3 b4d2:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t c1d2 d4e3:t d2b4"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t c1d2 d4e3:t f2e3 b4d2:t d1d2 d8d2:t b1d2 b8c6:t g1f3 c8d7:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t e1e2 c8e6:t b2b3 c7c5:t a2a3 b4a5:t b3b4 e6c4:x e2e1 c4f1:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t e2e3 f8b4:t e1e2 c8e6:t d1d3 b8c6:t g1f3 d4e3:t c1e3 d8d3:t e2d3 e8c8:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t b1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t g1f3 f8b4:g b1d2 a7a5:t"],
        ["b","Lasker Trap","d2d4 d7d5:t c2c4 e7e5:g d4e5 d5d4:t g2g3 b8c6:t g1f3 f8b4:g c1d2"],
        ["b","Lasker Trap","d2d4 d7d5:t e2e3"],
        ["b","Lasker Trap","d2d4 d7d5:t g1f3"],
        ["b","Lasker Trap","e2e4"],
        ["b","Lasker Trap","g1f3"],
        ["b","Latvian Gambit","d2d4"],
        ["b","Latvian Gambit","e2e3"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t d2d4"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t f1c4"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t c3d5"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t f3d4 f8b4:t d4c6 b4c3:x b2c3 b7c6:t f1d3 e8g8:t e1g1 f8e8:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t d2d4 e5d4:t f3d4 f8b4:t f2f3 e8g8:t d4c6 b4c3:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3d4 e5d4:t c3d5 f6d5:t e4d5 d8e7:t d1e2 a7a6:t b5d3 e7e2:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3d4 e5d4:t e4e5 d4c3:t e5f6 c3d2:g c1d2 d8f6:t e1g1 f6d6:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t b1c3 g8f6:t g1f3 b8c6:t f1b5 c6d4:t f3e5 d8e7:t e5f3 d4b5:t c3b5 e7e4:t e1f1 e4c4:t d1e2 c4e2:t"],
        ["b","Latvian Gambit","e2e4 e7e5:t d1h5"],
        ["b","Latvian Gambit","e2e4 e7e5:t d2d4"],
        ["b","Latvian Gambit","e2e4 e7e5:t g1f3"],
        ["b","Latvian Gambit","g1f3"],
        ["w","Legal Trap","e2e4:t c7c5"],
        ["w","Legal Trap","e2e4:t c7c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t b8c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t b8c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4e6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4f3 d1f3:t d8d7 c3e2:t g8f6 e1g1:t"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t b8c6 h2h3:t g4f3 d1f3:t g8f6 c3d5:t c6d4 d5f6:t d8f6 f3f6:t g7f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t d6e5 d1g4:t b8c6 d2d3:t c6d4 g4g3:t f8d6 e1d1:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t d6e5 d1g4:t g8f6 g4f3:t d8e7 c3d5:t f6d5 c4d5:t c7c6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4d1"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4e6 c4e6:t d6e5 e6d5:t c7c6 d5b3:t g8f6 f2f4:t f6h5"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g7g6 f3e5:t g4e6 c4e6:t f7e6 e5f3:t g8f6 d2d4:t f8g7 f3g5:t d8e7"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t c8g4 b1c3:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t f8e7"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t d7d6 f1c4:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Legal Trap","e2e4:t e7e6"],
        ["b","Marshall Attack","d2d4"],
        ["b","Marshall Attack","e2e3"],
        ["b","Marshall Attack","e2e4 e7e5:t b1c3"],
        ["b","Marshall Attack","e2e4 e7e5:t d1h5"],
        ["b","Marshall Attack","e2e4 e7e5:t d2d4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t b1c3"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t d2d4 c6d4:t f3d4 e5d4:t e4e5 f6e4:t d1d4 e4c5:t b1c3 b7b5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t d2d4 c6d4:t f3e5 d8e7:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t b1c3 b7b5:t a4b3 d7d6:t c3d5 c6a5:t d5e7 d8e7:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t d2d4 c6d4:t f3d4 e5d4:t e4e5 f6e4:t d1g4 e4g5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t c2c3 d7d5:t d2d4 d5e4:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t c2c3 d7d5:t e4d5 f6d5:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5a4 g8f6:t e1g1 f8e7:t f1e1 b7b5:t a4b3 e8g8:t d2d4 c6d4:t f3d4 e5d4:t"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5c4"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1b5 a7a6:t b5c6"],
        ["b","Marshall Attack","e2e4 e7e5:t g1f3 b8c6:t f1c4"],
        ["b","Marshall Attack","g1f3"],
        ["w","Max Lange Attack","e2e4:t c7c5"],
        ["w","Max Lange Attack","e2e4:t c7c6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t d7d6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8c5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t f8e7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g d7d6 f3g5:t d6d5 e4d5:t"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f6e4 f1e1:t d7d5 c4d5:t d8d5 b1c3:t d5c4 f3d2:t c4a6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t c8e6 f3g5:t d8d5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t c8e6 f3g5:t g7g6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t d7d5 e5f6:t d5c4 f1e1:t e8f8 c1g5:t g7f6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8c5 e4e5:t f6g4 c2c3:t d4d3 c1f4:t d7d6 f4g5:g d8d7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8e7 f3d4:t c6d4 d1d4:t d7d6 c1f4:t e8g8 b1c3:t f6d7"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t b8c6 f1c4:t g8f6 d2d4:g e5d4 e1g1:t f8e7 f3d4:t d7d6 d4c6:t b7c6 b1c3:t a7a5 b2b3:t a5a4"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Max Lange Attack","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Max Lange Attack","e2e4:t e7e6"],
        ["b","Morra Siberian line","d2d4"],
        ["b","Morra Siberian line","e2e3"],
        ["b","Morra Siberian line","e2e4 c7c5:t b1c3"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t d1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t g1f3 d7d6:t d1e2 f8e7:t e1g1 g8f6:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t d1b3 e7e6:t c1f4 g8f6:t e1c1 f6h5:t f4e3 c8d7:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1b5 e7e5:t d1d5 g8f6:t b5c6 b7c6:t d5c6 c8d7:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t d1e2 f8e7:t e1g1 g8f6:t f1d1 e6e5:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t e1g1 g8f6:t d1e2 f8e7:t f1d1 e6e5:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 e7e6:t e1g1 g8f6:t h2h3 f8e7:t d1e2 e8g8:t"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t g1f3"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t d1d4"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t g1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t d2d4 c5d4:t g1f3"],
        ["b","Morra Siberian line","e2e4 c7c5:t f1e2"],
        ["b","Morra Siberian line","e2e4 c7c5:t g1f3"],
        ["b","Morra Siberian line","g1f3"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t a7a6 e1g1:t e7e6 d1e2:t f8e7 f1d1:t c8d7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 d1e2:t f8e7 e1g1:t g8f6 f1d1:t e6e5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e1g1:g c8g4 d1b3:t g4e6 c4e6:t f7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e1g1:g e7e6 d1e2:t f8e7 f1d1:t e6e5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t d7d6 e1g1:t f8e7 d1b3:t g8f6 f1d1:t d8c7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t f8e7 d1a4:t d7d6 e4e5:t d6e5 f3e5:t c8d7"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t b8c6 g1f3:t g8f6 e4e5:t f6g4 d1e2:t"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t d7d6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d4c3 b1c3:t e7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g d7d5"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t c5d4 c2c3:g g8f6"],
        ["w","Morra, Siberian trap","e2e4:t c7c5 d2d4:t e7e6"],
        ["w","Morra, Siberian trap","e2e4:t c7c6"],
        ["w","Morra, Siberian trap","e2e4:t e7e5"],
        ["w","Morra, Siberian trap","e2e4:t e7e6"],
        ["b","Poisoned Pawn Najdorf","c2c4"],
        ["b","Poisoned Pawn Najdorf","d2d4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t b1c3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t f1e2"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1e2"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t a2a4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t b1a3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t b1c3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t d1d4"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f1b5"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1e3 e7e5:t d4b3 f6g4:t f1c4 g4e3:t f2e3 f8e7:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t d1d2 b7b5:t f2f3 h7h6:t g5e3 c8b7:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t f2f4 d8b6:t d1d2 b6b2:t a1b1 b2a3:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t c1g5 e7e6:t f2f4 d8b6:t g5f6 g7f6:t d1d2 b6b2:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t b1c3 a7a6:t f1e2 e7e5:t d4b3 f8e7:t c1e3 c8e6:t c3d5 f6d5:t"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1b5"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1d3 b8c6:t c1e3"],
        ["b","Poisoned Pawn Najdorf","e2e4 c7c5:t g1f3 d7d6:t d2d4 c5d4:t f3d4 g8f6:t f1d3 b8c6:t d4c6 b7c6:t e1g1 g7g6:t b2b3 f8g7:t"],
        ["b","Poisoned Pawn Najdorf","g1f3"],
        ["w","Ponziani trap","e2e4:t c7c5"],
        ["w","Ponziani trap","e2e4:t c7c6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t c8d7 e4d5:t c6d4 a4d1:t d4f3 d1f3:t g8f6 f1c4:t e5e4 f3e2:t f8d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t f7f6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f6e4 e5c6:t b7c6 a4c6:t c8d7 c6d5:t e4f6 d5f3:t f8d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f6e4 e5c6:t d8d7 d2d3:t e4f6 g2g3:t f8d6 f1g2:t e8g8"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g d7d5 d1a4:t g8f6 f3e5:t f8d6 e5c6:t b7c6 d2d4:t f6e4 a4c6:t c8d7 c6d5:t e8g8"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g f7f5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8e7"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t e5d4"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t d7d5 f3e5:t c6e5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t d7d5 f3e5:t d8f6 d3e4:g d5e4 e5c6:t"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t b8c6 c2c3:g g8f6 d2d4:t f6e4 f1d3:t f7f5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Ponziani trap","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Ponziani trap","e2e4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t c7c6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t c7c5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t c7c6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t a7a6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t b5b4 d1f3:t c7c6 f1c4:t e7e6 g1e2:t g8f6 e1g1:t f8e7 e3e4:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t b5b4 d1f3:t c7c6 f1c4:t g8f6 g1e2:t e7e6 e3e4:t"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t c6b5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t e7e6 f1c4:t f8e7 g1f3:t g8f6 d1e2:t c8b7 c1d2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t e7e6 f1c4:t g8f6 g1f3:t f8e7 d1e2:t c8b7 c1d2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t g8f6 f1c4:t c8d7 b5c6:t d7c6 g1f3:t e7e6 e1g1:t b8d7"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t b7b5 a2a4:t c7c6 a4b5:t g8f6 f1c4:t e7e6 g1f3:t f8e7 e1g1:t c8b7 d1e2:t e8g8"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t c7c5"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t d5c4 e2e3:t g8f6"],
        ["w","Queen's Gambit trap","d2d4:t d7d5 c2c4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t e7e6"],
        ["w","Queen's Gambit trap","d2d4:t g8f6"],
        ["b","Scandinavian Gambit","c2c4"],
        ["b","Scandinavian Gambit","d2d4"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g d2d3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t c2c4"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t f1e2"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t c2c4 d5b6:t b1c3 f8g7:t h2h3 c7c5:t d4d5 e7e6:t c1e3 e8g8:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t c2c4 d5b6:t c4c5 b6d5:t f1c4 f8g7:t b1c3 c7c6:t e1g1 c8e6:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4b3 f8g7:t a2a4 a7a5:t e1g1 c7c5:t d4c5 d8d1:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4b5 c7c6:t b5e2 f8g7:t e1g1 e8g8:t a2a4 c8f5:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t f1c4 d5b6:t c4d3 f8g7:t e1g1 b8c6:t c2c3 e8g8:t a2a4 e7e5:t"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t d2d4 f6d5:t g1f3 g7g6:t h2h3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t f1b5"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t f1e2"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4d5 g8f6:t g1f3"],
        ["b","Scandinavian Gambit","e2e4 d7d5:g e4e5"],
        ["b","Scandinavian Gambit","g1f3"],
        ["b","Schliemann Gambit","c2c4"],
        ["b","Schliemann Gambit","d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t b1c3"],
        ["b","Schliemann Gambit","e2e4 e7e5:t d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t f1e2"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t b1c3"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t b5c6 d7c6:g c3e4 c8f5:t e4g3 f5g4:t d1e2 f8d6:t h2h3 g4f3:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t e4c3 c8g4:t h2h3 g4f3:t d1f3 g8f6:t e1g1 f8e7:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t e4g3 e5e4:t f3e5 d8d6:t b5c6 b7c6:t d2d4 g8f6:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t f3e5 d5e4:t e5c6 d8g5:t c6d4 c7c6:t b5f1 g5e5:t"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b1c3 f5e4:t c3e4 d7d5:t f3e5 d5e4:t e5c6 d8g5:t d1e2 g8f6:t f2f4 g5h4:g"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t b5c6"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t d2d4 f5e4:t b5c6"],
        ["b","Schliemann Gambit","e2e4 e7e5:t g1f3 b8c6:t f1b5 f7f5:t d2d4 f5e4:t f3e5 c6e5:t"],
        ["b","Schliemann Gambit","g1f3"],
        ["w","Scotch Gambit","e2e4:t c7c5"],
        ["w","Scotch Gambit","e2e4:t c7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t c6d4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t f8b4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6d7 e1g1:t f8e7 b5c6:t b7c6 f3d4:t d7e5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6e4 f3d4:t c8d7 b5c6:t b7c6 b1d2:g e4f2"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6e4 f3d4:t f8c5 d4c6:t c5f2 e1f1:t d8h4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t d7d5 c4b5:t f6g8 f3d4:t g8e7 c1g5:t c8d7 b5c6:t b7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6e4 c4d5:t e4c5 e1g1:t f8e7 f3d4:t e8g8 d5c6:g d7c6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6e4 c4d5:t f8b4 c2c3:t d4c3 e1g1:t c3b2 c1b2:t e4c5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6g4 e1g1:t d7d6 c1g5:t"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t b8c6 d2d4:t e5d4 f1c4:t g8f6 e4e5:t f6g4 e1g1:t f8b4"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t d7d5"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t d7d6"],
        ["w","Scotch Gambit","e2e4:t e7e5 g1f3:t g8f6"],
        ["w","Scotch Gambit","e2e4:t e7e6"],
        ["b","Siberian Trap","d2d4"],
        ["b","Siberian Trap","e2e3"],
        ["b","Siberian Trap","e2e4 c7c5:t b1c3"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t d1e2 g8e7:t c1e3 a7a6:t a2a4 e7g6:t f2f4 d8a5:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1c4 e7e6:t g1f3 d7d6:t d1e2 f8e7:t e1g1 g8f6:t f1d1 e6e5:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t f1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t d1b3 e7e6:t c1f4 g8f6:t e1c1 f6h5:t f4e3 c8d7:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1b5 e7e5:t d1d5 g8f6:t b5c6 b7c6:t d5c6 c8d7:t"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 g8f6:t e1g1"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t b1c3 b8c6:t g1f3 d7d6:t f1c4 g8f6:t e4e5 d6e5:g d1d8 e8d8:t f3g5 d8e8:x"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t c2c3 d4c3:t g1f3"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t d1d4"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t g1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t d2d4 c5d4:t g1f3"],
        ["b","Siberian Trap","e2e4 c7c5:t f1e2"],
        ["b","Siberian Trap","e2e4 c7c5:t g1f3"],
        ["b","Siberian Trap","g1f3"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t a7a6 e1g1:t g8f6 c4d5:t c8d7 c1f4:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t f8e7 d1e2:t g8f6 f1d1:t e6e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t f8e7 f1d1:t c8d7"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t f8e7 f1d1:t e6e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t e7e6 e1g1:t g8f6 d1e2:t h7h6 f1d1:t c8d7"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t d7d6 f1c4:t g8f6 e4e5:t f6g4 e5e6:t c8e6 c4e6:t f7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t d7d6 b2b4:t a7a6 a1b1:t f8e7 a2a4:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t e7e6 f1e2:t f8e7 c1f4:t d7d6 e4e5:t d6e5 f3e5:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t b8c6 g1f3:t g8f6 e4e5:t"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t d7d6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d4c3 b1c3:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t d7d5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t e7e5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t c5d4 c2c3:t g8f6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t d7d5"],
        ["w","Smith-Morra Gambit","e2e4:t c7c5 d2d4:t e7e6"],
        ["w","Smith-Morra Gambit","e2e4:t c7c6"],
        ["w","Smith-Morra Gambit","e2e4:t e7e6"],
        ["b","Stafford Gambit","c2c4"],
        ["b","Stafford Gambit","d2d4"],
        ["b","Stafford Gambit","e2e4 e7e5:t b1c3"],
        ["b","Stafford Gambit","e2e4 e7e5:t d2d4"],
        ["b","Stafford Gambit","e2e4 e7e5:t f1e2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t b1c3"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t d1d4 d7d5:t c1e3 c7c5:t f1b5 b8c6:t d4d3 a7a6:t b5c6 b7c6:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t d1d4 d7d5:t e5d6 e4d6:t d4f4 b8c6:t b1c3 c8f5:t f1b5 d8e7:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t f3d4 f8c5:t c1e3 d7d6:t d1d3 d6e5:t d4b5 c5e3:t d3e3 f7f5:t"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t e4e5 f6e4:t f3d4 f8c5:t d1g4 e4f2:x g4g7 h8f8:t b1c3 d8h4:t d4f3 h4g4:g"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g b1d2 d7d5:t e1g1 b4d2:t f3d2 d5e4:g"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g b1d2 d7d5:t e4e5"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t d2d4 e5d4:t f1d3 f8b4:g c1d2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t f1e2"],
        ["b","Stafford Gambit","e2e4 e7e5:t g1f3 g8f6:t f3e5"],
        ["b","Stafford Gambit","g1f3"],
        ["b","Traxler Counterattack","d2d4"],
        ["b","Traxler Counterattack","e2e3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t b1c3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t d1h5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1b5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t d2d3"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t d2d4"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x c4f7 e8e7:t f7b3 d8e8:t d2d3 d7d6:t g5f3 a7a5:t b3a4 e8g6:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x c4f7 e8e7:t f7c4 d8e8:t c2c3 h7h6:t g5f3 f6e4:t d2d4 e5d4:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x d2d4 d7d5:t c4d5 f6d5:g d4c5 d5b4:t a2a3 b4a6:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x d2d4 d7d5:t d4c5"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f1 d8e7:t f7h8 d7d5:t e4d5 c8g4:g c4e2 g4e2:t"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f2 f6e4:t f2e1"],
        ["b","Traxler Counterattack","e2e4 e7e5:t g1f3 b8c6:t f1c4 g8f6:t f3g5 f8c5:x g5f7 c5f2:t e1f2 f6e4:t f2g1 d8h4:t g2g3 h4f6:x d1e1 c6d4:t"],
        ["b","Traxler Counterattack","g1f3"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t c7c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t c7c6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t d7d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t f8c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t a5c4 d3c4:t d7d6 f2f4:t c8e6 d1e2:t e5f4 c1f4:t g7g6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t a5c4 d3c4:t f8c5 f2f4:t d7d6 g1f3:t c8g4 f4e5:t d6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t d7d6 c4a2:t a5c6 f2f4:t c8e6 a2e6:t f7e6 f4e5:t d6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t c6a5 a2a3:t d7d6 c4a2:t c8e6 c3d5:t a5c6 f2f4:t e5f4 c1f4:t c6e5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t f8b4 g1e2:t c6a5 a2a3:t"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t b8c6 d2d3:t f8b4 g1e2:t d7d5 e4d5:t f6d5 c4d5:t d8d5 e1g1:t d5d7 a2a3:t b4d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f6e4 d1h5:t e4d6"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f8b4"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e5 b1c3:t g8f6 f1c4:t f8c5"],
        ["w","Vienna, Frankenstein-Dracula","e2e4:t e7e6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g b7b6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t d5a5 c1b2:t b8c6 a3b4:t a5b4 b2c3:t b4b6 b1a3:t"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t d5a5 c1b2:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t b8c6 c2c4:t d5e6 f1d3:t g8f6 e1g1:t f8c5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t c8g4 f1e2:t b8c6 h2h3:t g4f5 e1g1:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e5 c1b2:t g8f6 a3b4:t f8b4 b1c3:g b4c3 d2c3:t d5d1"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e6 c1b2:t b8c6 a3b4:t d5e4 f1e2:t e4b4 b2c3:t b4f4"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t d8d5 g1f3:t e7e6 c1b2:t g8f6 f1e2:t d5d8 e1g1:t b8c6 d2d4:t f8d6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t e7e5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t d7d5 e4d5:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t e7e5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t e7e6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g c5b4 a2a3:t g8f6"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g d7d5"],
        ["w","Wing Gambit","e2e4:t c7c5 b2b4:g e7e5"],
        ["w","Wing Gambit","e2e4:t c7c6"],
        ["w","Wing Gambit","e2e4:t e7e6"]
    ];
    // </book>

    const gambits = (() => {
        let built = null;
        const KEY = (board, turn) => board.join('') + turn;
        /** "e2e4:t c7c5" -> [{uci: 'e2e4', kind: 't'}, {uci: 'c7c5', kind: ''}] */
        function parseMoves(moves) {
            const out = [];
            for (const tok of String(moves || '').split(' ')) {
                if (!tok) continue;
                const i = tok.indexOf(':');
                out.push({uci: i >= 0 ? tok.slice(0, i) : tok, kind: i >= 0 ? tok.slice(i + 1) : ''});
            }
            return out;
        }
        /** Adds one line to the book. It fills the positions, the opening name and the moves of the side that plays it. */
        function addLine(st, side, name, moves) {
            st.lines++;
            const toks = parseMoves(moves);
            const li = st.parsed.length;
            let board = START_BOARD.slice(), turn = 'w';
            for (let i = 0; i < toks.length; i++) {
                const tk = toks[i];
                const k = KEY(board, turn);
                st.posSet.add(k);
                if (!st.nameAt.has(k)) st.nameAt.set(k, name);
                let lst = st.pass.get(k);
                if (!lst) st.pass.set(k, lst = []);
                lst.push({line: li, at: i});
                if (tk.kind && turn === side) {
                    let arr = st.map.get(k);
                    if (!arr) st.map.set(k, arr = []);
                    if (!arr.some((x) => x.move === tk.uci && x.name === name)) {      // the same move can belong to several openings: one entry for each
                        arr.push({move: tk.uci, name, kind: tk.kind});
                        st.entries++;
                    }
                }
                board = applyUci(board, tk.uci);
                turn = other(turn);
            }
            const end = KEY(board, turn);
            st.posSet.add(end);
            if (!st.nameAt.has(end)) st.nameAt.set(end, name);
            let lst = st.pass.get(end);
            if (!lst) st.pass.set(end, lst = []);
            lst.push({line: li, at: toks.length});
            st.parsed.push({side, name, toks});
        }
        function build() {
            const st = {map: new Map(), posSet: new Set(), nameAt: new Map(), pass: new Map(), parsed: [], lines: 0, entries: 0};
            for (const [side, name, moves] of GAMBIT_DATA) addLine(st, side, name, moves);
            built = st;
        }
        const ensure = () => { if (!built) build(); };
        const unique = (arr) => {
            const seen = new Set();
            const out = [];
            for (const x of arr) {
                if (seen.has(x.move)) continue;
                seen.add(x.move);
                out.push(x);
            }
            return out;
        };
        return {
            /** The book moves for the side to move; mode 1 (Traps) uses only the moves that cost next to nothing, mode 2 all of them.
             *  `pick` = one opening name from names(): only the lines of that opening are used (empty = the whole book). */
            candidates(board, turn, mode, pick) {
                if (!mode) return [];
                ensure();
                let arr = built.map.get(KEY(board, turn)) || [];
                arr = unique(pick ? arr.filter((x) => x.name === pick) : arr);
                return mode >= 2 ? arr : arr.filter((x) => x.kind === 't');
            },
            /** Every curated opening in the book with the side that plays it, sorted by name: [{name, side: 'w' | 'b'}]. */
            names() {
                ensure();
                const seen = new Set(), out = [];
                for (const [side, name] of GAMBIT_DATA) {
                    if (seen.has(name)) continue;
                    seen.add(name);
                    out.push({name, side});
                }
                return out.sort((a, b) => a.name.localeCompare(b.name));
            },
            /** The curated opening name of this position, or '' when no opening line passes through it. */
            openingName(board, turn) {
                ensure();
                const k = KEY(board, turn);
                const passes = built.pass.get(k);
                if (passes && passes.length > 1) {                       // several book lines pass through here: the most common opening name wins
                    const counts = new Map();
                    for (const p of passes) {
                        const nm = built.parsed[p.line] && built.parsed[p.line].name;
                        if (nm) counts.set(nm, (counts.get(nm) || 0) + 1);
                    }
                    let best = '', bestN = 0;
                    for (const [nm, c] of counts) if (c > bestN || (c === bestN && nm.length > best.length)) { best = nm; bestN = c; }
                    if (best) return best;
                }
                return built.nameAt.get(k) || '';
            },
            isBook(board, turn) {
                ensure();
                return built.posSet.has(KEY(board, turn));
            },
            stats() {
                ensure();
                const b = built;
                return {
                    lines: GAMBIT_DATA.length,
                    entries: b ? b.entries : 0,
                    positions: b ? b.posSet.size : 0
                };
            }
        };
    })();

    /**
     * Picks a book move when the live engine agrees that it is safe: it must be in the engine's list of lines, at most `tol` worse than
     * the best line, and the position must not be lost. Never when the game is already won or lost, or when the clock is low.
     * @param lines the engine's lines (best first) of this position
     * @returns {move, line, name, kind} or null
     */
    function gambitChoice(board, turn, mode, lines, rnd, pick) {
        const cands = gambits.candidates(board, turn, mode, pick);
        if (!cands.length || !lines || !lines.length) return null;
        const top = lineScore(lines[0]);
        if (top >= 400 || top <= -200) return null;
        const tol = mode >= 2 ? 110 : 30, floor = mode >= 2 ? -120 : -60;
        const ok = [];
        for (const c of cands) {
            const l = lines.find((x) => x.move === c.move);
            if (!l) continue;
            const sc = lineScore(l);
            if (top - sc <= tol && sc >= floor) ok.push({move: c.move, line: l, name: c.name, kind: c.kind, sc});
        }
        if (!ok.length) return null;
        return ok[Math.floor((rnd || Math.random)() * ok.length)];
    }

    // ====================================================================== Patricia 5.1 host (WebAssembly "reactor" module)
    /**
     * Runs the Patricia WebAssembly module (built by userscript/engines/build-patricia-wasm.sh). Self-contained on purpose: its text is
     * also put into a Web Worker, so it must not use anything from the outside.
     * @param bytes ArrayBuffer of patricia-5.1.wasm
     * @param emit  called with every line the engine prints
     * @returns Promise of {send(lines)}: gives the engine UCI lines and returns after it has answered them (a "go" is answered
     *          completely before send() returns, the search runs inside it)
     */
    function makePatricia(bytes, emit) {
        let mem = null;
        const stdin = [];
        let cur = null, curPos = 0;
        let outBuf = '';
        const te = new TextEncoder(), td = new TextDecoder();
        const view = () => new DataView(mem.buffer);
        const wasi = {
            environ_sizes_get(a, b) { const v = view(); v.setUint32(a, 0, true); v.setUint32(b, 0, true); return 0; },
            environ_get() { return 0; },
            clock_time_get(id, prec, out) { const t = BigInt(Math.round((typeof performance !== 'undefined' ? performance.timeOrigin + performance.now() : Date.now()) * 1e6)); view().setBigUint64(out, t, true); return 0; },
            fd_close() { return 0; },
            fd_fdstat_get(fd, out) { const v = view(); v.setUint8(out, fd <= 2 ? 2 : 4); v.setUint16(out + 2, 0, true); v.setBigUint64(out + 8, 0n, true); v.setBigUint64(out + 16, 0n, true); return 0; },
            fd_seek() { return 70; },
            fd_read(fd, iovs, n, nread) {
                const v = view(); let total = 0;
                if (fd !== 0) { v.setUint32(nread, 0, true); return 0; }
                for (let i = 0; i < n; i++) {
                    const ptr = v.getUint32(iovs + i * 8, true), len = v.getUint32(iovs + i * 8 + 4, true);
                    let got = 0;
                    while (got < len) {
                        if (!cur || curPos >= cur.length) { cur = stdin.length ? stdin.shift() : null; curPos = 0; if (!cur) break; }
                        const k = Math.min(len - got, cur.length - curPos);
                        new Uint8Array(mem.buffer, ptr + got, k).set(cur.subarray(curPos, curPos + k));
                        got += k; curPos += k;
                    }
                    total += got;
                    if (got < len) break;
                }
                v.setUint32(nread, total, true);
                return 0;                                   // 0 bytes = end of input: the UCI loop returns
            },
            fd_write(fd, iovs, n, nwritten) {
                const v = view(); let total = 0;
                for (let i = 0; i < n; i++) {
                    const ptr = v.getUint32(iovs + i * 8, true), len = v.getUint32(iovs + i * 8 + 4, true);
                    if (fd === 1 || fd === 2) outBuf += td.decode(new Uint8Array(mem.buffer, ptr, len));
                    total += len;
                }
                v.setUint32(nwritten, total, true);
                let p;
                while ((p = outBuf.indexOf('\n')) >= 0) { const line = outBuf.slice(0, p).replace(/\r$/, ''); outBuf = outBuf.slice(p + 1); if (line) emit(line); }
                return 0;
            },
            proc_exit(code) { throw new Error('the engine stopped (' + code + ')'); },
            random_get(ptr, len) { const a = new Uint8Array(mem.buffer, ptr, len); for (let i = 0; i < len; i++) a[i] = (Math.random() * 256) | 0; return 0; }
        };
        return WebAssembly.instantiate(bytes, {wasi_snapshot_preview1: wasi}).then((r) => {
            const ex = r.instance.exports;
            mem = ex.memory;
            if (ex._initialize) ex._initialize();
            ex.patricia_init();
            return {
                send(lines) {
                    for (const l of lines) stdin.push(te.encode(l + '\n'));
                    ex.patricia_run();
                    if (outBuf) { emit(outBuf); outBuf = ''; }
                }
            };
        });
    }


    // ====================================================================== settings
    const DEFAULTS = {
        enabled: true, side: 'auto', thinkLevel: 2, rating: 'auto', human: false, aggressive: false, fastMate: true, avoidDraws: false, three: true, block: 0, lineShown: true, automove: false,
        autoDelay: 500,
        gambit: 1, gambitName: '', hideArrows: true, deviceMode: 'auto',
        sound: false, opening: false,
        // hidden features: off by default and their buttons are not shown in the window
        tablebase: false, danger: false, safeMode: false, openingReplies: false, oppProfile: false, smartClock: false, brilliantMode: false, trickyMode: false, superHuman: false, trickStats: null, evalBar: false,
        siteAdapters: false, coachNotes: false,
        hideDebug: true, x: null, y: 60, lift: 0, theme: 'auto', tab: 'engine', collapsed: false, features: true, shown: {}
    };
    const THINK_MS = [250, 1000, 3000, 8000];
    const THINK_NAMES = ['Instant', 'Fast', 'Normal', 'Deep'];
    const GAMBIT_NAMES = ['OFF', 'Traps'];
    const RATING_CYCLE = ['auto', '800', '1200', '1600', '2000', '2400'];
    const SF_NAME = 'Stockfish 19', SF_FULL_NAME = 'Stockfish 19 (full)', PAT_NAME = 'Patricia 5.1';
    const SF_FILES = [                                                 // unpkg first: jsDelivr refuses the npm stockfish package (over its 150 MB package size limit)
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/engines/stockfish-19-lite-single.js', 'https://raw.githubusercontent.com/hhhhhahajnzannzj/chess-helper/main/userscript/engines/stockfish-19-lite-single.wasm']
    ];
    const SF_FULL_FILES = [                                            // the same full Stockfish 19 build chess.com offers (about 95 MB)
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-single.wasm']
    ];
    const REPO = 'hhhhhahajnzannzj/chess-helper';

    const PAT_FILES = [
        'https://raw.githubusercontent.com/' + REPO + '/main/userscript/engines/patricia-5.1.wasm',
        'https://cdn.jsdelivr.net/gh/' + REPO + '@main/userscript/engines/patricia-5.1.wasm',
        'https://raw.githubusercontent.com/' + REPO + '/human-like/userscript/engines/patricia-5.1.wasm',
        'https://cdn.jsdelivr.net/gh/' + REPO + '@human-like/userscript/engines/patricia-5.1.wasm'
    ];
    const CLOUD_EVAL = 'https://lichess.org/api/cloud-eval';

    const store = {
        get(k, d) {
            try {
                if (typeof GM_getValue === 'function') return GM_getValue(k, d);
            } catch (e) { /* use the page storage */ }
            try {
                const v = localStorage.getItem('chess-helper-' + k);
                return v === null ? d : JSON.parse(v);
            } catch (e) {
                return d;
            }
        },
        set(k, v) {
            try {
                if (typeof GM_setValue === 'function') {
                    GM_setValue(k, v);
                    return;
                }
            } catch (e) { /* use the page storage */ }
            try {
                localStorage.setItem('chess-helper-' + k, JSON.stringify(v));
            } catch (e) { /* nothing to do */ }
        }
    };
    const settings = {};
    for (const k of Object.keys(DEFAULTS)) {
        let v = store.get(k, DEFAULTS[k]);
        if (typeof v !== typeof DEFAULTS[k] && DEFAULTS[k] !== null) v = DEFAULTS[k];
        settings[k] = v;
    }
    if (store.get('thinkLevel', null) === null) {                       // from version 2.1 and older: Fast/Normal/Deep were 0/1/2, Instant is new at 0
        const old = store.get('think', null);
        if (typeof old === 'number' && old >= 0 && old <= 2) settings.thinkLevel = old + 1;
    }
    // Auto move is remembered like every other switch; it starts OFF only on the very first run.
    // Auto move delay: an older version stored only milliseconds (a number); that still works, and the box shows it as seconds.
    const save = (k, v) => {
        settings[k] = v;
        store.set(k, v);
    };
    if (!store.get('autoDelayV291', false)) {                           // 2.9.1: the "Human" delay is gone and the default is 0.5 s
        if (store.get('autoDelayHuman', false) || settings.autoDelay === 300) save('autoDelay', 500);
        save('autoDelayHuman', false);
        save('autoDelayV291', true);
    }

    /** The chess website of this page: 'chess.com', 'lichess.org' or 'other' (from the address, or the board's own elements). */
    function detectSiteKind(host, chessComDom, lichessDom) {
        const h = String(host || '').toLowerCase();
        if (/(^|\.)chess\.com$/.test(h) || chessComDom) return 'chess.com';
        if (/(^|\.)lichess\.org$/.test(h) || lichessDom) return 'lichess.org';
        return 'other';
    }
    function siteKind() {
        let cc = false, li = false;
        try { cc = !!document.querySelector('wc-chess-board, chess-board'); } catch (e) { /* no document */ }
        try { li = !!document.querySelector('cg-board, .cg-wrap'); } catch (e) { /* no document */ }
        return detectSiteKind((typeof location !== 'undefined' && location.hostname) || '', cc, li);
    }

    /** "mobile" or "pc": phones and tablets get the mobile layout, computers the PC one. */
    function detectDevice(ua, coarse) {
        const s = String(ua || '');
        if (/Android|iPhone|iPad|iPod|Mobile|Opera Mini|IEMobile|Silk|Kindle|Windows Phone/i.test(s)) return 'mobile';
        if (coarse) return 'mobile';
        return 'pc';
    }
    function deviceKind() {
        if (settings.deviceMode === 'pc' || settings.deviceMode === 'mobile') return settings.deviceMode;
        let coarse = false;
        try {
            coarse = !!(window.matchMedia && window.matchMedia('(pointer: coarse)').matches) ||
                ((navigator.maxTouchPoints || 0) > 1 && /Macintosh/i.test(navigator.userAgent || ''));
        } catch (e) { /* no media query */ }
        return detectDevice((typeof navigator !== 'undefined' && navigator.userAgent) || '', coarse);
    }

    // ====================================================================== the engines (Stockfish 19 and Patricia 5.1 in WebAssembly)
    const unsafeWin = () => (typeof unsafeWindow !== 'undefined' && unsafeWindow) || window;
    const delay = (ms) => new Promise((r) => setTimeout(r, ms));
    const errText = (e) => String((e && (e.message || e.reason || e.type)) || e || 'unknown error').slice(0, 160);

    function gmGet(url, type, onProgress) {
        return new Promise((resolve, reject) => {
            const gm = typeof GM_xmlhttpRequest === 'function' ? GM_xmlhttpRequest
                : (typeof GM !== 'undefined' && GM && typeof GM.xmlHttpRequest === 'function' ? GM.xmlHttpRequest : null);
            if (gm) {
                try {
                    gm({
                        method: 'GET', url, responseType: type === 'text' ? 'text' : 'arraybuffer', timeout: 120000,
                        onprogress: (p) => { if (onProgress && p && p.lengthComputable) onProgress(p.loaded / p.total); },
                        onload: (r) => (r.status >= 200 && r.status < 300 && r.response ? resolve(r.response) : reject(new Error('HTTP ' + r.status + ' from ' + new URL(url).host))),
                        onerror: () => reject(new Error('network error (' + new URL(url).host + ')')),
                        ontimeout: () => reject(new Error('timeout (' + new URL(url).host + ')'))
                    });
                    return;
                } catch (e) { /* fall through to fetch */ }
            }
            fetch(url).then((r) => (r.ok ? (type === 'text' ? r.text() : r.arrayBuffer()) : Promise.reject(new Error('HTTP ' + r.status)))).then(resolve, reject);
        });
    }

    // the downloaded engine files are kept in the browser (IndexedDB of this site) so they are fetched only once per site
    const idbCache = {
        open() {
            return new Promise((resolve, reject) => {
                try {
                    const rq = indexedDB.open('chess-helper-cache', 1);
                    rq.onupgradeneeded = () => rq.result.createObjectStore('f');
                    rq.onsuccess = () => resolve(rq.result);
                    rq.onerror = () => reject(rq.error);
                } catch (e) { reject(e); }
            });
        },
        async get(key) {
            try {
                const db = await this.open();
                return await new Promise((resolve) => {
                    const rq = db.transaction('f').objectStore('f').get(key);
                    rq.onsuccess = () => resolve(rq.result || null);
                    rq.onerror = () => resolve(null);
                });
            } catch (e) { return null; }
        },
        async put(key, val) {
            try {
                const db = await this.open();
                await new Promise((resolve) => {
                    const tx = db.transaction('f', 'readwrite');
                    tx.objectStore('f').put(val, key);
                    tx.oncomplete = () => resolve();
                    tx.onerror = () => resolve();
                });
            } catch (e) { /* the cache is optional */ }
        },
        async del(key) {
            try {
                const db = await this.open();
                await new Promise((resolve) => {
                    const tx = db.transaction('f', 'readwrite');
                    tx.objectStore('f').delete(key);
                    tx.oncomplete = () => resolve();
                    tx.onerror = () => resolve();
                });
            } catch (e) { /* the cache is optional */ }
        }
    };
    try { if (navigator.storage && navigator.storage.persist) navigator.storage.persist(); } catch (e) { /* the browser decides */ }      // keep the engine files for good: the browser may not clear them to free space

    /**
     * Engine auto-update. At most every 6 hours it asks (1) engines/manifest.json of this project for a newer Patricia / Stockfish and
     * (2) the npm registry for a newer Stockfish. A newer engine is downloaded in the background and saved in the cache under the same keys
     * the normal download uses, so it starts from the next engine start on. A new Stockfish that fails to start is deleted again.
     */
    async function updateEngines() {
        try {
            if (Date.now() - Number(store.get('engCheck', 0)) < 6 * 3600 * 1000) return;
            store.set('engCheck', Date.now());
            const have = store.get('engVer', {}) || {};
            const jobs = [];
            try {
                const m = JSON.parse(await gmGet('https://raw.githubusercontent.com/' + REPO + '/main/userscript/engines/manifest.json', 'text'));
                if (m.pat && m.pat.version && m.pat.version !== (have.pat || '5.1')) jobs.push({k: 'pat', ver: m.pat.version, files: [['patricia-5.1.wasm', m.pat.wasm]]});
                if (m.sf && m.sf.version && m.sf.version !== (have.sf || '19.0.2')) jobs.push({k: 'sf', ver: m.sf.version, files: [['sf19.js', m.sf.js, 'text'], ['sf19.wasm', m.sf.wasm]]});
            } catch (e) { /* no manifest: npm below */ }
            if (!jobs.some((j) => j.k === 'sf')) {
                try {
                    const v = JSON.parse(await gmGet('https://registry.npmjs.org/stockfish/latest', 'text')).version;
                    const base = 'https://unpkg.com/stockfish@' + v + '/bin/stockfish-' + String(v).split('.')[0] + '-lite-single.';
                    if (v && v !== (have.sf || '19.0.2') && Number(String(v).split('.')[0]) >= 19) jobs.push({k: 'sf', ver: v, files: [['sf19.js', [base + 'js'], 'text'], ['sf19.wasm', [base + 'wasm']]]});
                } catch (e) { /* offline */ }
            }
            for (const j of jobs) {
                const got = [];
                for (const [key, urls, type] of j.files) {
                    let data = null;
                    for (const u of urls || []) {
                        try { data = await gmGet(u, type || 'bin'); if (data && (type === 'text' ? data.length > 1000 : data.byteLength > 100000)) break; data = null; } catch (e) { data = null; }
                    }
                    if (!data) break;
                    got.push([key, data]);
                }
                if (got.length !== j.files.length) continue;                       // a half update is never saved
                for (const [key, data] of got) await idbCache.put(key, data);
                have[j.k] = j.ver;
                store.set('engVer', have);
                if (j.k === 'sf') store.set('engSfNew', true);
            }
        } catch (e) { /* updates are a bonus */ }
    }

    /** Downloads one file from the first host that answers (with a cache). */
    async function fetchFile(key, urls, type, onProgress) {
        const hit = await idbCache.get(key);
        if (hit && (type === 'text' ? typeof hit === 'string' && hit.length > 1000 : hit.byteLength > 100000)) return hit;
        const errors = [];
        for (const u of urls) {
            try {
                const data = await gmGet(u, type, onProgress);
                if (type !== 'text' && !(data && data.byteLength > 100000)) throw new Error('empty answer from ' + new URL(u).host);
                idbCache.put(key, data);
                return data;
            } catch (e) {
                errors.push(errText(e));
            }
        }
        throw new Error('download failed: ' + errors.join('; '));
    }

    /** A UCI engine behind a "transport" {post(line), terminate(), onLine}. Analyses run one after the other. */
    class UciEngine {
        constructor(label, transport) {
            this.label = label;
            this.t = transport;
            this.waiters = [];
            this.cur = null;
            this.chain = Promise.resolve();
            this.opts = {};
            this.t.onLine = (l) => this._line(String(l));
        }

        _line(l) {
            if (l.indexOf('id name ') === 0 && !this.idName) this.idName = l.slice(8).trim();        // what the engine calls itself: shown in the debug as proof of what runs
            if (this.cur) this.cur(l);
            for (const w of this.waiters.slice()) {
                if (w.pred(l)) {
                    this.waiters.splice(this.waiters.indexOf(w), 1);
                    clearTimeout(w.timer);
                    w.resolve(l);
                }
            }
        }

        waitFor(pred, ms, what) {
            return new Promise((resolve, reject) => {
                const w = {pred, resolve};
                w.timer = setTimeout(() => {
                    this.waiters.splice(this.waiters.indexOf(w), 1);
                    reject(new Error('no answer to "' + what + '" within ' + Math.round(ms / 1000) + ' s'));
                }, ms);
                this.waiters.push(w);
            });
        }

        async init() {
            const ok = this.waitFor((l) => l === 'uciok', 20000, 'uci');
            this.t.post('uci');
            await ok;
            await this.setOption('Hash', 128);
            const ready = this.waitFor((l) => l === 'readyok', 20000, 'isready');
            this.t.post('isready');
            await ready;
        }

        async setOption(name, value) {
            if (this.opts[name] === value) return;
            this.opts[name] = value;
            this.t.post('setoption name ' + name + ' value ' + value);
        }

        get crashed() {
            return !!this.t.crashed;
        }

        abort() {
            if (this.cur) this.t.post('stop');
        }

        /** @param req {fen, movetime, depth, multipv, mate} -> {best, lines:[{multipv, cp, mate, pv, depth}], label} */
        analyze(req) {
            const run = () => {
                if (req.cancelled && req.cancelled()) {                       // the position is no longer the one that was asked about: nothing is started
                    const e = new Error('cancelled');
                    e.cancelled = true;
                    return Promise.reject(e);
                }
                return this._analyze(req);
            };
            this.chain = this.chain.then(run, run);
            return this.chain;
        }

        async _analyze(req) {
            const lines = new Map();
            let depthSeen = 0, nodes = 0, nps = 0;
            const t0 = Date.now();
            let lastInfo = 0;
            const done = new Promise((resolve) => {
                this.cur = (l) => {
                    if (l.indexOf('info ') === 0) {
                        const info = parseInfo(l);
                        if (!info || !info.pv.length) return;
                        const bound = / (lowerbound|upperbound)( |$)/.test(l);
                        const m = /\bdepth (\d+)/.exec(l);
                        info.depth = m ? Number(m[1]) : 0;
                        info.move = info.pv[0];
                        const old = lines.get(info.multipv);
                        if (bound && old) return;
                        lines.set(info.multipv, info);
                        depthSeen = Math.max(depthSeen, info.depth);
                        const mn = /\bnodes (\d+)/.exec(l), mp = /\bnps (\d+)/.exec(l);
                        if (mn && info.multipv === 1) nodes = Number(mn[1]);
                        if (mp && info.multipv === 1) nps = Number(mp[1]);
                        if (req.onInfo && info.multipv === 1 && Date.now() - lastInfo > 150) {          // live progress: the best move so far and the depth
                            lastInfo = Date.now();
                            try { req.onInfo({depth: info.depth, nodes, nps, ms: Date.now() - t0, move: info.move, cp: info.cp, mate: info.mate}); } catch (e) { /* the progress is optional */ }
                        }
                    } else if (l.indexOf('bestmove') === 0) {
                        resolve(l.split(/\s+/)[1]);
                    }
                };
            });
            try {
                await this.setOption('MultiPV', Math.max(1, req.multipv || 1));
                this.t.post('position fen ' + req.fen);
                let goCmd = req.mate ? 'go mate ' + req.mate : (req.depth ? 'go depth ' + Math.max(1, Math.min(60, Math.round(req.depth))) : 'go movetime ' + Math.max(10, Math.round(req.movetime || 1000)));
                if (req.searchmoves && req.searchmoves.length) goCmd += ' searchmoves ' + req.searchmoves.slice(0, 6).join(' ');   // deeper check of a few moves only
                this.t.post(goCmd);
                const guard = req.depth ? 900000 : ((req.movetime || 1000) + 12000);
                const best = await Promise.race([done, delay(guard).then(() => { throw new Error('the engine did not finish'); })]);
                let list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                const seenMove = new Set();
                list = list.filter((x) => { if (!x.move || seenMove.has(x.move)) return false; seenMove.add(x.move); return true; });       // the same move is never listed twice
                const mv = best && best !== '(none)' && best !== '0000' ? best : (list[0] ? list[0].move : null);
                const ms = Date.now() - t0;
                if (!mv) return {best: null, none: true, lines: [], label: this.label, depth: depthSeen, nodes, nps, ms};       // no legal move: checkmate or stalemate
                if (!list.length) list = [{multipv: 1, cp: null, mate: null, pv: [mv], move: mv, depth: 0}];   // an engine that sent no info line: the move alone
                return {best: mv, lines: list, label: this.label, depth: depthSeen, nodes, nps: nps || (ms > 0 ? Math.round(nodes * 1000 / ms) : 0), ms};
            } catch (e) {
                this.t.post('stop');
                throw e;
            } finally {
                this.cur = null;
            }
        }

        terminate() {
            try { this.t.terminate(); } catch (e) { /* closed */ }
        }
    }

    /** A Web Worker as a transport. Plain text messages are engine lines; objects are control messages of our own workers. */
    function workerTransport(worker, wrapCommand) {
        const t = {
            onLine() {},
            post(cmd) { worker.postMessage(wrapCommand ? wrapCommand(cmd) : cmd); },
            terminate() { try { worker.terminate(); } catch (e) { /* closed */ } }
        };
        worker.addEventListener('message', (e) => {
            if (typeof e.data === 'string') t.onLine(e.data);
            else if (e.data && e.data.t === 'error') {                           // the engine crashed (a WebAssembly trap): finish the waiting search at once
                t.crashed = true;
                t.onLine('info string error ' + e.data.m);
                t.onLine('bestmove (none)');
            }
        });
        worker.addEventListener('error', () => {
            t.crashed = true;
            t.onLine('bestmove (none)');
        });
        return t;
    }

    /** Waits until a Worker either says something or fails (a page's security policy shows up as an "error" event). */
    function workerAlive(worker, ms) {
        return new Promise((resolve, reject) => {
            const timer = setTimeout(() => resolve(), ms);
            worker.addEventListener('error', (e) => { clearTimeout(timer); reject(new Error('the page blocked the worker (' + errText(e) + ')')); }, {once: true});
        });
    }

    async function makeWorker(url, how) {
        if (how === 'page') {
            const W = unsafeWin().Worker;
            if (!W) throw new Error('no Worker in the page');
            return new W(url);
        }
        return new Worker(url);
    }

    /** Stockfish 19 (single thread) from unpkg/jsDelivr inside a Web Worker: the lite build (about 2 MB) or the full build (about 95 MB). */
    async function startStockfishFiles(note, label, files, keys, sizeText) {
        const errors = [];
        note('Downloading ' + label + ' (' + sizeText + ')...');
        let js, wasm;
        const dl = [];
        for (const [jsUrl, wasmUrl] of files) {
            try {
                js = await fetchFile(keys[0], [jsUrl], 'text');
                wasm = await fetchFile(keys[1], [wasmUrl], 'bin', (p) => note('Downloading ' + label + '... ' + Math.round(p * 100) + ' %'));
                break;
            } catch (e) { dl.push(errText(e)); }
        }
        if (!js || !wasm) throw new Error(dl.join(' | '));
        const wasmUrl = URL.createObjectURL(new Blob([wasm], {type: 'application/wasm'}));
        const jsUrl = URL.createObjectURL(new Blob([js], {type: 'text/javascript'})) + '#' + encodeURIComponent(wasmUrl);
        for (const how of ['script', 'page']) {
            let w = null;
            try {
                note('Starting ' + label + ' (' + how + ' worker)...');
                w = await makeWorker(jsUrl, how);
                const eng = new UciEngine(label, workerTransport(w));
                await Promise.race([workerAlive(w, 25000).then(() => new Promise(() => {})), eng.init()]);
                eng.mode = how + ' worker';
                return eng;
            } catch (e) {
                errors.push(how + ' worker: ' + errText(e));
                try { if (w) w.terminate(); } catch (e2) { /* closed */ }
            }
        }
        throw new Error(errors.join(' | '));
    }
    /**
     * The Chess Helper Android app's browser puts its own native engines (the same official Stockfish 19 and Patricia 5.1, faster than
     * WebAssembly, several threads) behind window.ChessHelperNative: no download, and the page's security policy cannot block it.
     * Anywhere else this returns null and the WebAssembly engine below is used.
     */
    async function startNativeEngine(kind, label, note) {
        const N = typeof window !== 'undefined' ? window.ChessHelperNative : null;
        if (!N) return null;
        let tr = null;
        try {
            if (!N.has(kind)) return null;
            note('Starting the built-in ' + label + ' (native)...');
            const feed = window.__chEngines || (window.__chEngines = {});
            tr = {
                onLine() {},
                post(cmd) { N.send(kind, String(cmd)); },
                terminate() { delete feed[kind]; try { N.stop(kind); } catch (e) { /* gone */ } }
            };
            feed[kind] = (l) => {
                if (l === null) {                                                // the program ended: finish the waiting search at once
                    tr.crashed = true;
                    tr.onLine('info string error the built-in engine stopped');
                    tr.onLine('bestmove (none)');
                } else tr.onLine(l);
            };
            window.__chEngLines = (list) => { for (const e of list) { const f = (window.__chEngines || {})[e[0]]; if (f) f(e[1]); } };
            if (!N.start(kind)) throw new Error('it did not start');
            const eng = new UciEngine(label, tr);
            await eng.init();
            eng.mode = 'native, built into the app';
            return eng;
        } catch (e) {
            if (tr) tr.terminate();
            return null;                                                         // the WebAssembly engine takes over
        }
    }
    const startStockfish = async (note) => {
        const nat = await startNativeEngine('sf', SF_NAME, note);
        if (nat) return nat;
        try {
            return await startStockfishFiles(note, SF_NAME, SF_FILES, ['sf19.js', 'sf19.wasm'], '2 MB');
        } catch (e) {
            if (!store.get('engSfNew', false)) throw e;                              // an updated Stockfish that does not start: forget it, the pinned one downloads again
            store.set('engSfNew', false);
            const have = store.get('engVer', {}) || {};
            delete have.sf;
            store.set('engVer', have);
            await idbCache.del('sf19.js');
            await idbCache.del('sf19.wasm');
            return startStockfishFiles(note, SF_NAME, SF_FILES, ['sf19.js', 'sf19.wasm'], '2 MB');
        }
    };
    const startStockfishFull = (note) => startStockfishFiles(note, SF_FULL_NAME, SF_FULL_FILES, ['sf19full.js', 'sf19full.wasm'], '95 MB');

    function patriciaWorkerSource() {
        return makePatricia.toString() + '\n' +
            'var P = null;\n' +
            'self.onmessage = function (e) {\n' +
            '  var d = e.data;\n' +
            '  if (d.t === "init") {\n' +
            '    makePatricia(d.bytes, function (l) { self.postMessage(l); }).then(function (p) { P = p; self.postMessage({t: "ready"}); })\n' +
            '      .catch(function (err) { self.postMessage({t: "error", m: String((err && err.message) || err)}); });\n' +
            '  } else if (d.t === "send") {\n' +
            '    try { P.send(d.lines); } catch (err) { self.postMessage({t: "error", m: String((err && err.message) || err)}); }\n' +
            '  }\n' +
            '};\n';
    }

    /** Patricia 5.1 from this project's repository: first in a Web Worker, and when the page forbids that, straight in the page. */
    async function startPatricia(note) {
        const nat = await startNativeEngine('pat', PAT_NAME, note);
        if (nat) return nat;
        note('Downloading Patricia 5.1 (6 MB, once)...');
        const bytes = await fetchFile('patricia-5.1.wasm', PAT_FILES, 'bin', (p) => note('Downloading Patricia 5.1... ' + Math.round(p * 100) + ' %'));
        const errors = [];
        const src = patriciaWorkerSource();
        for (const how of ['script', 'page']) {
            let w = null;
            try {
                note('Starting Patricia 5.1 (' + how + ' worker)...');
                const url = URL.createObjectURL(new Blob([src], {type: 'text/javascript'}));
                w = await makeWorker(url, how);
                const ready = new Promise((resolve, reject) => {
                    const timer = setTimeout(() => reject(new Error('no answer within 20 s')), 20000);
                    w.addEventListener('message', (e) => {
                        if (e.data && e.data.t === 'ready') { clearTimeout(timer); resolve(); }
                        else if (e.data && e.data.t === 'error') { clearTimeout(timer); reject(new Error(e.data.m)); }
                    });
                    w.addEventListener('error', (e) => { clearTimeout(timer); reject(new Error('the page blocked the worker (' + errText(e) + ')')); });
                });
                const copy = bytes.slice(0);
                w.postMessage({t: 'init', bytes: copy}, [copy]);
                await ready;
                const eng = new UciEngine(PAT_NAME, workerTransport(w, (cmd) => ({t: 'send', lines: [cmd]})));
                await eng.init();
                eng.mode = how + ' worker';
                return eng;
            } catch (e) {
                errors.push(how + ' worker: ' + errText(e));
                try { if (w) w.terminate(); } catch (e2) { /* closed */ }
            }
        }
        try {                                                                  // no worker allowed: run it in the page (the page is busy while it thinks)
            note('Starting Patricia 5.1 (in the page)...');
            let host = null;
            const tr = {
                onLine() {},
                post(cmd) {
                    setTimeout(() => {
                        try {
                            host.send([cmd]);
                        } catch (e) {                                          // a WebAssembly trap: the engine is gone, a new one starts next time
                            tr.crashed = true;
                            tr.onLine('info string error ' + errText(e));
                            tr.onLine('bestmove (none)');
                        }
                    }, 0);
                },
                terminate() {}
            };
            host = await makePatricia(bytes, (l) => tr.onLine(l));
            const eng = new UciEngine(PAT_NAME, tr);
            await eng.init();
            eng.mode = 'in the page (it can freeze the page for a second)';
            eng.mainThread = true;
            return eng;
        } catch (e) {
            errors.push('in the page: ' + errText(e));
        }
        throw new Error(errors.join(' | '));
    }

    /** Lichess cloud evaluation: the last resort. It only knows positions that were analysed before. */
    class CloudEngine {
        constructor() {
            this.label = 'Lichess cloud';
            this.mode = 'cloud';
        }

        async analyze(req) {
            const url = CLOUD_EVAL + '?fen=' + encodeURIComponent(req.fen) + '&multiPv=' + Math.max(1, Math.min(5, req.multipv || 1));
            const txt = await gmGet(url, 'text');
            const j = JSON.parse(typeof txt === 'string' ? txt : new TextDecoder().decode(txt));
            if (!j || !j.pvs || !j.pvs.length) throw new Error('Lichess has no stored evaluation for this position');
            const lines = j.pvs.map((p, i) => {
                const mv = String(p.moves || '').split(' ');
                return {multipv: i + 1, cp: p.mate !== undefined ? null : p.cp, mate: p.mate !== undefined ? p.mate : null, pv: mv, move: mv[0], depth: j.depth || 0};
            });
            return {best: lines[0].move, lines, label: this.label, depth: j.depth || 0};
        }

        abort() {}
    }

    /** Starts every engine at most once; remembers why one failed (the panel shows it). */
    const Engines = {
        sf: {state: 'idle', engine: null, error: '', note: '', promise: null},
        sfFull: {state: 'idle', engine: null, error: '', note: '', promise: null},
        pat: {state: 'idle', engine: null, error: '', note: '', promise: null},
        cloud: new CloudEngine(),
        onChange() {},
        get(kind) {
            const slot = this[kind];
            if (slot.promise) return slot.promise;
            slot.state = 'loading';
            const note = (n) => { slot.note = n; this.onChange(); };
            slot.promise = (kind === 'sf' ? startStockfish(note) : kind === 'sfFull' ? startStockfishFull(note) : startPatricia(note)).then((eng) => {
                slot.state = 'ready';
                slot.engine = eng;
                slot.note = 'ready (' + eng.mode + ')' + (eng.idName ? ' · the engine says: "' + eng.idName + '"' : '');
                this.onChange();
                return eng;
            }, (e) => {
                slot.state = 'failed';
                slot.error = errText(e);
                slot.note = 'could not start: ' + slot.error;
                this.onChange();
                throw e;
            });
            slot.promise.catch(() => {});
            return slot.promise;
        },
        retry(kind) {
            const slot = this[kind];
            if (slot.engine) slot.engine.terminate();
            slot.state = 'idle';
            slot.engine = null;
            slot.promise = null;
            slot.error = '';
        }
    };


    // ====================================================================== choosing the move
    const rnd = () => Math.random();
    const givesCheck = (board, uci) => {
        const mv = parseUci(uci);
        if (!mv) return false;
        const pc = board[mv.from];
        return pc !== '.' && kingAttacked(applyUci(board, uci), other(colorOf(pc)));
    };
    const toCand = (l) => ({move: l.move, cp: l.cp, mate: l.mate});

    /**
     * Asks the engines in the order of the preference; the first one that answers wins. When the wanted engine cannot start, the
     * next one answers and the panel says so.
     */
    async function runEngines(order, req, trail, sink) {
        const errors = [];
        for (const kind of order) {
            try {
                if (req.cancelled && req.cancelled()) {
                    const c = new Error('cancelled');
                    c.cancelled = true;
                    throw c;
                }
                let eng;
                if (kind === 'cloud') eng = Engines.cloud;
                else eng = await Engines.get(kind);
                const r = Object.assign({}, req);
                if (eng.mainThread) r.movetime = Math.min(r.movetime, 900);          // in the page the page itself waits for the engine
                let res;
                try {
                    res = await eng.analyze(r);
                } finally {
                    if (eng.crashed && Engines[kind] && Engines[kind].engine === eng) Engines.retry(kind);       // a crashed engine is replaced by a fresh one next time
                }
                if (res && res.none) {
                    const g = new Error('the position has no legal move');
                    g.gameOver = true;
                    throw g;
                }
                if (!res || !res.best) throw new Error('no move came back');
                if (errors.length) trail.push(errors.join(' | '));
                if (sink) {                                                              // what the person sees: which engine, how deep, how many nodes
                    sink.lines = res.lines;
                    sink.info = {engine: eng.label, kind, depth: res.depth, nodes: res.nodes, nps: res.nps, ms: res.ms};
                }
                return {res, engine: eng.label, kind};
            } catch (e) {
                if (e && (e.gameOver || e.cancelled)) throw e;
                errors.push((kind === 'sf' ? SF_NAME : kind === 'pat' ? PAT_NAME : 'Lichess cloud') + ': ' + errText(e));
            }
        }
        throw new Error(errors.join(' | '));
    }

    /**
     * @param ctx {fen, board, turn, seen: Map(positionKey -> times), meter: Meter, opts: {...settings}}
     * @returns {move, kind, note, cp, mate, engine, accuracy}
     */
    async function decide(ctx) {
        try {
            return await decideInner(ctx);
        } catch (e) {
            if (e && e.gameOver) return {move: null, gameOver: kingAttacked(ctx.board, ctx.turn) ? 'mate' : 'stalemate', kind: 'over', note: '', cp: null, mate: null, pv: null, accuracy: null, trail: []};
            throw e;
        }
    }

    /** The think time after the clock: the less time is left, the less the engine thinks (null = the clock is not known). */
    function thinkTime(base, timeLeft) {
        if (timeLeft === null || timeLeft === undefined || !(timeLeft >= 0)) return base;
        return Math.max(80, Math.min(base, Math.round(timeLeft * 1000 / 35)));
    }

    /** The score, from the mover's view, of the position after `uci`; `line` is the opponent's first choice there. */
    async function judge(ctx, rq, order, uci, search) {
        const child = childFen(ctx.fen, ctx.board, uci);
        try {
            const r = await runEngines(order, rq(Object.assign({fen: child.fen, multipv: 1, onInfo: null}, search)), []);
            return {score: -lineScore(r.res.lines[0]), reply: r.res.best, child};
        } catch (e) {
            if (!e || !e.gameOver) throw e;
            return {score: kingAttacked(child.board, other(ctx.turn)) ? MATE_SCORE - 1 : 0, reply: '', child};       // mate, or stalemate
        }
    }

    /** Brilliant Mode: looks for a sound sacrifice among ALL legal moves and checks each one by searching the position after it. */
    async function findBrilliant(ctx, rq, T, trail) {
        const wide = await runEngines(['sf', 'pat', 'cloud'], rq({fen: ctx.fen, movetime: Math.round(T * 0.2), multipv: 64}), trail);
        const lines = wide.res.lines;
        if (!lines.length || lines[0].mate > 0) return null;                                 // a forced mate is never passed over
        const top = winPct(lineScore(lines[0]));
        if (top < 40 || top >= 93) return null;
        const sacs = lines.filter((l) => l.move && !(l.mate < 0) && winPct(lineScore(l)) >= top - 15)
            .map((l) => ({line: l, gave: sacrificeOf(ctx.board, l.move, ctx.turn)})).filter((x) => x.gave >= 2).slice(0, 3);
        if (!sacs.length) return null;
        const search = {movetime: Math.max(30, Math.round(T * 0.14))};
        const order = ['sf', 'pat', 'cloud'];
        const ref = await judge(ctx, rq, order, lines[0].move, search);
        const refWin = winPct(ref.score);
        if (refWin >= 92) return null;                                                       // already won: nothing brilliant about giving material
        for (const s of sacs) {
            const j = s.line.move === lines[0].move ? ref : await judge(ctx, rq, order, s.line.move, search);
            const w = winPct(j.score);
            if (w >= 50 && refWin - w <= 3) return {move: s.line.move, gave: s.gave, win: w, score: j.score, engine: wide.engine};
        }
        return null;
    }

    /**
     * Tricky Mode: among the sound moves, the one where the natural-looking reply (grabbing material, or what a first glance suggests)
     * loses the most. Returns {move, note, score, trick, engine} or null.
     */
    async function findTrick(ctx, rq, T, trail) {
        const wide = await runEngines(['sf', 'pat'], rq({fen: ctx.fen, movetime: Math.round(T * 0.25), multipv: 8}), trail);
        const lines = wide.res.lines;
        if (!lines.length || lines[0].mate > 0) return null;
        const top = winPct(lineScore(lines[0]));
        const sound = lines.filter((l) => l.move && !(l.mate < 0) && winPct(lineScore(l)) >= Math.max(30, top - 7)).slice(0, 5);
        const each = Math.max(25, Math.round(T * 0.075));
        const stats = ctx.opts.trickStats;
        const key = ctx.fen.split(' ').slice(0, 2).join(' ');
        let found = null;
        for (const l of sound) {
            const after = childFen(ctx.fen, ctx.board, l.move);
            // the first glance is searched before the deep search, so the engine's memory of the deep one does not answer for it
            const glance = await judge(ctx, rq, ['sf', 'pat'], l.move, {depth: 2});
            const deep = await judge(ctx, rq, ['sf', 'pat'], l.move, {movetime: each});
            const solid = winPct(deep.score);
            if (solid < Math.max(30, top - 8)) continue;
            const baits = [];
            for (const [kind, reply] of [['grab', grabMove(after.board, other(ctx.turn))], ['glance', glance.reply]]) {
                if (!reply || reply === deep.reply || baits.some((b) => b.move === reply)) continue;
                const then = await judge({fen: after.fen, board: after.board, turn: other(ctx.turn)}, rq, ['sf', 'pat'], reply, {movetime: each});
                const swing = winPct(-then.score) - solid;                                   // what the opponent's natural reply gives us
                if (swing >= 8) baits.push({kind, move: reply, swing});
            }
            if (!baits.length) continue;
            const refused = stats && stats.refused && stats.refused.indexOf(key + ' ' + l.move) >= 0;
            const value = solid + Math.max(...baits.map((b) => trickOdds(stats, b.kind) * b.swing)) * (refused ? 0.3 : 1);
            if (!found || value > found.value) found = {value, move: l.move, score: deep.score, baits, engine: wide.engine, after: after.board, key: key + ' ' + l.move};
        }
        if (!found || found.value < top + 1) return null;                                    // no trick worth more than simply the best move
        const b = found.baits.slice().sort((x, y) => y.swing - x.swing)[0];
        return {move: found.move, score: found.score, engine: found.engine, trick: {key: found.key, baits: found.baits, after: found.after},
            note: 'Trick: if the opponent answers ' + shortMove(found.after, b.move) + ', you gain ' + Math.round(b.swing) + ' % win chance'};
    }

    async function decideInner(ctx) {
        const o = ctx.opts, board = ctx.board;
        const low = o.timeLeft !== null && o.timeLeft !== undefined && o.timeLeft < 8;             // almost no time: the best move, as fast as possible
        let rawT = thinkTime(THINK_MS[Math.max(0, Math.min(THINK_MS.length - 1, o.think))], o.timeLeft);
        if (o.smartClock) {
            let critical = false;
            try { critical = dangerTags(board, ctx.turn, {}).danger; } catch (e) { critical = false; }
            rawT = smartClockMs(rawT, o.timeLeft, {critical});
        }
        // Auto move ON with a chosen delay: the search is fitted inside that delay, so the move is played at the chosen speed.
        // T is the TOTAL engine budget of this move; the searches below share it (main search, deeper check, boxes pass).
        // The aggressive path runs two searches in a row, so it uses a smaller part of the guard.
        let T = rawT;
        if (o.autoGuard > 0) {
            const share = (o.aggressive && !o.human) ? 0.58 : 0.95;
            T = Math.max(50, Math.min(rawT, Math.floor(o.autoGuard * share)));
        }
        const superHuman = !!o.superHuman;
        const human = o.human && !low && !superHuman;
        const elo = human ? o.elo : 0;
        const boxOn = !!o.three && !low;
        const began = Date.now();
        // Smarter search: the best move comes from a narrow, deep MultiPV search; close calls get a deeper check of the top two
        // moves only; the Best / Mid / Worst boxes come from a separate, short wide (MultiPV 64) pass, so they never weaken the best move.
        const trail = [];
        const sink = {};                                                     // the lines and the numbers (depth, nodes...) of the main analysis
        const rq = (r) => Object.assign({cancelled: ctx.cancelled, onInfo: ctx.onInfo}, r);
        const done = (move, kind, note, line, extra) => Object.assign({move, kind, note, cp: line ? line.cp : null, mate: line ? line.mate : null, pv: line && line.pv ? line.pv : null, accuracy: null, trail,
            lines: sink.lines || null, boxLines: sink.boxLines || null, info: sink.info || null}, extra || {});

        // ---- SuperHuman-like: it alone picks the move (no Brilliant, no trick, no book)
        if (superHuman) {
            const wide = await runEngines(o.aggressive ? ['pat', 'sf', 'cloud'] : ['sf', 'pat', 'cloud'], rq({fen: ctx.fen, movetime: T, multipv: 64}), trail, sink);
            const lines = wide.res.lines;
            const p = superHumanPick(board, lines.map(toCand), ctx.meter, rnd);
            const l = lines[p.index] || lines[0];
            return done(l.move, p.index === 0 ? 'best' : 'human', 'SuperHuman-like: ' + (p.blunder ? 'a blunder on purpose' : p.index === 0 ? 'the best move this time' : 'a human-looking move'),
                l, {engine: wide.engine, accuracy: p.accuracy, blunder: p.blunder});
        }

        // ---- Brilliant Mode / Tricky Mode (one of the two): searched first, on whichever engine is chosen
        if ((o.brilliant || o.tricky) && !low) {
            try {
                if (o.brilliant) {
                    const b = await findBrilliant(ctx, rq, T, trail);
                    if (b) return done(b.move, 'best', 'Brilliant move: it offers ' + b.gave + ' points of material and still holds', {cp: Math.abs(b.score) < MATE_SCORE - 100 ? Math.round(b.score) : null, mate: null}, {engine: b.engine});
                } else {
                    const t = await findTrick(ctx, rq, T, trail);
                    if (t) return done(t.move, 'attack', t.note, {cp: Math.abs(t.score) < MATE_SCORE - 100 ? Math.round(t.score) : null, mate: null}, {engine: t.engine, trick: t.trick});
                }
            } catch (e) {
                if (e && (e.gameOver || e.cancelled)) throw e;
                trail.push((o.brilliant ? 'Brilliant' : 'Tricky') + ' search: ' + errText(e));
            }
            T = Math.max(50, T - (Date.now() - began));                                      // nothing special: the normal move with the time left
        }

        // ---- Aggressive (Patricia 5.1): her attacking move, when Stockfish agrees it is safe; otherwise a healthy check; otherwise the best move
        if (o.aggressive && !human) {
            let pat = null, sf = null;
            try {
                pat = await runEngines(['pat'], rq({fen: ctx.fen, movetime: Math.round(T * 0.6), multipv: 3}), trail);
            } catch (e) {
                trail.push('Aggressive mode: ' + errText(e));
            }
            if (pat) {
                const pm = pat.res.lines.map(toCand).filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
                if (pm) return done(pm.move, 'mate', 'Aggressive: forced mate in ' + pm.mate + (pm.mate === 1 ? ' move!' : ' moves!'), pat.res.lines[0], {engine: pat.engine});
            }
            try {
                sf = await runEngines(pat ? ['sf'] : ['sf', 'cloud'], rq({fen: ctx.fen, movetime: Math.round(T * 0.62), multipv: Math.max(8, boxOn ? 12 : 0)}), trail, sink);
            } catch (e) {
                if (!pat) throw e;
                trail.push('Stockfish 19 could not check it: ' + errText(e));
            }
            if (sf) {
                const lines = sf.res.lines, top = lineScore(lines[0]);
                const mate = lines.map(toCand).filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
                if (mate) return done(mate.move, 'mate', 'Forced mate in ' + mate.mate + (mate.mate === 1 ? ' move!' : ' moves!'), lines[0], {engine: sf.engine});
                const tol = top >= 300 ? 60 : 100;
                if (pat) {
                    const hit = lines.findIndex((l) => l.move === pat.res.best && lineScore(l) >= top - tol);
                    if (hit >= 0) {
                        const same = hit === 0;
                        return done(lines[hit].move, 'attack', 'Aggressive: Patricia 5.1 attacks here' + (same ? ", and Stockfish 19 agrees it is the best move" : ', and Stockfish 19 rates it safe'),
                            lines[hit], {engine: PAT_NAME + ' + ' + SF_NAME});
                    }
                }
                const ck = lines.find((l) => lineScore(l) >= top - tol && givesCheck(board, l.move));
                if (ck) return done(ck.move, 'attack', 'Aggressive: a check that keeps the position healthy', ck, {engine: sf.engine});
                return done(lines[0].move, 'best', 'Aggressive: nothing safe to attack with, so the best move', lines[0], {engine: sf.engine});
            }
            const lines = pat.res.lines;                                                   // Stockfish is not available: Patricia alone
            const ck = lines.find((l) => givesCheck(board, l.move));
            const pick = ck || lines[0];
            return done(pick.move, ck ? 'attack' : 'best', 'Aggressive: Patricia 5.1 alone (Stockfish 19 could not start)', pick, {engine: PAT_NAME});
        }

        // ---- the normal and the Human-Like paths start from the same list of candidate moves
        const mainMs = Math.max(20, Math.round(T * (human ? 0.6 : (boxOn ? 0.64 : 0.82))));
        const checkMs = Math.max(20, Math.round(T * 0.18));
        const boxMs = Math.max(20, Math.round(T * 0.18));
        let bookMode = o.gambit;
        if (o.oppProfile && o.oppStyle) {                                               // opponent profile: traps vs solid moves
            if (o.oppStyle === 'traps') bookMode = 2;
            else if (o.oppStyle === 'solid') bookMode = 0;
        }
        let bookCands = (bookMode && !low) ? gambits.candidates(board, ctx.turn, bookMode, o.gambitName) : [];
        // The main search asks for only a few lines (book candidates / Human-Like / alternative moves), never 64: that keeps
        // the search deep. The Best / Mid / Worst boxes come from a separate short wide pass below.
        const multipv = Math.max(bookCands.length ? 12 : 0, human ? 8 : (low ? 1 : (o.avoidDraws ? 6 : 3)));
        let patMove = null;
        if (o.aggressive && !low) {                                                      // Aggressive + Human-Like: Patricia's attacking idea gets a bigger chance
            try {
                const pr = await runEngines(['pat'], rq({fen: ctx.fen, movetime: Math.round(T * (human ? 0.25 : 0.5)), multipv: 3}), trail);
                const pm = pr.res.lines.map(toCand).filter((c) => c.mate > 0).sort((x, y) => x.mate - y.mate)[0];
                if (pm) return done(pm.move, 'mate', 'Aggressive: forced mate in ' + pm.mate + (pm.mate === 1 ? ' move!' : ' moves!'), pr.res.lines[0], {engine: pr.engine});
                patMove = pr.res.best;
            } catch (e) {
                if (e && e.gameOver) throw e;
                trail.push('Aggressive mode: ' + errText(e));
            }
        }
        const got = await runEngines(['sf', 'pat', 'cloud'], rq({fen: ctx.fen, movetime: mainMs, multipv}), trail, sink);
        let lines = got.res.lines;
        let cands = lines.map(toCand);
        if (human && lines.length >= 3 && winPct(lineScore(lines[0])) >= 78 && ctx.meter.n >= 2 && ctx.meter.mean() > ACC.HIGH - 3) {
            try {                                                                      // clearly winning and too accurate so far: a wider list has room for a bigger (still safe) slip
                const wide = await runEngines(['sf', 'pat'], rq({fen: ctx.fen, movetime: Math.round(T * 0.22), multipv: Math.max(20, boxOn ? 64 : 0)}), trail, sink);
                if (wide.res.lines.length > lines.length) {
                    lines = wide.res.lines;
                    cands = lines.map(toCand);
                }
            } catch (e) {
                if (e && e.gameOver) throw e;
            }
        }
        // Smarter search: when the engine's top two moves are nearly equal (within 25 centipawns), search only those two moves
        // deeper and play the one that wins the deeper check. A shallow near-tie is where a weaker helper gets it wrong.
        let verified = false, drawNote = '';
        if (!human && lines.length >= 2 && !low && mainMs >= 80) {
            const topScore = lineScore(lines[0]), secondScore = lineScore(lines[1]);
            const gap = topScore - secondScore;
            if (lines[0].move && lines[1].move && gap >= 0 && gap <= 25 && topScore < MATE_SCORE - 50 && secondScore > -MATE_SCORE + 200) {
                try {
                    const vr = await runEngines(['sf'], rq({fen: ctx.fen, movetime: checkMs, multipv: 2, searchmoves: [lines[0].move, lines[1].move]}), trail);
                    const vl = (vr.res.lines || []).filter((l) => l && l.move && (l.cp !== null || l.mate !== null));
                    if (vl.length) {
                        const vb = vl.find((l) => l.move === vr.res.best) || vl[0];
                        if (vb && vb.move) {
                            const rest = lines.filter((l) => l.move !== vb.move);
                            lines = [vb].concat(rest);
                            cands = lines.map(toCand);
                            verified = true;
                        }
                    }
                } catch (e) {
                    if (e && e.gameOver) throw e;
                    trail.push('deeper check: ' + errText(e));
                }
            }
        }
        if (o.avoidDraws && !low && lines.length > 1) {                                   // not losing, and the best move repeats a position: play the best move that does not
            const rkey = (m) => applyUci(board, m).join('') + other(ctx.turn);
            const rep = (l) => (ctx.seen.get(rkey(l.move)) || 0) >= 1;
            const top = lineScore(lines[0]);
            if (rep(lines[0]) && top > -150) {
                const alt = lines.findIndex((l, i) => i > 0 && !rep(l) && lineScore(l) >= top - (top >= 150 ? 120 : 60));
                if (alt > 0) {
                    lines = [lines[alt]].concat(lines.filter((_, i) => i !== alt));
                    cands = lines.map(toCand);
                    drawNote = 'Draw avoided: it does not repeat the position';
                }
            }
        }
        if (boxOn) {
            // Best / Mid / Worst boxes: a short, wide pass over every legal move (it never slows the deep best-move search).
            try {
                const br = await runEngines(['sf', 'pat'], rq({fen: ctx.fen, movetime: boxMs, multipv: 64}), trail);
                if (br.res.lines && br.res.lines.length) sink.boxLines = br.res.lines;
            } catch (e) {
                if (e && e.gameOver) throw e;
            }
        }
        const mateC = cands.filter((c) => c.mate > 0).sort((a, b) => a.mate - b.mate)[0];
        if ((o.fastMate || o.aggressive) && mateC) {
            return done(mateC.move, 'mate', 'Fast checkmate: forced mate in ' + mateC.mate + (mateC.mate === 1 ? ' move!' : ' moves!'), lines[cands.indexOf(mateC)], {engine: got.engine});
        }
        if (o.safeMode && !mateC) {                                                      // Safe-Move mode: when ahead, lowest risk, never a trick
            const sp = safePick(lines, bookCands);
            if (sp) return done(sp.move, 'best', sp.note, sp.line, {engine: got.engine});
        }
        if (bookCands.length && !mateC) {                                                  // a trap or a gambit from the book, when the live engine agrees it is safe
            const bk = gambitChoice(board, ctx.turn, bookMode, lines, rnd, o.gambitName);
            if (bk) {
                const same = lines[0] && lines[0].move === bk.move;                  // the book move is also the engine's first choice: nothing risky about it
                const what = same ? 'Book move' : (bk.kind === 't' ? 'Trap' : 'Gambit');
                return done(bk.move, 'gambit', what + ': ' + bk.name + (same ? ' (also the best move)' : bk.kind === 't' ? ' (a sound move that sets a trap)' : ' (a pawn or a little more for fast play; the engine checked it)'),
                    bk.line, {engine: got.engine, book: bk.name});
            }
        }
        if (human) {
            const boost = o.aggressive ? (m) => (m === patMove ? 2.2 : 1) * (givesCheck(board, m) ? 1.3 : 1) : null;
            const p = humanPick(board, cands, elo, ctx.meter, rnd, boost);
            const l = lines[p.index] || lines[0];
            return done(l.move, p.index === 0 ? 'best' : 'human',
                (o.aggressive ? 'Aggressive + ' : '') + 'Human-Like' + (elo ? ' (rating ' + elo + ')' : '') + ': ' + (p.index === 0 ? 'the best move this time' : 'a small slip that does not cost the game'),
                l, {engine: got.engine + (patMove ? ' + ' + PAT_NAME : ''), accuracy: p.accuracy});
        }
        const pick = 0;
        let note = 'The best move';
        if (drawNote) note = drawNote;
        if (low && o.human) note = 'Low clock: the best move, as fast as possible';
        if (verified) note += ' (the top two moves were checked deeper)';
        return done(lines[pick].move, 'best', note, lines[pick], {engine: got.engine});
    }


    // ====================================================================== move classification (used by the opponent profile)
    const REVIEW_CLASSES = ['brilliant', 'great', 'tricky', 'best', 'excellent', 'good', 'book', 'inaccuracy', 'mistake', 'miss', 'blunder'];
    const REVIEW_LABELS = {brilliant: 'Brilliant', great: 'Great', tricky: 'Tricky', best: 'Best', excellent: 'Excellent', good: 'Good', book: 'Book', inaccuracy: 'Inaccuracy', mistake: 'Mistake', miss: 'Miss', blunder: 'Blunder'};
    const MOVE_COLORS = {best: '#1d9bf0', mid: '#eab308', worst: '#f2575c'};

    function classifyMove(i) {
        const loss = Math.max(0, i.winBefore - i.winAfter);
        if (i.playedIsBest || loss <= 2) {
            if (i.sacrifice && i.winAfter >= 50 && i.winBefore < 90) return 'brilliant';
            if (i.secondWin !== null && i.secondWin !== undefined && i.winBefore - i.secondWin >= 10 && i.winBefore < 97) return 'great';
            if (i.playedIsBest || loss <= 0.5) return 'best';
            if (i.missedMate && i.winAfter >= 50) return 'miss';
            if (i.afterSpread !== null && i.afterSpread !== undefined && i.afterSpread >= 12 && loss <= 6 && i.winAfter >= 35) return 'tricky';
            return 'excellent';
        }
        if (i.missedMate && loss <= 10 && i.winAfter >= 50) return 'miss';
        if (i.afterSpread !== null && i.afterSpread !== undefined && i.afterSpread >= 12 && loss <= 6 && i.winAfter >= 35) return 'tricky';
        if (i.missedPunish && loss > 5 && i.winAfter >= 30) return 'miss';
        if (loss <= 5) return 'good';
        if (loss <= 10) return 'inaccuracy';
        if (loss <= 20) return 'mistake';
        return 'blunder';
    }

    // ====================================================================== exact Auto move timing and small helpers
    /**
     * How long the Auto move still has to wait. The delay the person chose is the exact time from the moment the new position
     * appeared on the board (so it includes the search and the board check, never more): no random or Human-Like extra wait.
     */
    function autoWaitMs(delayMs, elapsedMs) {
        const d = Math.max(0, Number(delayMs) || 0);
        const e = Math.max(0, Number(elapsedMs) || 0);
        return Math.max(0, Math.round(d - e));
    }
    /** The engine search budget that fits inside the chosen Auto move delay (0 = no cap). */
    function autoThinkBudget(delayMs, elapsedMs) {
        const d = Number(delayMs) || 0;
        if (!(d > 0)) return 0;
        return Math.max(60, Math.round(d - Math.max(0, Number(elapsedMs) || 0)) - 30);
    }
    const CORE = {START_BOARD, idx, fileOf, rankOf, sqName, sqFromName, colorOf, other, sameBoard, kingAttacked, moverOf, moverFromLast, boardIsSane,
        PositionTracker, inferMove, materialOf, boardToFen, parseClockText, parseRatingText, variantFromText, variantFromBoard, classifyResultText, parseUci, describeMove, evalText, parseInfo, applyUci, naturalness,
        winPct, moveAccuracy, lossCap, safeLimits, thinkTime, blurOf, sigmaOf, humanPick, strengthPick, Meter, lineScore, ACC, MATE_SCORE,
        humanEloFor, effectiveElo, parseAutoDelay, autoDelayText, autoDelayModel, autoWaitMs, autoThinkBudget, detectDevice, detectSiteKind,
        pieceCount, boardFromFen, tablebaseText, tablebaseLookup, attacksSquare, attackersOf, pinnedToKing, dangerTags, safePick,
        shortMove, topReplies, openingLineText, opponentProfile, smartClockMs, smartDelayMs, superHumanPick, exchangeGain, sacrificeOf, grabMove, childFen, trickOdds, learnTrick, evalBarModel, 
        runAdapters, SITE_ADAPTERS, readChessCom, readLichess, readGeneric, readBoard, coachNote, pvLineText, openingEco,
        gambits, gambitChoice, GAMBIT_DATA, classifyMove, REVIEW_CLASSES, REVIEW_LABELS, MOVE_COLORS, pieceFromText, makePatricia, UciEngine, decide, Engines, givesCheck, setSettings: (o) => Object.assign(settings, o), settings};

    if (typeof module !== 'undefined' && module.exports) {           // Node tests
        module.exports = CORE;
        return;
    }
    if (window.__chessHelperRunning) return;
    window.__chessHelperRunning = true;
    // ====================================================================== the overlay on the board (three moves, labels, eval bar, danger)
    const SVGNS = 'http://www.w3.org/2000/svg';
    const svgEl = (name, attrs, parent) => {
        const e = document.createElementNS(SVGNS, name);
        for (const k of Object.keys(attrs || {})) e.setAttribute(k, attrs[k]);
        if (parent) parent.appendChild(e);
        return e;
    };

    // ====================================================================== the look of the helper: font, icons, colours (the same in app-start/*.html and in the apps)
    const FONT_B64 = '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';                                      // Geist (SIL Open Font License, licenses/Geist-OFL.txt), latin, weights 100-900
    const FONT_NAME = 'CHH Geist';                                    // its own name, so a page that uses Geist is not touched
    try {                                                             // from bytes: a page's font rules (CSP) do not apply to it
        const face = new FontFace(FONT_NAME, Uint8Array.from(atob(FONT_B64), (c) => c.charCodeAt(0)).buffer, {weight: '100 900'});
        document.fonts.add(face);
        face.load().catch(() => {});
    } catch (e) { /* the system font is used */ }

    const ring = (x, y, r) => 'M' + (x - r) + ' ' + y + 'a' + r + ' ' + r + ' 0 1 0 ' + 2 * r + ' 0a' + r + ' ' + r + ' 0 1 0 ' + -2 * r + ' 0z';
    /** 18 x 18 line icons, stroke 1.6 with round ends: 'lines|solid parts'. */
    const ICONS = {
        power: 'M9 3v5.4M5.7 5.2a5.1 5.1 0 1 0 6.6 0',
        engine: 'M6.3 4.5h5.4a1.8 1.8 0 0 1 1.8 1.8v5.4a1.8 1.8 0 0 1-1.8 1.8H6.3a1.8 1.8 0 0 1-1.8-1.8V6.3a1.8 1.8 0 0 1 1.8-1.8zM7 2.4v2.1M11 2.4v2.1M7 13.5v2.1M11 13.5v2.1M2.4 7h2.1M2.4 11h2.1M13.5 7h2.1M13.5 11h2.1',
        think: ring(9, 9, 6) + 'M9 5.8V9l2.2 1.5',
        rating: 'M4.4 13.8v-3.2M9 13.8V7.4M13.6 13.8V4.2',
        mate: 'M3.4 6l2.9 2.7L9 4.2l2.7 4.5L14.6 6l-1.2 7.6H4.6z',
        draws: 'M4 7h10M4 11h10M11.8 4.2l-5.6 9.6',
        human: ring(9, 6.2, 2.7) + 'M3.9 14.6c.6-2.7 2.5-4.1 5.1-4.1s4.5 1.4 5.1 4.1',
        superhuman: 'M10 2.8L4.8 10.2h3.9L8 15.2l5.2-7.4H9.3z',
        brilliant: 'M7.6 4.2c.5 3.2 1.9 4.7 5 5.3-3.1.6-4.5 2.1-5 5.3-.5-3.2-1.9-4.7-5-5.3 3.1-.6 4.5-2.1 5-5.3zM13.7 2.9v3M12.2 4.4h3',
        tricky: 'M11.8 5.2v5.4a3.4 3.4 0 0 1-6.8 0V8.4l2.1 1.9' + ring(11.8, 3.9, 1.3),
        gambit: 'M5 15.2V3.2M5 3.9h8l-1.8 2.8L13 9.5H5',
        openingpick: 'M4.2 5h9.6M4.2 9h9.6M4.2 13h5.6',
        safemove: 'M9 2.8l5 1.9v3.9c0 3.1-2 5.4-5 6.6-3-1.2-5-3.5-5-6.6V4.7zM6.8 9l1.6 1.6 2.9-3.2',
        side: ring(9, 9, 5.8) + '|M9 3.2a5.8 5.8 0 0 1 0 11.6z',
        both: 'M5.6 4v9.6M3.4 11.4l2.2 2.2 2.2-2.2M12.4 14V4.4M10.2 6.6l2.2-2.2 2.2 2.2',
        auto: 'M4.6 4.2l9.2 3.6-3.9 1.7-1.7 3.9z',
        delay: ring(9, 10.2, 5) + 'M9 7.6v2.6M7.2 2.8h3.6',
        smartclock: 'M5.2 3.2h7.6M5.2 14.8h7.6M6.3 3.2v1.9L9 9l2.7-3.9V3.2M6.3 14.8v-1.9L9 9l2.7 3.9v1.9',
        three: 'M9 3.4l5.8 2.9L9 9.2 3.2 6.3zM3.2 9.2L9 12.1l5.8-2.9M3.2 12.1L9 15l5.8-2.9',
        block: 'M6 8h6a1.8 1.8 0 0 1 1.8 1.8v2.8a1.8 1.8 0 0 1-1.8 1.8H6a1.8 1.8 0 0 1-1.8-1.8V9.8A1.8 1.8 0 0 1 6 8zM6.3 8V6.2a2.7 2.7 0 0 1 5.4 0V8',
        line: ring(4.7, 13, 1.5) + ring(13.3, 5, 1.5) + 'M6.2 13h4.1a2 2 0 0 0 0-4H7.7a2 2 0 0 1 0-4h4.1',
        danger: 'M9 3.4l6 10.6H3zM9 7.4v2.9|' + ring(9, 12.1, .5),
        opening: 'M9 5.2C7.6 4 5.6 3.7 3.4 3.9v9.4c2.2-.2 4.2.1 5.6 1.3 1.4-1.2 3.4-1.5 5.6-1.3V3.9C12.4 3.7 10.4 4 9 5.2zM9 5.2v9.4',
        openingplus: 'M3.6 9h3.2c2.4 0 2.2-4 4.6-4h3M6.8 9c2.4 0 2.2 4 4.6 4h3M12.7 3.2L14.5 5l-1.8 1.8M12.7 11.2l1.8 1.8-1.8 1.8',
        arrows: 'M2.8 9s2.3-4.2 6.2-4.2S15.2 9 15.2 9s-2.3 4.2-6.2 4.2S2.8 9 2.8 9zM4 14.4L14 3.6',
        sound: 'M3.8 7.2h2.4l3.2-2.8v9.2l-3.2-2.8H3.8zM11.9 7a2.8 2.8 0 0 1 0 4M13.7 5.1a5.5 5.5 0 0 1 0 7.8',
        device: 'M5.4 4h7.2A1.4 1.4 0 0 1 14 5.4V11H4V5.4A1.4 1.4 0 0 1 5.4 4zM2.8 13.8h12.4',
        hidedebug: 'M5 3.8h8a2 2 0 0 1 2 2v6.4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5.8a2 2 0 0 1 2-2zM5.9 7l2 2-2 2M9.7 11h2.5',
        howto: ring(9, 9, 6.2) + 'M7.2 7.3a1.8 1.8 0 1 1 2.7 1.6c-.6.3-.9.6-.9 1.1|' + ring(9, 12.3, .5),
        gear: 'M3.4 6h5.9M12.9 6h1.7M3.4 12h1.7M8.7 12h5.9' + ring(11.1, 6, 1.8) + ring(6.9, 12, 1.8),
        fold: 'M5 7.2L9 11.2l4-4',
        close: 'M5 5l8 8M13 5l-8 8',
        go: 'M7.2 4.8L11.4 9l-4.2 4.2',
        check: 'M4.2 9.4l3.2 3.2 6.4-7',
        light: 'M14.3 9h1.2M12.75 12.75l.85.85M9 14.3v1.2M5.25 12.75l-.85.85M3.7 9H2.5M5.25 5.25l-.85-.85M9 3.7V2.5M12.75 5.25l.85-.85|' + ring(9, 9, 2.8),
        dark: '|M14.4 10.6A5.8 5.8 0 0 1 7.4 3.6a5.8 5.8 0 1 0 7 7z',
        white: ring(9, 9, 4.6),
        black: '|' + ring(9, 9, 4.6)
    };
    ICONS.system = ICONS.side;
    const MARK = 'M7 1h1v1h-1zM10 1h1v1h-1zM6 2h2v1h-2zM9 2h2v1h-2zM5 3h7v1h-7zM4 4h9v1h-9zM3 5h3v1h-3zM7 5h6v1h-6zM2 6h12v1h-12zM1 7h13v1h-13zM1 8h6v1h-6zM8 8h6v1h-6zM1 9h4v1h-4zM7 9h7v1h-7zM6 10h8v1h-8zM5 11h8v1h-8zM4 12h9v1h-9zM3 14h11v1h-11zM3 15h11v1h-11z';                                          // the pixel knight, 16 x 16
    const icon = (name, size) => {
        const s = svgEl('svg', {viewBox: '0 0 18 18', width: size || 15, height: size || 15, fill: 'none', stroke: 'currentColor', 'stroke-width': 1.6, 'stroke-linecap': 'round', 'stroke-linejoin': 'round', 'aria-hidden': 'true'});
        const [lines, solid] = ICONS[name].split('|');
        if (lines) svgEl('path', {d: lines}, s);
        if (solid) svgEl('path', {d: solid, fill: 'currentColor', 'stroke-width': 1}, s);
        return s;
    };


    const overlay = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147483000;';
        const svg = svgEl('svg', {viewBox: '0 0 8 8'});
        svg.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:100%;overflow:visible;pointer-events:none;';
        host.appendChild(svg);
        let state = null;                                  // {el, flipped, moves: [{from, to, kind, label, sub}]}
        let lastRect = null;
        const bar = document.createElement('div');
        bar.setAttribute('data-evalbar', '1');
        bar.style.cssText = 'position:fixed;width:14px;border-radius:7px;overflow:hidden;background:#1a1a1a;box-shadow:0 0 0 1px rgba(127,127,127,.35),0 4px 8px -2px rgba(0,0,0,.2);z-index:2147483000;pointer-events:none;display:none;box-sizing:border-box';
        const barFill = document.createElement('div');
        barFill.style.cssText = 'position:absolute;left:0;right:0;bottom:0;background:#fbfbfb;height:50%;transition:height .4s cubic-bezier(.23,1,.32,1)';
        const barLabel = document.createElement('div');
        barLabel.style.cssText = 'position:absolute;left:0;right:0;bottom:4px;text-align:center;font:600 7px/1 "' + FONT_NAME + '",system-ui,Arial,sans-serif;letter-spacing:-.03em;color:#171717';
        bar.appendChild(barFill);
        bar.appendChild(barLabel);
        const dangerEl = document.createElement('div');
        dangerEl.setAttribute('data-danger', '1');
        dangerEl.style.cssText = 'position:fixed;background:radial-gradient(circle at 14px 50%,#f2575c 3.5px,transparent 4px) #262626;color:#f2f2f2;font:500 12.5px/1.3 "' + FONT_NAME + '",system-ui,Arial,sans-serif;padding:5px 11px 5px 25px;border-radius:10px;z-index:2147483001;pointer-events:none;display:none;box-shadow:0 0 0 1px rgba(255,255,255,.08),0 8px 20px -6px rgba(0,0,0,.45)';
        dangerEl.textContent = 'Danger';
        const cell = (i, flipped) => {
            const f = fileOf(i), r = rankOf(i);
            return [flipped ? 7 - f : f, flipped ? r : 7 - r];
        };
        const ORDER = ['worst', 'mid', 'best'];             // the best move is drawn last, on top
        function drawMove(m, stacked) {
            const col = MOVE_COLORS[m.kind] || MOVE_COLORS.best;
            const main = m.kind === 'best';
            const [fx, fy] = cell(m.from, state.flipped), [tx, ty] = cell(m.to, state.flipped);
            for (const [x, y] of [[fx, fy], [tx, ty]]) {
                svgEl('rect', {x: x + 0.04, y: y + 0.04, width: 0.92, height: 0.92, fill: col, 'fill-opacity': main ? 0.24 : 0.16, stroke: col, 'stroke-width': main ? 0.055 : 0.04, rx: 0.17, 'data-box': m.kind}, svg);
            }
            const x1 = fx + 0.5, y1 = fy + 0.5, x2 = tx + 0.5, y2 = ty + 0.5;
            const len = Math.hypot(x2 - x1, y2 - y1) || 1;
            const ux = (x2 - x1) / len, uy = (y2 - y1) / len;
            const head = main ? 0.2 : 0.17, back = main ? 0.36 : 0.32;
            const ex = x2 - ux * back, ey = y2 - uy * back;
            svgEl('line', {x1: x1 + ux * 0.28, y1: y1 + uy * 0.28, x2: ex, y2: ey, stroke: col, 'stroke-width': main ? 0.13 : 0.1, 'stroke-linecap': 'round', opacity: main ? 0.95 : 0.85, 'data-line': m.kind}, svg);
            const px = -uy, py = ux;
            svgEl('polygon', {points: [x2 - ux * 0.08, y2 - uy * 0.08, ex + px * head, ey + py * head, ex - px * head, ey - py * head].join(','), fill: col, stroke: col, 'stroke-width': 0.1, 'stroke-linejoin': 'round', opacity: main ? 0.95 : 0.85, 'data-arrow': m.kind}, svg);
            if (m.label) {                                  // the label: a dark box on top of the destination square, big enough to read
                const under = uy > 0.3 && !m.sub && state.moves.filter((o) => o.to === m.to && o.label).length === 1;      // the arrow comes from above: its tip would be under the label
                const py0 = under ? ty + 0.67 : Math.min(Math.max(ty + 0.02 + stacked * 0.44, 0.02), 7.52);
                const g = svgEl('g', {'data-pill': m.kind}, svg);
                svgEl('rect', {x: tx + 0.1, y: py0 + 0.02, width: 0.8, height: m.sub ? 0.42 : 0.29, rx: 0.11, fill: '#1a1a1a', stroke: '#fff', 'stroke-opacity': 0.16, 'stroke-width': 0.016}, g);
                svgEl('circle', {cx: tx + 0.225, cy: py0 + 0.165, r: 0.045, fill: col}, g);
                const t1 = svgEl('text', {x: tx + 0.57, y: py0 + 0.24, 'text-anchor': 'middle', 'font-size': 0.21, 'font-weight': 600, 'font-family': '"' + FONT_NAME + '",system-ui,Arial,sans-serif', fill: '#f2f2f2'}, g);
                t1.textContent = m.label;
                if (m.sub) {
                    const t2 = svgEl('text', {x: tx + 0.5, y: py0 + 0.38, 'text-anchor': 'middle', 'font-size': 0.115, 'font-weight': 500, 'font-family': '"' + FONT_NAME + '",system-ui,Arial,sans-serif', fill: '#a3a3a3'}, g);
                    t2.textContent = m.sub;
                }
            }
        }
        function draw() {
            while (svg.firstChild) svg.removeChild(svg.firstChild);
            if (!state) return;
            const seenTo = {};
            for (const k of ORDER) {
                for (const m of state.moves) {
                    if (m.kind !== k) continue;
                    const n = seenTo[m.to] || 0;
                    seenTo[m.to] = n + 1;
                    drawMove(m, n);
                }
            }
        }
        function place() {
            if (!state || !state.el.isConnected) {
                host.style.width = host.style.height = '0';
                if (!lastRect) { bar.style.display = 'none'; dangerEl.style.display = 'none'; }
                else positionExtras(lastRect);
                return;
            }
            const r = state.el.getBoundingClientRect();
            lastRect = {left: r.left, top: r.top, width: r.width, height: r.height};
            host.style.left = r.left + 'px';
            host.style.top = r.top + 'px';
            host.style.width = r.width + 'px';
            host.style.height = r.height + 'px';
            positionExtras(lastRect);
        }
        function positionExtras(r) {
            bar.style.left = Math.max(2, r.left - 22) + 'px';
            bar.style.top = r.top + 'px';
            bar.style.height = r.height + 'px';
            dangerEl.style.left = r.left + 'px';
            dangerEl.style.top = Math.max(0, r.top - 34) + 'px';
        }
        let raf = 0;
        function loop() {
            place();
            raf = state ? requestAnimationFrame(loop) : 0;
        }
        const start = () => {
            if (!host.isConnected) document.documentElement.appendChild(host);
            if (!bar.isConnected) document.documentElement.appendChild(bar);
            if (!dangerEl.isConnected) document.documentElement.appendChild(dangerEl);
            draw();
            place();
            if (!raf) raf = requestAnimationFrame(loop);
        };
        return {
            host,
            /** @param moves [{from, to, kind: 'best'|'mid'|'worst', label, sub}] */
            show(el, flipped, moves) {
                if (window.__chApp) window.__chApp.marks(moves || []);
                state = {el, flipped, moves: moves || []};
                start();
                if (svg.animate && !(window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches)) svg.animate([{opacity: 0, filter: 'blur(3px)'}, {opacity: 1, filter: 'blur(0)'}], {duration: 200, easing: 'cubic-bezier(.23,1,.32,1)'});
            },
            clear() {
                state = null;
                draw();
                dangerEl.style.display = 'none';
                place();
                if (window.__chApp) window.__chApp.marks([]);
            },
            /** Hides the live eval bar (when the Eval bar switch is turned off). */
            hideEvalBar() { bar.style.display = 'none'; },
            /** Red "Danger" tag above the board (text from dangerTags().text). */
            setDanger(text) {
                if (!text) { dangerEl.style.display = 'none'; return; }
                if (!dangerEl.isConnected) document.documentElement.appendChild(dangerEl);
                dangerEl.textContent = text.length > 70 ? text.slice(0, 67) + '…' : text;
                dangerEl.style.display = 'block';
                if (lastRect) positionExtras(lastRect);
            },
            /** Live eval bar beside the board with a mate counter label. */
            setEvalBar(model) {
                if (!model) { bar.style.display = 'none'; return; }
                if (!bar.isConnected) document.documentElement.appendChild(bar);
                barFill.style.height = Math.max(0, Math.min(100, model.whitePct)) + '%';
                if (model.flipped) { barFill.style.bottom = 'auto'; barFill.style.top = '0'; }
                else { barFill.style.top = 'auto'; barFill.style.bottom = '0'; }
                barLabel.textContent = model.label || '';
                bar.title = 'Evaluation (White +)';
                const whiteBottom = !model.flipped, inWhite = (model.whitePct >= 50) === whiteBottom;
                barLabel.style.color = inWhite ? '#171717' : '#f2f2f2';
                barLabel.style.bottom = inWhite ? '4px' : 'auto';
                barLabel.style.top = inWhite ? 'auto' : '4px';
                bar.style.display = 'block';
                if (lastRect) positionExtras(lastRect);
            },
            evalBarShown: () => bar.style.display === 'block',
            dangerShown: () => dangerEl.style.display === 'block',
            shown: () => !!state && state.moves.length > 0
        };
    })();

    // ====================================================================== Auto move: plays the suggested move on the page by itself (opt-in, remembered across pages)
    // It works on every page where the helper finds a board (no page restriction). The website is detected first (chess.com,
    // lichess.org or another chess site) because each site handles input differently:
    //   - chess.com: the board's own game object (wc-chess-board.game.move) first; then the board's pointerdown/pointerup at the
    //     square centres (the way the site itself reads a click); then mouse / pointer / touch events.
    //   - lichess.org: the board (Chessground) refuses every event a script makes (its input starts with "if (!e.isTrusted) return"),
    //     so the move goes through the page's own connection first (the WebSocket JSON message {"t":"move","d":{"u":...}} that the
    //     page itself sends), then through a socket object on the page, then clicks as a last try.
    //   - other sites: mouse click, board click, drag, touch tap, with full pointer / mouse / touch event sequences.
    // After every try it looks at the board again and only counts the move as played when the board really changed. One move is
    // never sent twice.
    const automove = (() => {
        const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
        /** The pauses inside one move (between the two clicks, the polls that check the board) are short on chess.com and lichess, whatever the Auto move
         *  delay is (the delay is the exact time before the move; nothing is added on top), so a move is just as fast on both. Other websites keep the
         *  normal pauses with 0.5 s or more and shrink them with a shorter delay. */
        const nap = (ms) => sleep(Math.max(4, Math.round(ms * (siteKind() === 'other' ? Math.max(0.04, Math.min(1, autoDelayNow() / 500)) : 0.1))));
        const T0 = Date.now();
        const logLines = [];
        /** One line of the Auto move log (shown in the helper window when "Hide debug" is off, and in the browser console as "debug"). */
        const alog = (m) => {
            logLines.push(((Date.now() - T0) / 1000).toFixed(1) + 's ' + m);
            if (logLines.length > 60) logLines.shift();
            try { console.debug('[Chess Helper] auto move: ' + m); } catch (e) { /* no console */ }
        };
        let busy = false;
        let lastTry = {key: '', t: 0};

        function opponentFacts() {
            let top = null;
            try {
                top = document.querySelector('.ruser-top, .player-component.player-top, #board-layout-player-top, [class*="player-top" i], .board-layout-top, [data-player="top"]');
            } catch (e) { top = null; }
            if (!top) return null;
            const text = (top.textContent || '').replace(/\s+/g, ' ').trim().slice(0, 120);
            const ut = top.querySelector('.utitle, [class*="title" i]');
            return {
                name: text, botWord: /\b(bots?|engine|computer|stockfish|komputer|lawan bot|level\s*\d+)\b/i.test(text),
                profileLink: !!top.querySelector('a[href*="/@/"], a[href*="/member/"]'),
                botTitle: !!(ut && /^bot$/i.test((ut.textContent || '').trim()))
            };
        }
        function policy() {
            return {ok: true, kind: 'any', why: 'allowed on every page'};
        }

        // ---- capture the page's WebSocket objects (document-start): Lichess moves are sent as JSON on its own socket.
        // It is the page's real WebSocket (wrapped transparently: prototype and statics are kept), so everything else works as before.
        const WS_HOOK = (() => {
            try {
                const W = unsafeWin();
                if (!W || W.__chhWsHook) return W ? W.__chhWsHook : null;
                const Orig = W.WebSocket;
                if (!Orig) return null;
                const list = [];
                const Patched = function (url, protocols) {
                    const ws = protocols === undefined ? new Orig(url) : new Orig(url, protocols);
                    list.push({ws, url: String(url || (ws && ws.url) || '')});
                    if (list.length > 24) list.shift();
                    return ws;
                };
                Patched.prototype = Orig.prototype;
                for (const k of ['CONNECTING', 'OPEN', 'CLOSING', 'CLOSED']) { try { Patched[k] = Orig[k]; } catch (e) { /* static */ } }
                W.WebSocket = Patched;
                const hook = {list, orig: Orig};
                W.__chhWsHook = hook;
                return hook;
            } catch (e) { return null; }
        })();
        const wsHook = () => {
            try { const W = unsafeWin(); return (W && W.__chhWsHook) || WS_HOOK; } catch (e) { return WS_HOOK; }
        };

        // ---- where the squares are on the screen
        const squareCentre = (rd, idx) => {
            const rect = rd.el.getBoundingClientRect();
            const f = fileOf(idx), r = rankOf(idx);
            const col = rd.flipped ? 7 - f : f, row = rd.flipped ? r : 7 - r;
            return {x: rect.left + (col + 0.5) * rect.width / 8, y: rect.top + (row + 0.5) * rect.height / 8};
        };
        /** A board that is partly outside the window cannot be clicked: scroll it into view first. */
        async function ensureVisible(rd) {
            const r = rd.el.getBoundingClientRect();
            const vw = window.innerWidth || document.documentElement.clientWidth, vh = window.innerHeight || document.documentElement.clientHeight;
            if (r.top >= 0 && r.left >= 0 && r.bottom <= vh && r.right <= vw) return;
            alog('the board is partly outside the window: scrolling it into view');
            try { rd.el.scrollIntoView({block: 'center', inline: 'center'}); } catch (e) { alog('scroll failed: ' + errText(e)); }
            await sleep(200);
        }

        /** The element a finger would hit at this point, looking through the helper window. null when nothing else is there. A "blocker" layer of this script is looked through. */
        function targetAt(x, y, avoid) {
            let list;
            try { list = document.elementsFromPoint(x, y); } catch (e) { list = []; }
            for (const e of list) {
                if (e.hasAttribute && e.hasAttribute('data-chh-block')) continue;
                if (avoid && (e === avoid || avoid.contains(e))) continue;                 // our own window is on top: the events go straight to the square below it
                return e;
            }
            return null;
        }

        // ---- the events a real mouse / finger makes: pointer + mouse (+ touch), with every field a board may look at
        function mouseInit(x, y, buttons, extra) {
            return Object.assign({bubbles: true, cancelable: true, composed: true, view: window, clientX: x, clientY: y, screenX: x, screenY: y,
                pageX: x + (window.scrollX || 0), pageY: y + (window.scrollY || 0), button: 0, buttons}, extra || {});
        }
        function addOffsets(ev, target, x, y) {
            try {
                const r = target && target.getBoundingClientRect ? target.getBoundingClientRect() : null;
                const ox = r ? x - r.left : x, oy = r ? y - r.top : y;
                if (Object.defineProperty) { Object.defineProperty(ev, 'offsetX', {value: ox}); Object.defineProperty(ev, 'offsetY', {value: oy}); }
            } catch (e) { /* offsets are a bonus */ }
        }
        function fireMouse(target, type, x, y, buttons) {
            const ev = new MouseEvent(type, mouseInit(x, y, buttons, type === 'click' || type === 'dblclick' ? {detail: 1} : {}));
            addOffsets(ev, target, x, y);
            target.dispatchEvent(ev);
        }
        function firePointer(target, type, x, y, buttons, ptype) {
            if (typeof PointerEvent !== 'function') return;
            const ev = new PointerEvent(type, mouseInit(x, y, buttons, {pointerId: 1, pointerType: ptype || 'mouse', isPrimary: true, width: 1, height: 1,
                pressure: buttons ? 0.5 : 0, button: type === 'pointermove' ? -1 : 0}));
            addOffsets(ev, target, x, y);
            target.dispatchEvent(ev);
        }
        const hover = (t, x, y) => {
            firePointer(t, 'pointerover', x, y, 0); firePointer(t, 'pointerenter', x, y, 0);
            fireMouse(t, 'mouseover', x, y, 0); fireMouse(t, 'mouseenter', x, y, 0);
            firePointer(t, 'pointermove', x, y, 0); fireMouse(t, 'mousemove', x, y, 0);
        };
        const down = (t, x, y) => { firePointer(t, 'pointerdown', x, y, 1); fireMouse(t, 'mousedown', x, y, 1); };
        const up = (t, x, y) => {
            firePointer(t, 'pointerup', x, y, 0);
            fireMouse(t, 'mouseup', x, y, 0);
            // some boards listen on the document or the window instead of the square itself
            try { document.dispatchEvent(new PointerEvent('pointerup', mouseInit(x, y, 0, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
            document.dispatchEvent(new MouseEvent('mouseup', mouseInit(x, y, 0)));
        };
        const move = (t, x, y, buttons) => { firePointer(t, 'pointermove', x, y, buttons); fireMouse(t, 'mousemove', x, y, buttons); };

        async function clickOn(t, pt) {
            if (!t) return false;
            hover(t, pt.x, pt.y);
            down(t, pt.x, pt.y);
            await nap(40 + Math.random() * 40);
            up(t, pt.x, pt.y);
            fireMouse(t, 'click', pt.x, pt.y, 0);
            return true;
        }
        async function clickAt(pt, avoid) {
            return clickOn(targetAt(pt.x, pt.y, avoid), pt);
        }
        async function boardClickAt(pt, boardEl) {
            return clickOn(boardEl, pt);
        }

        async function dragAt(a, b, avoid, boardEl) {
            const t1 = boardEl ? boardEl : playerTarget(a, avoid, boardEl);
            if (!t1) return false;
            hover(t1, a.x, a.y);
            down(t1, a.x, a.y);
            await nap(60);
            const steps = 6;
            for (let i = 1; i <= steps; i++) {
                const x = a.x + (b.x - a.x) * i / steps, y = a.y + (b.y - a.y) * i / steps;
                const t = boardEl ? boardEl : (playerTarget({x, y}, avoid, boardEl) || t1);
                move(t, x, y, 1);
                try { document.dispatchEvent(new PointerEvent('pointermove', mouseInit(x, y, 1, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
                document.dispatchEvent(new MouseEvent('mousemove', mouseInit(x, y, 1)));        // pages that listen on the document (chessground)
                await nap(25);
            }
            const t2 = boardEl ? boardEl : (playerTarget(b, avoid, boardEl) || t1);
            up(t2, b.x, b.y);
            try { document.dispatchEvent(new PointerEvent('pointerup', mouseInit(b.x, b.y, 0, {pointerId: 1, pointerType: 'mouse', isPrimary: true}))); } catch (e) { /* no PointerEvent */ }
            document.dispatchEvent(new MouseEvent('mouseup', mouseInit(b.x, b.y, 0)));
            return true;
        }

        function touchPoint(t, x, y) {
            return new Touch({identifier: 7, target: t, clientX: x, clientY: y, pageX: x + window.scrollX, pageY: y + window.scrollY, screenX: x, screenY: y});
        }
        async function tapOn(t, pt) {
            if (!t || typeof Touch !== 'function' || typeof TouchEvent !== 'function') return false;
            const tp = touchPoint(t, pt.x, pt.y);
            const init = (touches, changed) => ({bubbles: true, cancelable: true, composed: true, view: window, touches, targetTouches: touches, changedTouches: changed});
            hover(t, pt.x, pt.y);
            t.dispatchEvent(new TouchEvent('touchstart', init([tp], [tp])));
            firePointer(t, 'pointerdown', pt.x, pt.y, 1, 'touch');
            await nap(50);
            t.dispatchEvent(new TouchEvent('touchend', init([], [tp])));
            try { document.dispatchEvent(new TouchEvent('touchend', init([], [tp]))); } catch (e) { /* no touch here */ }
            firePointer(t, 'pointerup', pt.x, pt.y, 0, 'touch');
            return true;
        }
        async function tapAt(pt, avoid) {
            return tapOn(targetAt(pt.x, pt.y, avoid), pt);
        }

        /** Like targetAt, but with a board element as the fallback when a square's own element is missing. */
        function playerTarget(pt, avoid, boardEl) {
            return targetAt(pt.x, pt.y, avoid) || boardEl || null;
        }

        // ---- site-specific ways to move a piece ---------------------------------------------------------------
        // chess.com: the board element is a web component with its own game object (game.move); when that is missing the site
        // reads pointerdown / pointerup on the board element at the square coordinates (the same events its own input handler uses).
        function chessComGame(rd) {
            const els = [];
            if (rd && rd.el) els.push(rd.el);
            try { for (const e of document.querySelectorAll('wc-chess-board, chess-board')) els.push(e); } catch (e) { /* no board element */ }
            for (const el0 of els) {
                let el = el0;
                for (let k = 0; k < 2 && el; k++) {
                    let g = null;
                    try { g = el.game; } catch (e) { g = null; }
                    if (g && typeof g.move === 'function') return {el, game: g};
                    try { el = el0.wrappedJSObject || null; } catch (e) { el = null; }
                    if (k === 0 && el === el0) el = null;
                }
            }
            return null;
        }
        function chessComApiMove(rd, from, to, promo) {
            const found = chessComGame(rd);
            if (!found) return false;
            const g = found.game;
            const uci = sqName(from) + sqName(to) + (promo || '');
            const obj = {from: sqName(from), to: sqName(to), animate: false, userGenerated: true};
            if (promo) obj.promotion = promo;
            const simple = /^\/(play\/computer|analysis)/.test(location.pathname || '');
            const tries = simple ? [() => g.move(uci), () => g.move(obj)] : [() => g.move(obj), () => g.move(uci)];
            for (const fn of tries) {
                try {
                    const r = fn();
                    if (r === false) continue;
                    alog('chess.com board API: game.move(' + (simple ? uci : 'from ' + obj.from + ' to ' + obj.to) + ')');
                    return true;
                } catch (e) { alog('chess.com board API threw: ' + errText(e)); }
            }
            return false;
        }
        /** chess.com's own input: pointerdown at the piece square, pointerup at the destination square, on the board element itself. */
        async function chessComPointerMove(el, a, b) {
            if (!el) return false;
            firePointer(el, 'pointerdown', a.x, a.y, 1, 'mouse');
            await nap(35 + Math.random() * 45);
            firePointer(el, 'pointerup', b.x, b.y, 0, 'mouse');
            return true;
        }

        // Lichess: the page's own connection. The socket message is the JSON the page itself sends for a move.
        const pageObjects = () => {
            const W = unsafeWin(), out = [];
            for (const k of ['site', 'lichess', 'lichessRound', 'round', 'chessground']) {
                try { if (W && W[k]) out.push(W[k]); } catch (e) { /* not readable */ }
            }
            return out;
        };
        let ackSeq = Math.floor(Math.random() * 400000) + 1000;
        function lichessRawSend(uci) {
            const cands = [];
            const hook = wsHook();
            if (hook && hook.list) for (const rec of hook.list.slice()) if (rec && rec.ws && rec.ws.readyState === 1) cands.push({ws: rec.ws, url: rec.url || rec.ws.url || ''});
            for (const o of pageObjects()) {
                try { if (o && o.socket && o.socket.ws && o.socket.ws.readyState === 1) cands.push({ws: o.socket.ws, url: o.socket.ws.url || ''}); } catch (e) { /* skip */ }
            }
            for (const c of cands) {
                if (!/lichess|\/socket\//i.test(c.url)) continue;
                try {
                    c.ws.send(JSON.stringify({t: 'move', d: {u: uci, a: ackSeq++}}));
                    alog('connection: move sent on the page WebSocket (' + c.url.replace(/^wss?:\/\//, '').split('?')[0] + ')');
                    return true;
                } catch (e) { alog('websocket send failed: ' + errText(e)); }
            }
            return false;
        }
        function lichessSocketSend(from, to, promo) {
            const uci = sqName(from) + sqName(to) + (promo || '');
            if (lichessRawSend(uci)) return true;
            for (const o of pageObjects()) {
                // a round controller with a move function of its own (it uses the page's own state and sign)
                try {
                    if (typeof o.pluginMove === 'function') { o.pluginMove(sqName(from), sqName(to), promo || undefined); alog('connection: sent through the page board controller'); return true; }
                    if (typeof o.sendMove === 'function') { o.sendMove(sqName(from), sqName(to), promo || undefined, {premove: false}); alog('connection: sent through the page controller'); return true; }
                } catch (e) { alog('page controller threw: ' + errText(e)); }
                // the page's socket object (site.socket.send in older Lichess pages and in stand-ins)
                try {
                    if (o && o.socket && typeof o.socket.send === 'function') {
                        const s = o.socket;
                        const sign = s._sign || (s.ackable && s.ackable._sign) || o._sign || '';
                        const opts = {ackable: true};
                        if (sign) opts.sign = sign;
                        s.send('move', {u: uci}, opts);
                        alog('connection: sent through the page socket' + (sign ? '' : ' (no sign known)'));
                        return true;
                    }
                } catch (e) { alog('page socket threw: ' + errText(e)); }
            }
            return false;
        }

        /** Looks for a visible promotion chooser and clicks the wanted piece. null = no chooser found. */
        async function choosePromotion(letter, avoid) {
            const want = letter.toLowerCase();
            const nodes = Array.from(document.querySelectorAll('[class*="promotion" i] *, [id*="promotion" i] *, [class*="promo" i] *'));
            for (const n of nodes) {
                const r = n.getBoundingClientRect();
                if (r.width < 16 || r.height < 16 || r.bottom < 0 || r.right < 0) continue;
                const txt = [n.className && n.className.baseVal === undefined ? n.className : '', n.getAttribute('data-role'), n.getAttribute('data-piece'), n.getAttribute('aria-label'), n.getAttribute('alt'), n.getAttribute('title')].filter(Boolean).join(' ');
                const pc = pieceFromText(txt);
                if (pc && pc.toLowerCase() === want) {
                    const pt = {x: r.left + r.width / 2, y: r.top + r.height / 2};
                    if (await clickAt(pt, avoid)) return true;
                }
            }
            return null;
        }

        const stringOf = (b) => b.join('');
        const readNow = () => {
            try { const r = readBoard(); return r ? stringOf(r.board) : null; } catch (e) { return null; }
        };
        /** The board as a string once it stands still (the page animates, a read in the middle of a move gives nothing). null = no stable read in time. */
        async function stableBoard(ms) {
            const t0 = Date.now();
            let last = null;
            while (Date.now() - t0 < ms) {
                const s = readNow();
                if (s !== null && s === last) return s;
                last = s;
                await nap(90);
            }
            return null;
        }
        /** Waits for the board to show the expected position, or any other new position (a computer opponent may answer at once). */
        async function waitChange(before, expected, ms) {
            const want = stringOf(expected);
            const t0 = Date.now();
            let other = null, otherCount = 0;
            while (Date.now() - t0 < ms) {
                await nap(100);
                const s = readNow();
                if (s === null) continue;
                if (s === want) return 'expected';
                if (s !== before) {
                    if (s === other) otherCount++; else { other = s; otherCount = 1; }
                    if (otherCount >= 3) return 'changed';
                } else {
                    other = null;
                    otherCount = 0;
                }
            }
            return null;
        }

        /**
         * Plays from -> to. Returns {ok, how} or {ok:false, reason}.
         * @param rd        the board as it is now
         * @param promo     'q' / 'r' / 'b' / 'n' or '' (no promotion)
         * @param expected  the board after the move
         * @param avoid     an element that must not be clicked (our own window)
         */
        async function play(rd, from, to, promo, expected, avoid) {
            const pol = policy();
            if (!pol.ok) {
                alog('refused: ' + pol.why);
                return {ok: false, refused: true, reason: pol.why};
            }
            if (busy) {
                alog('refused: a move is being played');
                return {ok: false, busy: true, reason: 'Auto move is busy with another move.'};
            }
            const before = stringOf(rd.board);
            const key = before + '|' + from + '|' + to;
            if (lastTry.key === key && Date.now() - lastTry.t < 5000) {
                alog('refused: the same move on the same position was just sent');
                return {ok: false, duplicate: true, reason: 'This move was just sent; it is not sent twice.'};
            }
            busy = true;
            lastTry = {key, t: Date.now()};
            try {
                return await playInner(rd, from, to, promo, expected, avoid, before);
            } catch (e) {
                alog('error: ' + errText(e));
                return {ok: false, reason: 'Auto move failed: ' + errText(e)};
            } finally {
                busy = false;
                lastTry.t = Date.now();
            }
        }

        async function playInner(rd, from, to, promo, expected, avoid, before) {
            if (rd.kind === 'app') {                        // app mode: the window taps the real app; only a changed board counts
                if (promo && promo !== 'q') return {ok: false, reason: 'Pick the ' + promo.toUpperCase() + ' promotion yourself: a tap can only choose the queen.'};
                for (let n = 0; n < 2; n++) {
                    window.__chApp.move(from, to, promo);
                    const res = await waitChange(before, expected, 3000);
                    if (res) return {ok: true, how: n ? 'tap, second try' : 'tap'};
                    alog('tap: the board did not change');
                }
                return {ok: false, reason: 'The app did not take the taps. Check that tapping is allowed and that this window is not covering the board.'};
            }
            await ensureVisible(rd);
            const site = siteKind();
            const a = squareCentre(rd, from), b = squareCentre(rd, to);
            alog('site: ' + site + ' (' + rd.kind + ' board)');
            alog('plan: ' + sqName(from) + sqName(to) + (promo || '') + ' on a ' + rd.kind + ' board, ' + (rd.flipped ? 'Black' : 'White') + ' at the bottom; centres (' + Math.round(a.x) + ',' + Math.round(a.y) + ') -> (' + Math.round(b.x) + ',' + Math.round(b.y) + ')');
            const ta = targetAt(a.x, a.y, avoid), tb = targetAt(b.x, b.y, avoid);
            if (!ta || !tb) {
                alog('the squares are covered: from=' + (ta ? ta.tagName : 'nothing') + ', to=' + (tb ? tb.tagName : 'nothing'));
                return {ok: false, reason: 'The helper window (or something else) covers the board. Drag the window away from the board.'};
            }
            alog('targets: from=' + ta.tagName.toLowerCase() + (ta.className && typeof ta.className === 'string' ? '.' + ta.className.split(/\s+/)[0] : '') + ', to=' + tb.tagName.toLowerCase());
            /** true when the board is no longer the one this move was made for (the opponent or the person moved) */
            const moved = async () => {
                const s = readNow();
                if (s !== null && s !== before) return true;
                if (s === null) {
                    const st = await stableBoard(1200);
                    return st !== null && st !== before;
                }
                return false;
            };
            const uci = sqName(from) + sqName(to) + (promo || '');

            // the ways to play the move, in the order that fits this website
            const clickTry = {name: 'click', run: async () => {
                if (!(await clickAt(a, avoid))) return false;
                await nap(120 + Math.random() * 120);
                if (await moved()) return 'moved';
                return clickAt(b, avoid);
            }};
            const boardClickTry = {name: 'board-click', run: async () => {
                if (!rd.el) return false;
                await boardClickAt(a, rd.el);
                await nap(120 + Math.random() * 120);
                if (await moved()) return 'moved';
                return boardClickAt(b, rd.el);
            }};
            const dragTry = {name: 'drag', run: async () => dragAt(a, b, avoid)};
            const boardDragTry = {name: 'board-drag', run: async () => dragAt(a, b, avoid, rd.el)};
            const tapTry = {name: 'tap', run: async () => {
                if (!(await tapAt(a, avoid))) return false;
                await nap(150);
                if (await moved()) return 'moved';
                return tapAt(b, avoid);
            }};
            const boardTapTry = {name: 'board-tap', run: async () => {
                if (!rd.el) return false;
                await tapOn(rd.el, a);
                await nap(150);
                if (await moved()) return 'moved';
                return tapOn(rd.el, b);
            }};
            const connectionTry = {name: 'connection', wait: 2500, run: async () => lichessSocketSend(from, to, promo)};
            const chessApiTry = {name: 'chess.com board API', wait: 3000, run: async () => chessComApiMove(rd, from, to, promo), noPromoClick: true};
            const chessPointerTry = {name: 'chess.com pointer', run: async () => chessComPointerMove(rd.el, a, b)};
            const boardPointerTry = {name: 'board-pointer', run: async () => chessComPointerMove(rd.el, a, b)};

            const mobile = deviceKind() === 'mobile';
            const attempts = [];
            if (site === 'lichess.org') {
                attempts.push(connectionTry, clickTry, dragTry, tapTry, boardPointerTry);
            } else if (site === 'chess.com') {
                attempts.push(chessApiTry, chessPointerTry, clickTry, boardClickTry);
                if (mobile) attempts.push(tapTry, dragTry, boardTapTry, boardDragTry);
                else attempts.push(dragTry, tapTry, boardDragTry, boardTapTry);
            } else {
                if (mobile) attempts.push(tapTry, boardTapTry, clickTry, boardClickTry, dragTry, boardDragTry);
                else attempts.push(clickTry, boardClickTry, dragTry, boardDragTry, tapTry, boardTapTry, boardPointerTry);
            }

            let first = true;
            for (const at of attempts) {
                const polNow = policy();
                if (!polNow.ok) {
                    alog('refused mid-move: ' + polNow.why);
                    return {ok: false, refused: true, reason: polNow.why};
                }
                const name = at.name;
                if (!first && (await moved())) {                                // a slow page: the board changed already, so no more clicks
                    alog('before "' + name + '": the board has changed already');
                    return {ok: true, how: 'the board changed'};
                }
                first = false;
                let sent = false;
                try {
                    sent = await at.run();
                } catch (e) {
                    alog(name + ' threw: ' + errText(e));
                    sent = false;
                }
                alog(name + ': ' + (sent === 'moved' ? 'the board changed while it was running' : sent ? 'sent' : 'could not be sent'));
                if (sent === 'moved') return {ok: true, how: 'the board changed'};
                if (!sent) continue;
                if (promo && !at.noPromoClick) {
                    await sleep(260);
                    const got = await choosePromotion(promo, avoid);
                    alog('promotion chooser: ' + (got === null ? 'not found' : 'clicked'));
                    if (got === null && promo !== 'q') return {ok: false, reason: 'The promotion piece could not be chosen on this page. Pick it yourself.'};
                }
                const res = await waitChange(before, expected, at.wait || 1600);
                alog(name + ': the board ' + (res === 'expected' ? 'shows the move' : res === 'changed' ? 'changed (the opponent may have answered)' : 'did not change'));
                if (res === 'expected') return {ok: true, how: name};
                if (res === 'changed') return {ok: true, how: name + ', the board changed'};
            }
            const last = await stableBoard(1500);                               // the very last look: a slow page may have played it
            if (last !== null && last !== before) {
                alog('final look: the board has changed');
                return {ok: true, how: 'the board changed'};
            }
            alog('failed: the board never changed');
            return {ok: false, reason: rd.kind === 'lichess'
                ? 'Lichess only accepts real mouse or finger input, so it ignored the clicks made by a script. Play the move yourself (the arrow shows it).'
                : 'The page did not accept the clicks (it may only accept real mouse or finger input). Play the move yourself (the arrow shows it).'};
        }

        return {play, squareCentre, targetAt, log: logLines, busy: () => busy, site: siteKind, policy};
    })();
    // ====================================================================== "Block other squares": nothing but the box squares can be touched
    const blocker = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147482990;';
        let st = null;                          // {el, flipped, allow: Set(square), mode: 1 on | 2 black, released, sig}
        let down = null;                        // a gesture that started on an allowed square: {sq, x, y, t, target, sent}
        let downTimer = 0;
        let raf = 0, lastRect = '';
        let onFree = () => {};
        // a finger or mouse button is down somewhere on the page (the page may change the board while a piece is carried: the helper must not react to that)
        const press = {down: false, since: 0, upAt: 0};

        const rect = () => st && st.el.isConnected ? st.el.getBoundingClientRect() : null;
        /** The square (0..63) under a screen point, or -1. */
        function squareAt(x, y) {
            const r = rect();
            if (!r || r.width <= 0 || x < r.left || x >= r.right || y < r.top || y >= r.bottom) return -1;
            const col = Math.min(7, Math.floor((x - r.left) / (r.width / 8))), row = Math.min(7, Math.floor((y - r.top) / (r.height / 8)));
            return idx(st.flipped ? 7 - col : col, st.flipped ? row : 7 - row);
        }
        function centreOf(sq) {
            const r = rect();
            const f = fileOf(sq), rk = rankOf(sq), col = st.flipped ? 7 - f : f, row = st.flipped ? rk : 7 - rk;
            return {x: r.left + (col + 0.5) * r.width / 8, y: r.top + (row + 0.5) * r.height / 8};
        }
        const blockedAt = (x, y) => {
            if (!st || st.released) return false;
            const sq = squareAt(x, y);
            return sq >= 0 && !st.allow.has(sq);
        };
        const pointOf = (e) => {
            const t = (e.changedTouches && e.changedTouches[0]) || (e.touches && e.touches[0]) || e;
            return {x: t.clientX, y: t.clientY};
        };

        function build() {
            host.textContent = '';
            if (!st) return;
            const col = st.mode === 2 ? 'rgba(0,0,0,0.97)' : 'rgba(26,26,26,0.6)';
            for (let sq = 0; sq < 64; sq++) {
                if (st.allow.has(sq)) continue;
                const f = fileOf(sq), rk = rankOf(sq), c = st.flipped ? 7 - f : f, row = st.flipped ? rk : 7 - rk;
                const d = document.createElement('div');
                d.setAttribute('data-chh-block', '1');
                d.style.cssText = 'position:absolute;pointer-events:auto;touch-action:none;cursor:not-allowed;left:' + c * 12.5 + '%;top:' + row * 12.5 + '%;width:12.5%;height:12.5%;background:' + col + ';';
                host.appendChild(d);
            }
        }
        function place() {
            const r = rect();
            if (!r) {
                host.style.width = host.style.height = '0';
                return;
            }
            const key = [r.left, r.top, r.width, r.height].join(',');
            if (key === lastRect) return;
            lastRect = key;
            host.style.left = r.left + 'px';
            host.style.top = r.top + 'px';
            host.style.width = r.width + 'px';
            host.style.height = r.height + 'px';
        }
        function loop() {
            place();
            raf = st ? requestAnimationFrame(loop) : 0;
        }

        // ---- the events: decided by where the pointer is, not by what the page's hit test says
        const stop = (e) => {
            if (e.cancelable) e.preventDefault();                       // (a touch that is already scrolling cannot be cancelled: the page is still not told about it)
            e.stopImmediatePropagation();
        };
        /** A copy of event `e` (of kind `type`) at another point. Returns null when the browser cannot build it. */
        function synth(e, type, c) {
            const base = {bubbles: true, cancelable: true, composed: true, view: window, clientX: c.x, clientY: c.y, screenX: c.x, screenY: c.y, button: e.button || 0};
            try {
                if (/^pointer/.test(type)) return new PointerEvent(type, Object.assign(base, {pointerId: e.pointerId || 1, pointerType: e.pointerType || 'mouse', isPrimary: e.isPrimary !== false, buttons: type === 'pointermove' ? 1 : 0}));
                if (/^mouse/.test(type)) return new MouseEvent(type, Object.assign(base, {buttons: type === 'mousemove' ? 1 : 0}));
                if (type === 'touchend' || type === 'touchmove' || type === 'touchcancel') {
                    const t0 = (e.changedTouches && e.changedTouches[0]) || (e.touches && e.touches[0]);
                    const tgt = (down && down.target) || (t0 && t0.target) || e.target;
                    const t = new Touch({identifier: t0 ? t0.identifier : 0, target: tgt, clientX: c.x, clientY: c.y, screenX: c.x, screenY: c.y, pageX: c.x + window.scrollX, pageY: c.y + window.scrollY});
                    return new TouchEvent(type, {bubbles: true, cancelable: true, composed: true, view: window, changedTouches: [t], touches: type === 'touchmove' ? [t] : [], targetTouches: type === 'touchmove' ? [t] : []});
                }
            } catch (err) { /* this kind of event cannot be built here */ }
            return null;
        }
        const innermost = (e) => {
            try {
                const path = e.composedPath && e.composedPath();
                if (path && path.length && path[0] && path[0].dispatchEvent) return path[0];
            } catch (err) { /* use the plain target */ }
            return e.target;
        };
        const DOWN_TYPES = {pointerdown: 1, mousedown: 1, touchstart: 1};
        const UP_TYPES = {pointerup: 1, mouseup: 1, touchend: 1, pointercancel: 1, touchcancel: 1};
        function onDown(e) {
            if (e.__chh || !DOWN_TYPES[e.type]) return;
            press.down = true;
            press.since = Date.now();
            if (!st || st.released) return;
            const p = pointOf(e), sq = squareAt(p.x, p.y);
            if (sq < 0) return;
            if (st.allow.has(sq)) {
                down = {sq, x: p.x, y: p.y, t: Date.now(), sent: {}, target: innermost(e)};
                return;
            }
            down = null;
            stop(e);                            // a touch on a blocked square: nothing happens, however often it is tried
        }
        function onUp(e) {
            if (e.__chh || !UP_TYPES[e.type]) return;
            press.down = false;
            press.upAt = Date.now();
            if (!st || st.released) return;
            const p = pointOf(e);
            const d = down;
            if (blockedAt(p.x, p.y)) {
                stop(e);
                // A piece was picked up on a box square and dropped on a blocked one. The page never hears about the drop: instead it gets the same
                // gesture again, but ending on the box square it started from (first a move there, then the release), sent to the element the gesture
                // began on, so that the piece goes back. A gesture ends with several events (pointerup, mouseup, touchend): each kind is replayed once.
                if (d && !d.sent[e.type] && Date.now() - d.t < 120000) {
                    d.sent[e.type] = true;
                    const c = centreOf(d.sq);
                    const kinds = /^pointer/.test(e.type) ? ['pointermove', e.type] : /^touch/.test(e.type) ? ['touchmove', e.type] : ['mousemove', e.type];
                    const target = (d.target && d.target.isConnected ? d.target : null) || document.elementFromPoint(c.x, c.y) || document.body;
                    for (const kind of kinds) {
                        const n = synth(e, kind, c);
                        if (!n) continue;
                        n.__chh = true;
                        try { target.dispatchEvent(n); } catch (err) { /* the page keeps the piece in its hand: tapping the box square puts it down */ }
                    }
                }
            }
            if (d) {
                clearTimeout(downTimer);
                downTimer = setTimeout(() => { if (down === d) down = null; }, 500);        // the other release events of the same gesture still follow
            }
        }
        function onClick(e) {
            if (!st || st.released || e.__chh) return;
            const p = pointOf(e);
            if (blockedAt(p.x, p.y)) stop(e);
        }
        const opts = {capture: true, passive: false};
        for (const t of Object.keys(DOWN_TYPES)) window.addEventListener(t, onDown, opts);
        for (const t of Object.keys(UP_TYPES)) window.addEventListener(t, onUp, opts);
        window.addEventListener('blur', () => { press.down = false; press.upAt = Date.now(); });
        for (const t of ['click', 'dblclick', 'auxclick', 'contextmenu']) window.addEventListener(t, onClick, opts);

        function free() {
            if (!st) return;
            st.released = true;
            host.textContent = '';
            onFree();
        }
        const sameSet = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
        return {
            host,
            /**
             * @param allow squares that stay free (the squares of every move that is shown; a promotion frees the whole file of the target)
             * @param sig   the position the blocker belongs to. Showing it again for the same position keeps the gesture that is going on.
             */
            show(el, flipped, allow, mode, sig) {
                if (window.__chApp) window.__chApp.block(allow);
                const set = new Set(allow);
                if (st && !st.released && st.el === el && st.flipped === flipped && st.mode === mode && st.sig === sig && sameSet(st.allow, set)) return;
                const same = !!st && !st.released && st.sig === sig && st.el === el;       // the same position: only the free squares change
                st = {el, flipped, allow: set, mode, released: false, sig};
                if (!same) down = null;
                lastRect = '';
                build();
                if (!host.isConnected) document.documentElement.appendChild(host);
                place();
                if (!raf) raf = requestAnimationFrame(loop);
            },
            clear() {
                st = null;
                clearTimeout(downTimer);
                down = null;
                host.textContent = '';
                host.style.width = host.style.height = '0';
            },
            active: () => !!st && !st.released,
            released: () => !!st && st.released,
            sig: () => (st ? st.sig : null),
            /** A finger or the mouse button is down on the page, or was a moment ago. */
            held() {
                const now = Date.now();
                if (press.down) return now - press.since < 20000;
                return now - press.upAt < 450;
            },
            free,
            set onFree(f) { onFree = f; },
            blockedAt, squareAt
        };
    })();

    // ====================================================================== the site's own arrows (the green hint arrow of chess.com, the shapes of Lichess)
    const siteArrows = (() => {
        const css = 'wc-chess-board .arrows,wc-chess-board svg.arrows,wc-chess-board [class*="arrow" i],chess-board .arrows,.board .arrows,svg.arrows{display:none !important}';
        let node = null;
        return {
            set(on) {
                if (on && !node) {
                    node = document.createElement('style');
                    node.setAttribute('data-chh', 'hide-arrows');
                    node.textContent = css;
                    (document.head || document.documentElement).appendChild(node);
                } else if (!on && node) {
                    node.remove();
                    node = null;
                }
            },
            on: () => !!node
        };
    })();

    // ====================================================================== the helper window (the same on websites and in the apps' floating window)
    const FEATURES = [
        ['power', 'Helper ON / OFF'], ['engine', 'Engine: Stockfish 19 / Patricia 5.1'], ['mate', 'Fast Checkmate 100%'], ['draws', 'Avoid draws'],
        ['human', 'Human-Like'], ['hidedebug', 'Hide debug'], ['rating', 'Rating (read from the page)'], ['think', 'Think time'],
        ['side', 'My piece'], ['both', 'Both sides'], ['auto', 'Auto move'], ['delay', 'Auto move delay'], ['three', 'Best / Mid / Worst boxes'], ['block', 'Block other squares'],
        ['line', 'Show best line'], ['gambit', 'Traps and gambits'], ['arrows', 'Hide the site arrows'],
        ['sound', 'Turn sound'], ['opening', 'Show opening'],
        ['danger', 'Danger check'], ['safemove', 'Safe-Move mode'], ['openingplus', 'Opening + opponent replies'],
        ['smartclock', 'Smart Clock (risk)'], ['superhuman', 'SuperHuman-like'], ['brilliant', 'Brilliant Mode'], ['tricky', 'Tricky Mode'],
        ['device', 'Device (PC / Mobile)'], ['howto', 'How to use']
    ];
    const HOW_TO = 'The window opens by itself when a chess board is on the page. Drag it by its title. Folded, the title still says the move.\n\n' +
        '• It reads the board, whose turn it is, the ratings and the clocks from the page. On YOUR turn the boxes and the arrow show the move; after you play it waits for your opponent.\n' +
        '• Blue = the best move, yellow = a middle move, red = the worst move. Each box has its win chance (or M3 = mate in 3).\n' +
        '• Engine: Stockfish 19 (normal) or Patricia 5.1 (Aggressive: attacks and checks, but only when Stockfish rates the move safe). The best move comes from a deep narrow search, close moves are checked deeper and the Best / Mid / Worst boxes come from a separate short wide pass. The line "Engine: ... depth ... nodes" shows the real search.\n' +
        '• Human-Like OFF: the real engine move, full strength. ON: a Stockfish-guided human of your rating. When the opponent\'s rating on the page is higher than yours it plays just below the opponent (enemy 2500, you 2000 = plays like 2450). The accuracy of the whole game stays between 70 and 85 %.\n' +
        '• Traps and gambits: Traps = sound moves from a book that set traps. Every book move is checked by the live engine first. "Opening" picks one opening from the book.\n' +
        '• Block other squares (Dim or Black): while moves are shown, every square except the box squares is covered and cannot be touched, so you cannot misclick. A piece dropped on a covered square goes back to where it came from, and the cover stays however often you try. It is gone only when you play one of the shown moves. Turn the button OFF, or press Alt+H, to free the board. (Lichess ignores moves that a script sends, so there the piece may not go back by itself.)\n' +
        '• Auto move: plays the suggested move on the board by itself, on any page with a board. It detects the website (chess.com, lichess.org or another chess site) and moves the piece the way that site accepts it (the board\'s own move on chess.com, the page\'s own connection on Lichess, mouse / pointer / touch events elsewhere). Tap the button to turn it ON or OFF; the switch is remembered on this browser.\n' +
        '• Auto move delay: type it in the box. "Human" plays like a person: the timing works like Smart Clock (risk) but varies every move, thinks longer on hard/dangerous positions, is quick on easy or obvious moves and plays at bullet pace when the clock is low. A time like "1s" or "0.5s" (or "300ms") is exact: the search is fitted inside it and the move is played exactly then. "0" or blank means no delay.\n' +
        '• Turn sound: a short two-tone beep when it becomes your turn (tap to turn it ON or OFF).\n' +
        '• Show opening: shows the name of the opening from the book when the position is in it.\n' +
        '• Danger check: before a move is shown, a red "Danger" tag flags a hanging piece, a fork, a pin or mate in 2.\n' +
        '• Safe-Move mode: when you are ahead it picks the lowest-risk move and never a trick or a gambit.\n' +
        '• Opening + opponent replies: shows the opening name and the opponent\'s top 2 replies.\n' +
        '• Smart Clock (risk): more time on critical moves, instant under 10 s, anti-flag mode in bullet. With Auto move ON it also shortens the Auto move delay as YOUR clock runs down, like a premove: under 15 s 40 % of the delay (0.5 s -> 0.2 s), under 10 s 20 %, 5 s or less 4 % (0.02 s). The clock is read from the page.\n' +
        '• SuperHuman-like: plays 20-45 % blunders (moves that lose 20+ win-chance points) and keeps the average move accuracy at 70-80 %. It will often lose. It turns Human-Like off, and Brilliant and Tricky are not used while it is on.\n' +
        '• Brilliant Mode: looks through every legal move for a sacrifice that still holds, checks it by searching the position after it, and plays it. Works with both engines. No such move: the normal move.\n' +
        '• Tricky Mode: picks a sound move where the natural reply (grabbing material, or the first-glance move) is a mistake, and learns which bait this opponent takes. No such move: the normal move. Turning it on turns Brilliant Mode off, and the other way round.\n' +
        '• Device: a PC or laptop gets the PC layout, a phone gets the mobile layout (bigger buttons, touch first).\n' +
        '• Think time: Instant, Fast, Normal, Deep. With little time on your clock it thinks faster by itself.\n' +
        '• Hide the site arrows: hides the green hint arrow of chess.com.\n' +
        '• Variants (Crazyhouse, Chess960, Horde, King of the Hill, Three-check, Antichess, Atomic, Racing Kings): the engines only know normal chess, so the helper says so instead of suggesting a move that could be illegal. If the page is really normal chess, tap "work anyway".\n' +
        '• The sliders button at the top hides or shows the buttons, long-press it to choose which buttons are shown.\n' +
        '• The button next to it is the theme: the same as the device, light or dark.';

    const panel = (() => {
        const host = document.createElement('div');
        host.style.cssText = 'position:fixed;z-index:2147483600;left:0;top:0;';
        const root = host.attachShadow({mode: 'open'});
        root.innerHTML = '<style>' +
            ':host{all:initial}*{box-sizing:border-box}' +
            '.card{--surface:#f2f2f2;--surface-hover:#ebebeb;--raised:#fff;--control:#ececec;--control-hover:#e4e4e4;--text:#171717;--text2:#6b6b6b;--text3:#6e6e6e;--line:rgba(0,0,0,.07);--off:#d4d4d4;--btn:#171717;--btn-hover:#333;--btn-fg:#fbfbfb;' +
            '--thumb:#fff;--good:#16a34a;--warn:#946200;--tray:0 0 0 1px rgba(0,0,0,.06),0 1px 2px -1px rgba(0,0,0,.06),0 2px 4px 0 rgba(0,0,0,.04);--pop:0 0 0 1px rgba(0,0,0,.06),0 4px 8px -2px rgba(0,0,0,.06),0 12px 24px -4px rgba(0,0,0,.08);--lift:0 0 0 1px rgba(0,0,0,.08),0 8px 16px -4px rgba(0,0,0,.1),0 24px 48px -8px rgba(0,0,0,.18);--ease:cubic-bezier(.23,1,.32,1);' +
            'font:400 13px/1.5 "' + FONT_NAME + '",system-ui,arial,sans-serif;color:var(--text2);background:var(--raised);border-radius:20px;width:320px;max-width:94vw;box-shadow:var(--pop);overflow:hidden;-webkit-font-smoothing:antialiased;-webkit-tap-highlight-color:transparent;transition:background-color .22s ease-out,box-shadow .2s var(--ease);animation:in .26s var(--ease) both}' +
            '.card.dark{--surface:#2e2e2e;--surface-hover:#353535;--raised:#262626;--control:#333;--control-hover:#3c3c3c;--text:#f2f2f2;--text2:#a3a3a3;--text3:#9c9c9c;--line:rgba(255,255,255,.07);--off:#4a4a4a;--btn:#f2f2f2;--btn-hover:#dcdcdc;--btn-fg:#1a1a1a;' +
            '--thumb:#454545;--good:#3fcf6e;--warn:#e3b341;--tray:0 0 0 1px rgba(255,255,255,.07);--pop:0 0 0 1px rgba(255,255,255,.08),0 16px 40px -12px rgba(0,0,0,.6);--lift:0 0 0 1px rgba(255,255,255,.12),0 24px 56px -12px rgba(0,0,0,.75)}' +
            '.card.held{box-shadow:var(--lift)}' +
            '@keyframes in{0%{opacity:0;filter:blur(4px);transform:translateY(10px)}}' +
            '@keyframes swap{0%{opacity:0;filter:blur(3px);transform:translateY(2px)}}' +
            '@keyframes ping{75%,to{opacity:0;transform:scale(2.2)}}' +
            '@keyframes busy{50%{opacity:.35}}' +
            'button,input{all:unset;box-sizing:border-box;font:inherit;-webkit-tap-highlight-color:transparent}button{cursor:pointer}svg{display:block;flex:none;pointer-events:none}' +
            'button:focus-visible{outline:2px solid var(--text);outline-offset:-2px}' +
            '.sr{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%);white-space:nowrap}' +
            // the title bar
            '.bar{display:flex;align-items:center;padding:8px 8px 8px 14px;color:var(--text);cursor:grab;touch-action:none;user-select:none;-webkit-user-select:none}.held .bar{cursor:grabbing}' +
            '.bar b{flex:1;min-width:0;margin-left:9px;font-size:15px;font-weight:500;letter-spacing:-.01em;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}' +
            '.bar button{display:grid;place-items:center;min-width:32px;height:32px;border-radius:10px;color:var(--text2);transition:background-color .15s var(--ease),color .15s var(--ease),transform .15s var(--ease)}.bar button:active{transform:scale(.94)}' +
            '.bar button.on{color:var(--text)}.bar button.arm{padding:0 9px;font-size:12px;font-weight:500;color:var(--btn-fg);background:var(--btn)}' +
            '.bar button>*{grid-area:1/1;transition:opacity .3s cubic-bezier(.2,0,0,1),transform .3s cubic-bezier(.2,0,0,1),filter .3s cubic-bezier(.2,0,0,1)}.bar .out{opacity:0;transform:scale(.25);filter:blur(4px)}' +
            '#min svg{transition:transform .24s var(--ease)}#min.shut svg{transform:rotate(-90deg)}' +
            // the part that folds away
            '.fold{display:grid;grid-template-rows:1fr;transition:grid-template-rows .24s var(--ease)}.fold.shut{grid-template-rows:0fr}.clip{min-height:0;overflow:hidden;transition:visibility .24s}.shut .clip{visibility:hidden}' +
            '.body{padding:0 6px 8px;max-height:var(--room,76vh);overflow-y:auto;overscroll-behavior:contain;-webkit-overflow-scrolling:touch;scrollbar-width:thin;scrollbar-color:var(--off) transparent}.live{display:flex;flex-direction:column;gap:6px}' +
            '.now{display:flex;gap:10px;background:var(--surface);border-radius:14px;padding:10px 12px}.status{flex:1;min-width:0;min-height:20px;white-space:pre-wrap;overflow-wrap:anywhere;font-size:12.5px}' +
            '.move{font-weight:500;color:var(--text);font-size:17px;line-height:1.3;letter-spacing:-.015em;margin-bottom:4px}.k{color:var(--text3)}.v{color:var(--text)}.small{font-size:12px;color:var(--text3)}.swap{animation:swap .24s var(--ease) both}.warn{color:var(--warn)}' +
            '.dot{position:relative;flex:none;width:8px;height:8px;margin-top:7px;border-radius:50%;background:var(--off);transition:background-color .2s var(--ease)}.dot.go{background:var(--good)}.dot.careful{background:var(--warn)}.dot.busy{background:var(--text3);animation:busy 1.2s ease-in-out infinite}' +
            '.dot.go::after{content:"";position:absolute;inset:-1px;border-radius:50%;background:inherit;opacity:.6;animation:ping 1s cubic-bezier(0,0,.2,1) infinite}' +
            '.dbg,.opening,.rate{white-space:pre-wrap;overflow-wrap:anywhere;font-size:12px;color:var(--text3);padding:0 12px}.opening{color:var(--text)}.dbg{font-size:11px;font-variant-numeric:tabular-nums}' +
            // the rows
            '.tabs{position:sticky;top:0;z-index:1;padding:8px 0 6px;background:var(--raised);transition:background-color .22s ease-out}.tabs[hidden]{display:none}#feat{display:flex;flex-direction:column}#feat .rate{padding:0 8px 8px 49px}' +
            // equal columns with one sliding thumb: the tabs, and every setting with a few values
            '.seg{position:relative;display:grid;grid-auto-flow:column;grid-auto-columns:1fr;padding:3px;border-radius:12px;background:var(--surface)}.seg::before{content:"";position:absolute;top:3px;bottom:3px;left:3px;width:calc((100% - 6px)/var(--n));border-radius:9px;background:var(--thumb);box-shadow:var(--tray);transform:translateX(calc(100%*var(--i)));transition:transform .24s var(--ease)}' +
            '.seg button{position:relative;min-height:28px;padding:0 2px;border-radius:9px;font-size:12.5px;font-weight:500;line-height:28px;text-align:center;white-space:nowrap;color:var(--text2);transition:color .15s var(--ease),transform .15s var(--ease)}.seg button.on{color:var(--text)}.seg button:active{transform:scale(.96)}' +
            '.pick{padding-bottom:8px}.pick .seg{margin:2px 4px 0}.pick .b{min-height:42px}' +
            '.b{position:relative;display:flex;align-items:center;gap:11px;width:100%;min-height:44px;padding:6px 10px 6px 6px;border-radius:14px;text-align:left;transition:background-color .1s var(--ease),transform .15s var(--ease)}button.b:active{transform:scale(.985)}' +
            '.tile{display:grid;place-items:center;flex:none;width:32px;height:32px;border-radius:9px;background:var(--control);color:var(--text2);transition:background-color .2s var(--ease),color .2s var(--ease)}.b.on .tile{background:var(--btn);color:var(--btn-fg)}' +
            '.tx{flex:1;min-width:0;line-height:1.3}.t,.s{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.t{font-size:14px;color:var(--text)}.s{font-size:12px;color:var(--text3)}.end{color:var(--text3);transition:color .15s var(--ease),transform .2s var(--ease)}.b.open .end{transform:rotate(90deg)}' +
            '.sw{flex:none;width:30px;height:18px;border-radius:9px;background:var(--off);transition:background-color .2s var(--ease)}.sw::after{content:"";display:block;width:14px;height:14px;margin:2px;border-radius:7px;background:#fff;box-shadow:0 1px 2px rgba(0,0,0,.2);transition:transform .24s var(--ease),width .15s var(--ease),background-color .2s var(--ease)}' +
            '.on .sw{background:var(--btn)}.on .sw::after{transform:translateX(12px);background:var(--btn-fg)}button.b:active .sw::after{width:17px}button.b.on:active .sw::after{transform:translateX(9px)}' +
            'input{width:76px;height:30px;padding:0 10px;border-radius:10px;background:var(--control);color:var(--text);font-size:13px;text-align:right;cursor:text;transition:background-color .15s var(--ease),box-shadow .15s var(--ease)}input:focus{background:var(--raised);box-shadow:0 0 0 1px var(--text2),0 0 0 4px var(--line)}' +
            // text buttons, questions, help
            '.btn{display:inline-flex;align-items:center;justify-content:center;min-height:34px;padding:6px 14px;border-radius:12px;font-size:13px;font-weight:500;line-height:1.3;text-align:center;background:var(--control);color:var(--text);transition:background-color .15s var(--ease),transform .15s var(--ease)}.btn:active{transform:scale(.96)}.btn.on{background:var(--btn);color:var(--btn-fg)}.btn.wide{margin:8px 6px 2px}.btn:focus-visible{outline-offset:2px}' +
            '.row{display:flex;gap:8px}.ask{display:flex;flex-direction:column;gap:12px;margin:2px;padding:12px;border-radius:14px;background:var(--raised);box-shadow:var(--tray);animation:in .24s var(--ease) both}.ask .t{white-space:pre-wrap;font-size:12.5px;color:var(--text2)}' +
            '.note{padding:8px 8px 6px;font-size:12.5px;color:var(--text3)}.how{white-space:pre-wrap;margin:4px 2px 0;padding:12px;border-radius:14px;background:var(--surface);font-size:12.5px;max-height:280px;overflow-y:auto;overscroll-behavior:contain;scrollbar-width:thin;scrollbar-color:var(--off) transparent;animation:swap .24s var(--ease) both}' +
            '@media(hover:hover){.bar button:hover{background:var(--control);color:var(--text)}.bar button.arm:hover{background:var(--btn-hover);color:var(--btn-fg)}button.b:hover{background:var(--surface)}button.b:hover .end,.seg button:hover{color:var(--text)}.btn:hover{background:var(--control-hover)}.btn.on:hover{background:var(--btn-hover)}}' +
            '.card.mobile .b{min-height:52px}.card.mobile .tile{width:36px;height:36px;border-radius:10px}.card.mobile .t{font-size:15px}.card.mobile .s{font-size:12.5px}.card.mobile .btn{min-height:42px}.card.mobile .ask .t{font-size:13px}.card.mobile .bar button{min-width:36px;height:36px}.card.mobile input{height:36px;font-size:16px}' +
            '.card.mobile .seg button{min-height:36px;line-height:36px;font-size:13px}' +
            // a phone: a sheet over the bottom of the page, as wide as the page, so the board above it stays visible
            '.card.sheet{width:calc(100vw - 16px);max-width:none}.sheet #min.shut svg{transform:rotate(180deg)}.mobile .tech{display:none}' +
            '.card.app{width:100%;max-width:none;border-radius:0;box-shadow:none;animation:none}.app .bar{cursor:default}.app .fold,.app .clip{transition:none}' +          // the apps' window is the frame, and it is resized to fit: no height animation
            // the Windows app: the card fills its window at any size, in two columns when there is room
            ':host(.fill){display:flex;flex:1;min-height:0}.fill{display:flex;flex-direction:column}.fill .fold{flex:1;min-height:0}.fill .clip{height:100%}.fill .body{height:100%;max-height:none}.fill #min{display:none}' +
            '@media(min-width:680px){.fill .body{display:grid;grid-template-columns:1fr 1fr;gap:12px;align-items:start;padding:0 12px 12px}.fill .live{position:sticky;top:0}.fill .tabs{padding-top:0}}' +
            '@media(prefers-reduced-motion:reduce){*,*::after{animation:none!important;transition-duration:.01ms!important}}' +
            '</style>' +
            '<div class="card" id="card"><div class="bar" id="drag"><svg viewBox="0 0 16 16" width="17" height="17" fill="currentColor" shape-rendering="crispEdges" aria-hidden="true"><path d="' + MARK + '"/></svg><b id="title">Chess Helper</b><button id="theme"></button><button id="gear" title="Tap: hide / show the buttons. Long-press: choose the buttons" aria-label="Buttons"></button><button id="min"></button><button id="close" title="Close" aria-label="Close"></button></div>' +
            '<div class="fold" id="fold"><div class="clip"><div class="body" id="body"><div class="live"><div class="now"><span class="dot busy" id="dot"></span><div class="status" id="status">Looking for a chess board…</div></div><div class="opening" id="opening" style="display:none"></div><div class="opening" id="info" style="display:none"></div><div id="ask"></div><div class="dbg" id="dbg"></div></div>' +
            '<div><nav class="tabs" id="tabs" aria-label="Settings"></nav><div id="feat"></div></div></div></div></div></div>';
        const $ = (id) => root.getElementById(id);
        const el = (tag, cls, text) => {
            const e = document.createElement(tag);
            if (cls) e.className = cls;
            if (text !== undefined) e.textContent = text;
            return e;
        };
        const rate = el('div', 'rate');                     // stays the same element while the rows around it are built again
        rate.id = 'rate';
        for (const id of ['gear', 'min', 'close']) $(id).appendChild(icon(id === 'min' ? 'fold' : id, 16));
        const api = {host, onChange() {}, onClose() {}, debugLines: [], engineInfo: () => ''};
        const shown = (k) => settings.shown[k] !== false && !(window.__chApp && (k === 'device' || k === 'arrows'));   // app mode: no page to adapt to
        let howOpen = false, choosing = false, pickingGambit = false;
        let asking = null;                                  // {text, yesLabel, onYes}: a question shown inside the window (a page dialog may be blocked)

        // ---- light, dark, or what the device says
        const THEMES = ['auto', 'light', 'dark'], THEME_NAMES = {auto: 'same as the device', light: 'light', dark: 'dark'};
        const night = window.matchMedia ? window.matchMedia('(prefers-color-scheme: dark)') : {matches: false};
        const themeIcons = {auto: icon('system', 16), light: icon('light', 16), dark: icon('dark', 16)};
        for (const k of THEMES) $('theme').appendChild(themeIcons[k]);
        function applyTheme() {
            const t = THEMES.includes(settings.theme) ? settings.theme : 'auto', dark = t === 'dark' || (t === 'auto' && night.matches);
            $('card').classList.toggle('dark', dark);
            for (const k of THEMES) themeIcons[k].setAttribute('class', k === t ? '' : 'out');
            $('theme').title = 'Theme: ' + THEME_NAMES[t];
            $('theme').setAttribute('aria-label', $('theme').title);
            if (window.__chApp && window.__chApp.theme) window.__chApp.theme(dark);
        }
        $('theme').addEventListener('click', () => { save('theme', THEMES[(THEMES.indexOf(settings.theme) + 1) % THEMES.length]); applyTheme(); });
        if (night.addEventListener) night.addEventListener('change', applyTheme);

        const btn = (label, on, fn) => {
            const b = el('button', 'btn' + (on ? ' on' : ''), label);
            b.addEventListener('click', fn);
            return b;
        };
        const was = {};                                     // what every row showed before: the list is built again after a tap, and the change is animated from here
        let later = [];
        /** One row: icon, name, value. kind: 'switch', 'go' (opens something), 'check' (one of a list). */
        const item = (key, name, value, on, kind, fn, iconName) => {
            const b = el(fn ? 'button' : key === 'delay' ? 'label' : 'div', 'b'), old = was[key] || {on, value};
            const tile = el('span', 'tile'), tx = el('span', 'tx'), s = el('span', 's', value);
            tile.appendChild(icon(iconName || key));
            tx.append(el('span', 't', name), el('span', 'sr', ': '), s);
            b.append(tile, tx);
            b.dataset.k = key;
            b.classList.toggle('on', old.on);
            if (old.on !== on) later.push(() => b.classList.toggle('on', on));
            if (old.value !== value) s.classList.add('swap');
            was[key] = {on, value};
            if (kind === 'switch') {
                b.setAttribute('role', 'switch');
                b.setAttribute('aria-checked', String(on));
                b.appendChild(el('span', 'sw'));
            } else if (kind && (kind !== 'check' || on)) {
                const end = icon(kind, 14);
                end.setAttribute('class', 'end');
                b.appendChild(end);
            }
            if (fn) b.addEventListener('click', fn);
            return b;
        };
        /** Two to six values side by side: every value is one tap away. options: [value, label]. */
        const segments = (key, options, current, fn) => {
            const seg = el('div', 'seg'), at = Math.max(0, options.findIndex((o) => o[0] === current)), from = was[key] === undefined ? at : was[key];
            seg.style.setProperty('--n', options.length);
            seg.style.setProperty('--i', from);
            if (from !== at) later.push(() => seg.style.setProperty('--i', at));
            was[key] = at;
            options.forEach(([value, label], i) => {
                const b = el('button', i === at ? 'on' : '', label);
                b.setAttribute('aria-pressed', String(i === at));
                b.dataset.k = key + i;
                b.addEventListener('click', () => { if (i !== at) fn(value); });
                seg.appendChild(b);
            });
            return seg;
        };
        const choice = (key, name, about, options, current, k) => {
            const d = el('div', 'pick'), seg = segments('seg-' + key, options, current, (v) => { save(k, v); changed(); });
            d.setAttribute('role', 'group');
            d.setAttribute('aria-label', name);
            const row = item(key, name, about, false, '', null);
            d.append(row, seg);
            return d;
        };
        const changed = () => {
            api.refresh();
            api.onChange();
        };
        const flip = (k, after) => () => { save(k, !settings[k]); if (after) after(); changed(); };

        function buildFeatures() {
            const f = $('feat'), had = root.activeElement && root.activeElement.dataset ? root.activeElement.dataset.k : '';
            f.textContent = $('tabs').textContent = '';
            later = [];
            $('tabs').hidden = !settings.features || choosing || pickingGambit;
            fillFeatures(f);
            if (later.length) {
                void f.offsetWidth;                         // the old state is laid out first, so that the change is animated
                for (const go of later) go();
            }
            const again = had && [...root.querySelectorAll('button[data-k]')].find((b) => b.dataset.k === had);
            if (again) again.focus({preventScroll: true});
        }
        function fillFeatures(f) {
            if (choosing) {
                f.appendChild(el('div', 'note', 'Choose the settings that are shown:'));
                for (const [k, name] of FEATURES) {
                    f.appendChild(item('show-' + k, name, shown(k) ? 'Shown' : 'Hidden', shown(k), 'switch', () => {
                        const m = Object.assign({}, settings.shown);
                        m[k] = !shown(k);
                        save('shown', m);
                        buildFeatures();
                    }, k));
                }
                const done = btn('Done', true, () => {
                    choosing = false;
                    api.refresh();
                });
                done.classList.add('wide');
                f.appendChild(done);
                return;
            }
            if (pickingGambit) {
                const pick = (name) => () => { save('gambitName', name); pickingGambit = false; changed(); };
                f.appendChild(el('div', 'note', 'Choose the opening to play from the book:'));
                f.appendChild(item('pick-', 'Any opening', 'The whole book', !settings.gambitName, 'check', pick(''), 'opening'));
                for (const {name, side} of gambits.names()) {
                    f.appendChild(item('pick-' + name + side, name, side === 'w' ? 'White plays it' : 'Black plays it', settings.gambitName === name, 'check', pick(name), side === 'w' ? 'white' : 'black'));
                }
                const cancel = btn('Cancel', false, () => { pickingGambit = false; buildFeatures(); });
                cancel.classList.add('wide');
                f.appendChild(cancel);
                return;
            }
            if (!settings.features) return;
            const sections = [];
            const section = (title, items) => { if (items.some(Boolean)) sections.push([title, items.filter(Boolean)]); };

            section('engine', [
                shown('power') && item('power', 'Helper', settings.enabled ? 'On' : 'Off', settings.enabled, 'switch', flip('enabled')),
                shown('engine') && choice('engine', 'Engine', settings.aggressive ? 'Attacks, but only with safe moves' : 'The strongest move', [[false, 'Stockfish 19'], [true, 'Patricia 5.1']], !!settings.aggressive, 'aggressive'),
                shown('think') && choice('think', 'Think time', 'Longer finds better moves', THINK_NAMES.map((n, i) => [i, n]), settings.thinkLevel, 'thinkLevel'),
                shown('rating') && choice('rating', 'Rating', settings.rating === 'auto' ? 'Read from the page' : 'Set by hand', RATING_CYCLE.map((r) => [r, r === 'auto' ? 'Auto' : r]), settings.rating, 'rating'),
                shown('rating') && rate,
                shown('mate') && item('mate', 'Fast Checkmate 100%', 'Plays the shortest forced mate', settings.fastMate, 'switch', flip('fastMate')),
                shown('draws') && item('draws', 'Avoid draws', 'Does not repeat a position', settings.avoidDraws, 'switch', flip('avoidDraws'))
            ]);
            section('style', [
                shown('human') && item('human', 'Human-Like', 'Plays like a person of my rating', settings.human, 'switch', flip('human', () => { if (settings.human) save('superHuman', false); })),
                shown('superhuman') && item('superhuman', 'SuperHuman-like', 'Blunders on purpose', settings.superHuman, 'switch', flip('superHuman', () => { if (settings.superHuman) save('human', false); })),
                shown('brilliant') && item('brilliant', 'Brilliant Mode', 'Looks for sound sacrifices', settings.brilliantMode, 'switch', flip('brilliantMode', () => { if (settings.brilliantMode) save('trickyMode', false); })),
                shown('tricky') && item('tricky', 'Tricky Mode', 'Baits a natural mistake', settings.trickyMode, 'switch', flip('trickyMode', () => { if (settings.trickyMode) save('brilliantMode', false); })),
                shown('gambit') && item('gambit', 'Traps and gambits', 'Traps from the opening book', settings.gambit > 0, 'switch', () => { save('gambit', settings.gambit ? 0 : 1); changed(); }),
                shown('gambit') && settings.gambit > 0 && item('openingpick', 'Opening', settings.gambitName || 'Any opening', !!settings.gambitName, 'go', () => { pickingGambit = true; buildFeatures(); }),
                shown('safemove') && item('safemove', 'Safe-Move mode', 'Lowest risk when I am ahead', settings.safeMode, 'switch', flip('safeMode'))
            ]);
            let delay = null;
            if (shown('delay')) {                                     // free text: "1s", "0.5s" ...
                const inp = document.createElement('input');
                inp.type = 'text';
                inp.placeholder = '0.5s';
                inp.title = 'Auto move delay in seconds: 1s, 0.5s, 0.05s, 0.01s (0 = no delay). The same on every website.';
                inp.value = autoDelayText(settings.autoDelay);
                inp.addEventListener('change', () => {
                    const p = parseAutoDelay(inp.value);
                    if (!p) { inp.value = autoDelayText(settings.autoDelay); return; }
                    save('autoDelay', p.ms);
                    inp.value = autoDelayText(settings.autoDelay);
                    changed();
                });
                delay = item('delay', 'Auto move delay', 'Exact, like 1s or 0.05s', false, '', null);
                delay.appendChild(inp);
            }
            section('moves', [
                shown('side') && choice('side', 'My piece', 'Auto: the side at the bottom', [['auto', 'Auto'], ['w', 'White'], ['b', 'Black']], settings.side, 'side'),
                shown('both') && item('both', 'Both sides', settings.both ? 'Shows every turn' : 'My turn only', !!settings.both, 'switch', flip('both')),
                shown('auto') && item('auto', 'Auto move', settings.automove ? 'Plays my moves' : 'Off', settings.automove, 'switch', flip('automove')),
                delay,
                shown('smartclock') && item('smartclock', 'Smart Clock (risk)', 'Faster when my time is low', settings.smartClock, 'switch', flip('smartClock'))
            ]);
            section('board', [
                shown('three') && item('three', 'Best / Mid / Worst boxes', 'Blue, yellow and red', settings.three, 'switch', flip('three')),
                shown('block') && choice('block', 'Block other squares', 'Only the shown moves can be tapped', [[0, 'Off'], [1, 'Dim'], [2, 'Black']], settings.block, 'block'),
                shown('line') && item('line', 'Show best line', 'The next moves, as text', settings.lineShown, 'switch', flip('lineShown')),
                shown('danger') && item('danger', 'Danger check', 'Warns about hanging pieces', settings.danger, 'switch', flip('danger')),
                shown('opening') && item('opening', 'Show opening', 'Its name, from the book', settings.opening, 'switch', flip('opening')),
                shown('openingplus') && item('openingplus', 'Opening + replies', 'With the two likely answers', settings.openingReplies, 'switch', flip('openingReplies')),
                shown('arrows') && item('arrows', 'Hide the site arrows', 'Only my arrows on the board', settings.hideArrows, 'switch', flip('hideArrows'))
            ]);
            const how = shown('howto') && item('howto', 'How to use', 'What every button does', howOpen, 'go', () => { howOpen = !howOpen; buildFeatures(); });
            if (how) {
                how.classList.toggle('open', howOpen);
                how.setAttribute('aria-expanded', String(howOpen));
            }
            section('window', [
                shown('sound') && item('sound', 'Turn sound', 'A short beep on my turn', settings.sound, 'switch', flip('sound')),
                shown('device') && choice('device', 'Device', 'Bigger buttons on a phone', [['auto', 'Auto'], ['pc', 'PC'], ['mobile', 'Phone']], settings.deviceMode, 'deviceMode'),
                shown('hidedebug') && item('hidedebug', 'Hide debug', 'Engine and reader details', settings.hideDebug, 'switch', flip('hideDebug')),
                item('gear', 'Choose settings', 'Hide the ones I never use', false, 'go', () => { choosing = true; buildFeatures(); }),
                how,
                how && howOpen && el('div', 'how', HOW_TO)
            ]);
            const now = sections.find(([t]) => t === settings.tab) || sections[0];
            $('tabs').appendChild(segments('tab', sections.map(([t]) => [t, t[0].toUpperCase() + t.slice(1)]), now[0], (t) => { save('tab', t); $('body').scrollTop = 0; buildFeatures(); }));
            for (const [t, items] of sections) {            // the other tabs are built too, only hidden
                const d = el('div');
                d.hidden = t !== now[0];
                d.append(...items);
                f.appendChild(d);
            }
        }

        api.ask = (text, yesLabel, onYes) => {
            asking = {text, yesLabel, onYes};
            api.renderAsk();
        };
        api.clearAsk = () => {
            if (!asking) return;
            asking = null;
            api.renderAsk();
        };
        api.renderAsk = () => {
            const box = $('ask');
            box.textContent = '';
            if (!asking) return;
            const d = el('div', 'ask'), r = el('div', 'row');
            d.appendChild(el('div', 't', asking.text));
            const a = asking;
            r.append(btn(a.yesLabel, true, () => { asking = null; api.renderAsk(); a.onYes(); }), btn('No', false, () => { asking = null; api.renderAsk(); }));
            d.appendChild(r);
            box.appendChild(d);
            if (settings.collapsed) { save('collapsed', false); api.refresh(); }
        };
        const setLine = (id, text) => {
            const o = $(id);
            if (!o) return;
            o.style.display = text ? 'block' : 'none';
            o.textContent = text || '';
        };
        api.setInfoLines = (lines) => setLine('info', (lines || []).filter(Boolean).join('\n'));
        api.setOpeningLine = (text) => setLine('opening', text);
        api.setRatingLine = (rating, used) => {
            const r = rate;
            const have = rating && (rating.me || rating.opp);
            const usedN = Number(used) || 0;
            const adapt = have && rating.opp && rating.me && rating.opp > rating.me && usedN > rating.me ? ' (just below the higher-rated opponent)' : '';
            r.textContent = 'Rating: you ' + (rating && rating.me ? rating.me : '?') + ' · opponent ' + (rating && rating.opp ? rating.opp : '?') + (have ? ' (read from the page)' : ' (not shown on this page)') +
                '\nHuman-Like plays like: ' + (used || 'a default rating (1500)') + adapt;
        };
        let lastMove = '';
        const title = () => { $('title').textContent = settings.collapsed && lastMove ? lastMove.replace(/^Move the /, '') : 'Chess Helper'; };      // folded, the title bar still says the move
        api.setStatus = (text, move, warn) => {
            const s = $('status');
            s.textContent = '';
            if (move) s.appendChild(el('div', 'move' + (move !== lastMove ? ' swap' : ''), move));
            lastMove = move || '';
            for (const line of (text || '').split('\n')) {
                const kv = !warn && /^(Eval|Engine:|Line:) (.*)$/.exec(line);
                const d = el('div', warn ? 'warn' : /^\(/.test(line) ? 'small' : '', kv ? '' : line);
                if (kv) d.append(el('span', 'k', kv[1] + ' '), el('span', 'v', kv[2]));
                if (kv && kv[1] !== 'Eval') d.className = 'small';
                if (/^(Engine:|\()/.test(line)) d.classList.add('tech');
                s.appendChild(d);
            }
            title();
            $('dot').className = 'dot' + (warn ? ' careful' : move ? ' go' : /^(Thinking|Looking|Board found)/.test(text || '') ? ' busy' : '');
        };
        api.refresh = () => {
            $('card').classList.toggle('mobile', deviceKind() === 'mobile');
            $('fold').classList.toggle('shut', settings.collapsed);
            $('min').classList.toggle('shut', settings.collapsed);
            $('min').title = settings.collapsed ? 'Open' : 'Collapse';
            $('min').setAttribute('aria-label', $('min').title);
            $('min').setAttribute('aria-expanded', String(!settings.collapsed));
            $('gear').classList.toggle('on', settings.features);
            title();
            buildFeatures();
            const d = $('dbg');
            d.style.display = settings.hideDebug ? 'none' : 'block';
            d.textContent = api.debugLines.join('\n');
        };
        api.setDebug = (lines) => {
            api.debugLines = lines;
            const d = $('dbg');
            if (!settings.hideDebug) d.textContent = lines.join('\n');
        };

        const sheet = () => !window.__chApp && window.innerWidth <= 560;
        /** Keeps the window on the page, and its height inside what is left of it. */
        function clampPos() {
            if (window.__chApp) return;
            const w = window.innerWidth, h = window.innerHeight, c = $('card'), bar = 50;
            c.classList.toggle('sheet', sheet());
            let room;
            if (sheet()) {
                const lift = Math.max(0, Math.min(h - 260, settings.lift));
                Object.assign(host.style, {left: '8px', top: 'auto', bottom: 'calc(' + (lift + 8) + 'px + env(safe-area-inset-bottom, 0px))'});
                room = Math.min(h * 0.42, h - lift - bar - 24);
            } else {
                const x = settings.x === null ? w - 336 : settings.x, y = Math.max(8, Math.min(h - (settings.collapsed ? bar + 8 : Math.min(h - 16, 360)), settings.y));
                Object.assign(host.style, {left: Math.max(8, Math.min(w - 328, x)) + 'px', top: y + 'px', bottom: 'auto'});
                room = Math.min(640, h - y - bar - 8);
            }
            c.style.setProperty('--room', Math.max(160, Math.round(room)) + 'px');
        }
        let drag = null;
        const bar = $('drag');
        bar.addEventListener('pointerdown', (e) => {
            if (window.__chApp || e.target.closest('button')) return;          // app mode: the app window is what moves
            drag = {dx: e.clientX - host.offsetLeft, dy: e.clientY - host.offsetTop, y: e.clientY, lift: settings.lift};
            $('card').classList.add('held');
            bar.setPointerCapture(e.pointerId);
        });
        bar.addEventListener('pointermove', (e) => {
            if (!drag) return;
            if (sheet()) {
                drag.lift = settings.lift + drag.y - e.clientY;
                host.style.bottom = drag.lift + 8 + 'px';
                return;
            }
            host.style.left = e.clientX - drag.dx + 'px';
            host.style.top = e.clientY - drag.dy + 'px';
        });
        const drop = () => {
            if (!drag) return;
            const {lift} = drag;
            drag = null;
            $('card').classList.remove('held');
            if (sheet()) {
                if (lift < -40) save('collapsed', true);        // pulled down past the edge: folded
                save('lift', Math.max(0, Math.min(window.innerHeight - 260, lift)));
                api.refresh();
            } else {
                save('x', host.offsetLeft);
                save('y', host.offsetTop);
            }
            clampPos();
        };
        bar.addEventListener('pointerup', drop);
        bar.addEventListener('pointercancel', drop);
        $('min').addEventListener('click', () => { save('collapsed', !settings.collapsed); api.refresh(); clampPos(); });
        let pressTimer = 0, longPressed = false;
        const gear = $('gear');
        gear.addEventListener('pointerdown', () => {
            longPressed = false;
            pressTimer = setTimeout(() => { longPressed = true; choosing = true; if (settings.collapsed) save('collapsed', false); api.refresh(); }, 600);
        });
        const cancelPress = () => clearTimeout(pressTimer);
        gear.addEventListener('pointerup', cancelPress);
        gear.addEventListener('pointerleave', cancelPress);
        gear.addEventListener('click', () => {
            if (longPressed) return;
            choosing = false;
            save('features', !settings.features);
            api.refresh();
        });
        let closeArm = 0;
        $('close').addEventListener('click', () => {
            const b = $('close');
            const face = (armed) => {
                b.textContent = armed ? 'Close?' : '';
                b.classList.toggle('arm', armed);
                b.setAttribute('aria-label', armed ? 'Close? Tap again' : 'Close');
                if (!armed) b.appendChild(icon('close', 16));
            };
            if (!closeArm) {                                            // window.confirm() always answers "no" in app WebViews, so ask on the button itself
                face(true);
                closeArm = setTimeout(() => { closeArm = 0; face(false); }, 2500);
                return;
            }
            clearTimeout(closeArm);
            host.remove();
            api.onClose();
            if (window.__chApp) window.__chApp.close();
        });
        window.addEventListener('resize', clampPos);
        api.mount = () => {
            if (window.__chApp) {                                       // the APK / EXE floating window: the card is the whole window
                if (!host.isConnected) document.body.appendChild(host);
                host.style.position = 'static';
                $('card').classList.add('app');
                const fit = () => $('card').style.setProperty('--room', window.__chApp.maxHeight() + 'px');
                if (window.__chApp.maxHeight) { fit(); window.addEventListener('resize', fit); }        // the phone's window is as high as the card
                else for (const e of [host, $('card')]) e.classList.add('fill');                        // the PC's card is as high as the window
            } else {
                if (!host.isConnected) document.documentElement.appendChild(host);
                clampPos();
            }
            applyTheme();
            api.refresh();
        };
        return api;
    })();

    // ====================================================================== the main loop
    const tracker = new PositionTracker();
    const meter = new Meter();
    const seen = new Map();                                   // position -> how often it was seen (for "Avoid draws")
    const S = {
        job: 0, stableSig: '', stableCount: 0, actedSig: '', lastPos: '', mounted: false, closed: false, lastRd: null, lostSince: 0,
        everFound: false, expectBoard: null, expectAcc: null, mine: 'w', turn: null, guessed: false, trail: [], thinking: false, thinkMsg: '',
        rating: {me: null, opp: null}, clocks: {me: null, opp: null}, result: null, resultSig: '', tPage: 0, tRating: 0,
        game: {positions: [], moves: []}, evals: new Map(), plies: [], engineLine: '', hidden: false,
        posAt: 0, curFen: '', soundKey: '',
        oppTimes: [], turnAt: 0, dangerLine: '', tbLine: '', openLine: '', oppLine: '', oppStyle: '', adapterLine: '', tbFen: '', tbJob: 0
    };
    const sideName = (c) => (c === 'w' ? 'White' : 'Black');
    const keyOf = (board, turn) => board.join('') + turn;
    const clockMe = () => (S.clocks.me !== null && S.clocks.me !== undefined ? S.clocks.me : null);
    const lowClock = (n) => clockMe() !== null && clockMe() < n;
    /** The Auto move delay now: with Smart Clock ON it shrinks as the clock runs down (smartDelayMs). */
    const autoDelayNow = () => { const ms = autoDelayModel().ms; return settings.smartClock ? smartDelayMs(ms, clockMe()) : ms; };
    /** Reads the clocks right now (not up to 0.7 s old), so the Smart Clock tier is the right one. */
    function freshClocks() {
        try {
            const r = readBoard();
            if (!r) return;
            const c = readClocks(r, S.mine === r.bottom);
            if (c.me !== null && c.me !== undefined) S.clocks = {me: c.me, opp: c.opp};
        } catch (e) { /* the page shows no clock */ }
    }
    /** A search that is still running for a position nobody looks at any more is stopped. */
    function stopAll() {
        for (const k of ['sf', 'pat']) {
            const e = Engines[k].engine;
            if (e && e.abort) e.abort();
        }
    }
    const fmtNum = (n) => (n >= 1e6 ? (n / 1e6).toFixed(1) + 'M' : n >= 1e3 ? Math.round(n / 1e3) + 'k' : String(n));
    /** "Stockfish 19 · depth 22 · 2.4M nodes · 1.3 s": the proof that a real search ran. */
    function engineText(info) {
        if (!info) return '';
        if (info.kind === 'cloud') return '⚠ ' + info.engine + ': an answer from a database, not a search on your device';
        const parts = [info.engine];
        if (info.depth) parts.push('depth ' + info.depth);
        if (info.nodes) parts.push(fmtNum(info.nodes) + ' nodes');
        if (info.nps) parts.push(fmtNum(info.nps) + ' n/s');
        if (info.ms) parts.push((info.ms / 1000).toFixed(1) + ' s');
        return parts.join(' · ');
    }
    const winLabel = (cp, mate) => {
        if (mate !== null && mate !== undefined) return mate > 0 ? 'M' + mate : '-M' + Math.abs(mate);
        if (cp === null || cp === undefined) return '';
        return Math.round(winPct(cp)) + '%';
    };
    /** Human-Like rating: a rating set by hand, or (auto) mine read from the page — raised to just below a higher-rated opponent. */
    const pickRating = () => effectiveElo(S.rating.me, S.rating.opp, settings.rating);
    /** The first moves of a line in short notation (an approximation: "Nf3 Nc6 Bb5"; two pieces that can go to the same square are not told apart). */
    function lineText(board, pv, n) {
        const out = [];
        let b = board.slice();
        for (const u of (pv || []).slice(0, n || 6)) {
            const mv = parseUci(u);
            if (!mv || b[mv.from] === '.') break;
            const pc = b[mv.from], kind = pc.toLowerCase(), cap = b[mv.to] !== '.' || (kind === 'p' && fileOf(mv.from) !== fileOf(mv.to));
            let t;
            if (kind === 'k' && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) t = fileOf(mv.to) > fileOf(mv.from) ? 'O-O' : 'O-O-O';
            else t = (kind === 'p' ? (cap ? FILES[fileOf(mv.from)] : '') : kind.toUpperCase()) + (cap ? 'x' : '') + sqName(mv.to) + (mv.promo ? '=' + mv.promo.toUpperCase() : '');
            b = applyUci(b, u);
            const next = colorOf(pc) === 'w' ? 'b' : 'w';
            if (kingAttacked(b, next)) t += '+';
            out.push(t);
        }
        return out.join(' ');
    }
    const scoreOfGame = () => {
        const r = S.result;
        if (!r) return '';
        const w = r.winner === 'me' ? S.mine : r.winner === 'opp' ? other(S.mine) : (r.winner === 'w' || r.winner === 'b') ? r.winner : r.winner === 'draw' ? 'd' : null;
        return w === 'w' ? '1-0' : w === 'b' ? '0-1' : w === 'd' ? '½-½' : '';
    };

    function resultWords(r) {
        const who = r.winner === 'me' ? 'You won' : r.winner === 'opp' ? 'You lost' : r.winner === 'draw' ? 'Draw' : r.winner === 'w' ? 'White won' : r.winner === 'b' ? 'Black won' : 'Game over';
        const how = {checkmate: 'checkmate', resign: r.winner === 'me' ? 'the opponent gave up (resigned)' : r.winner === 'opp' ? 'you resigned' : 'resigned', timeout: 'on time', abandon: 'the game was abandoned', draw: '', over: ''}[r.how] || '';
        return {who, how, line: who + (how ? ' · ' + how : '')};
    }
    function debugLines() {
        const rd = S.lastRd;
        const out = [];
        out.push('Reader: ' + (rd ? (rd.adapter || rd.kind) + ', board at the bottom: ' + sideName(rd.bottom) : 'no board') + ' · I am ' + sideName(S.mine) + ' · turn: ' + (S.turn ? sideName(S.turn) : '?') + (S.guessed ? ' (guessed)' : ''));
        if (SITE_ADAPTER_ERRORS.length) out.push('Adapter errors: ' + SITE_ADAPTER_ERRORS.join(' | '));
        if (S.adapterLine) out.push(S.adapterLine);
        if (settings.oppProfile && S.oppLine) out.push(S.oppLine);
        out.push(SF_NAME + ': ' + (Engines.sf.note || 'not started yet'));
        if (Engines.sfFull.state !== 'idle') out.push(SF_FULL_NAME + ': ' + (Engines.sfFull.note || 'not started yet'));
        out.push(PAT_NAME + ': ' + (Engines.pat.note || 'not started yet'));
        if (S.engineLine) out.push('Last search: ' + S.engineLine);
        const adapt = S.rating.opp && S.rating.me && S.rating.opp > S.rating.me && settings.rating === 'auto' ? ' (opponent adapted)' : '';
        out.push('Rating read from the page: me ' + (S.rating.me || '?') + ', opponent ' + (S.rating.opp || '?') + ' → plays like ' + (pickRating() || 'the default') + adapt + (settings.rating !== 'auto' ? ' (set by hand)' : ''));
        out.push('Clock: me ' + (S.clocks.me === null ? '?' : S.clocks.me.toFixed(0) + ' s') + ', opponent ' + (S.clocks.opp === null ? '?' : S.clocks.opp.toFixed(0) + ' s') + (lowClock(30) ? ' (low: faster thinking)' : ''));
        out.push('Game: ' + S.game.moves.length + ' moves recorded · ' + (S.result ? 'RESULT: ' + resultWords(S.result).line : 'running'));
        out.push('Accuracy of my moves so far: ' + (meter.n ? meter.mean().toFixed(1) + ' % over ' + meter.n + ' moves' + (settings.superHuman ? ', ' + meter.blunders + ' blunders' : '') : 'no move yet') + ' (Human-Like aims at ' + (meter.target ? meter.target.toFixed(0) : ACC.TARGET) + ' %, inside ' + ACC.LOW + '-' + ACC.HIGH + ' %)');
        const bs = gambits.stats();
        out.push('Book: ' + bs.lines + ' lines · ' + GAMBIT_NAMES[settings.gambit] + (settings.gambit > 0 && settings.gambitName ? ' · opening: ' + settings.gambitName : ''));
        const ad = autoDelayModel();
        out.push('Auto move: ' + (settings.automove ? 'ON' : 'OFF') + ' · delay ' + (ad.ms ? autoDelayText(ad.ms) + ' (exact)' : 'none') + ' · device: ' + deviceKind() + ' · site: ' + siteKind());
        out.push('Sound: ' + (settings.sound ? 'ON' : 'OFF') + ' · opening: ' + (settings.opening ? 'ON' : 'OFF') + ' · three boxes: ' + (settings.three ? 'ON' : 'OFF'));
        for (const l of automove.log.slice(-14)) out.push('  auto: ' + l);
        for (const t of S.trail) out.push('! ' + t);
        return out;
    }

    const featureInfoLines = () => [settings.siteAdapters && S.adapterLine, settings.tablebase && S.tbLine, settings.danger && S.dangerLine, settings.openingReplies && S.openLine,
        settings.oppProfile && S.oppLine].filter(Boolean);
    const refreshInfo = () => { try { panel.setInfoLines(featureInfoLines()); } catch (e) { /* no panel yet */ } };
    function updateOppProfile() {
        if (!settings.oppProfile) { S.oppLine = ''; S.oppStyle = ''; return; }
        try {
            const opp = other(S.mine);
            const prof = opponentProfile(S.plies.filter((p) => p && p.mover === opp), S.oppTimes);
            S.oppStyle = prof.style;
            S.oppLine = prof.text;
        } catch (e) { S.oppLine = ''; }
    }
    function updateDebug() {
        panel.setDebug(debugLines());
        panel.setRatingLine(S.rating, pickRating());
        refreshInfo();
        if (S.thinking) {
            const n = Engines.sf.state === 'loading' ? Engines.sf.note : (Engines.pat.state === 'loading' ? Engines.pat.note : '');
            panel.setStatus(S.thinkMsg + (n ? '\n' + n : ''));
        }
    }
    Engines.onChange = updateDebug;

    function say(text, move, warn) {
        S.thinking = false;
        S.lastText = text;
        S.lastMove = move;
        panel.setStatus(text, move, warn);
        updateDebug();
    }
    /** Adds a line about Auto move under the move that is already shown. */
    function sayAuto(line, warn) {
        if (S.lastText && S.lastText.indexOf(line) >= 0) return;
        S.lastText = (S.lastText ? S.lastText + '\n' : '') + line;
        panel.setStatus(S.lastText, S.lastMove, warn);
    }
    /** The "Auto move: played" line of a move that was played a moment ago (the new position is often shown before the check finishes). */
    const autoNoteText = () => (S.autoNote && Date.now() - S.autoNote.t < 20000 ? '\n' + S.autoNote.text : '');

    // ---------------------------------------------------------------- small extras: turn sound
    let turnAudio = null;
    /** A short two-tone beep when it becomes your turn ("Turn sound"). */
    function playTurnSound() {
        try {
            const AC = window.AudioContext || window.webkitAudioContext;
            if (!AC) return;
            if (!turnAudio) turnAudio = new AC();
            if (turnAudio.state === 'suspended') turnAudio.resume();
            const t0 = turnAudio.currentTime;
            for (const [freq, at, dur] of [[880, 0, 0.11], [1175, 0.13, 0.16]]) {
                const o = turnAudio.createOscillator(), g = turnAudio.createGain();
                o.type = 'sine';
                o.frequency.value = freq;
                g.gain.setValueAtTime(0.0001, t0 + at);
                g.gain.exponentialRampToValueAtTime(0.16, t0 + at + 0.01);
                g.gain.exponentialRampToValueAtTime(0.0001, t0 + at + dur);
                o.connect(g);
                g.connect(turnAudio.destination);
                o.start(t0 + at);
                o.stop(t0 + at + dur + 0.02);
            }
        } catch (e) { /* no sound is possible on this page */ }
    }
    // ---------------------------------------------------------------- what the engine said about every position (for the opponent profile)
    function storeEval(key, lines, depth, src) {
        if (!lines || !lines.length) return S.evals.get(key) || null;
        const l0 = lines[0], l1 = lines[1];
        if (l0.cp === null && l0.mate === null) return S.evals.get(key) || null;
        const spread = l1 ? Math.max(0, winPct(lineScore(l0)) - winPct(lineScore(l1))) : null;
        const ev = {win: winPct(lineScore(l0)), cp: l0.cp, mate: l0.mate, best: l0.move, second: l1 ? winPct(lineScore(l1)) : null, spread, pv: (l0.pv || []).slice(0, 8), top: lines.slice(0, 3).map((l) => ({move: l.move, cp: l.cp, mate: l.mate})), depth: l0.depth || depth || 0, over: null, src: src || ''};
        const old = S.evals.get(key);
        if (!old || old.over || ev.depth >= old.depth - 3) S.evals.set(key, ev);
        return S.evals.get(key);
    }
    /** The rating of move i of the recorded game (needs the engine's opinion of both positions). */
    function classifyPly(i) {
        const g = S.game;
        if (i < 0 || i >= g.moves.length) return null;
        const p0 = g.positions[i], p1 = g.positions[i + 1];
        const e0 = S.evals.get(keyOf(p0.board, p0.turn)), e1 = S.evals.get(keyOf(p1.board, p1.turn));
        if (!e0 || !e1 || e0.over) return null;
        const mover = p0.turn, played = g.moves[i];
        const winBefore = e0.win, winAfter = e1.over ? (e1.over === 'mate' ? 100 : 50) : 100 - e1.win;
        let sacrifice = false;
        const p2 = g.positions[i + 2];
        if (p2) {
            const opp = other(mover);
            const d0 = materialOf(p0.board, mover) - materialOf(p0.board, opp), d2 = materialOf(p2.board, mover) - materialOf(p2.board, opp);
            sacrifice = d0 - d2 >= 2 && winAfter >= winBefore - 3;
        }
        const loss = Math.max(0, winBefore - winAfter);
        let cls = classifyMove({winBefore, winAfter, playedIsBest: e0.best === played, secondWin: e0.second, sacrifice, afterSpread: e1 && !e1.over ? e1.spread : null});
        if (loss <= 8 && gambits.isBook(p1.board, p1.turn) && i < 24) cls = 'book';
        const accuracy = cls === 'book' ? Math.max(moveAccuracy(loss), 95) : moveAccuracy(loss);
        return (S.plies[i] = {n: i + 1, mover, move: played, fen: p0.fen, board: p0.board, best: e0.best, pv: e0.pv, winBefore, winAfter, loss, cls, accuracy, cp: e0.cp, mate: e0.mate});
    }
    function classifyLatest() {
        const n = S.game.moves.length;
        classifyPly(n - 2);
        classifyPly(n - 1);
    }
    /** Remembers the position as part of the game that is being played (the opponent profile and the move classification use it). */
    function recordPosition(rd, obs) {
        const g = S.game, cur = {fen: obs.fen, board: rd.board.slice(), turn: obs.turn};
        if (sameBoard(rd.board, START_BOARD)) {                                  // a new game
            S.game = {positions: [cur], moves: []};
            S.plies = [];
            S.evals.clear();
            return;
        }
        const last = g.positions[g.positions.length - 1];
        if (!last) {
            g.positions = [cur];
            return;
        }
        if (sameBoard(last.board, rd.board) && last.turn === obs.turn) return;
        const k = g.positions.findIndex((p) => sameBoard(p.board, rd.board) && p.turn === obs.turn);
        if (k >= 0) {                                                            // a step back in the game (analysis board, take-back)
            g.positions.length = k + 1;
            g.moves.length = k;
            S.plies.length = Math.min(S.plies.length, k);
            return;
        }
        const mv = inferMove(last.board, rd.board);
        const pm = mv ? parseUci(mv) : null;
        if (mv && pm && colorOf(last.board[pm.from]) === last.turn) {
            g.moves.push(mv);
            g.positions.push(cur);
        } else {                                                                 // a jump: another game, two moves at once. Start again from here.
            S.game = {positions: [cur], moves: []};
            S.plies = [];
            S.evals.clear();
        }
    }

    // ---------------------------------------------------------------- the end of the game
    function setResult(r, sig) {
        if (S.result && S.result.how === r.how && S.result.winner === r.winner) return;
        S.result = r;
        S.resultSig = sig || '';
        S.job++;
        stopAll();
        overlay.clear();
        blocker.clear();
        const w = resultWords(r);
        say('GAME OVER: ' + w.line + '.');
    }
    function mateResult(turn, kind, rd) {
        const sig = rd ? rd.board.join('') : '';
        if (kind === 'mate') setResult({how: 'checkmate', winner: other(turn) === S.mine ? 'me' : 'opp', text: 'checkmate'}, sig);
        else setResult({how: 'draw', winner: 'draw', text: 'stalemate'}, sig);
    }
    /** The variant (Crazyhouse, Chess960, Horde, ...) of this page, from its title, address, game headline or board; null for normal chess. */
    function headlineText() {
        let out = '';
        try {
            for (const e of document.querySelectorAll('.game__meta, .setup, .round__app__meta, .variant-link, [class*="variant" i], [class*="game-mode" i]')) {
                out += ' ' + (e.textContent || '').slice(0, 120);
                if (out.length > 500) break;
            }
        } catch (e) { /* no headline */ }
        return out;
    }
    function detectVariant(rd) {
        if (S.variantIgnore === location.host + location.pathname) return null;
        const fb = variantFromBoard(rd.board);
        if (fb) S.variantSeen = fb;
        else if (sameBoard(rd.board, START_BOARD)) S.variantSeen = null;
        return S.variantText || S.variantSeen || null;
    }
    function checkVariantText() {
        const v = variantFromText(document.title + ' ' + location.pathname + ' ' + headlineText());
        if (v !== (S.variantText || null)) {
            S.variantText = v;
            if (S.lastRd && !S.closed) onPosition(S.lastRd, false);
        }
    }
    /** Ratings, clocks and the result box of the page. They cost a little, so they are looked at every so often. */
    function pageInfo(rd) {
        const now = Date.now();
        if (now - S.tPage < 700) return;
        S.tPage = now;
        if (now - (S.tVariant || 0) > 3000) { S.tVariant = now; checkVariantText(); }
        const meBottom = S.mine === rd.bottom;
        try {
            const c = readClocks(rd, meBottom);
            S.clocks = {me: c.me, opp: c.opp};
            if (!settings.hideDebug && now - (S.tDbgClock || 0) > 1500) { S.tDbgClock = now; updateDebug(); }
        } catch (e) { /* no clocks on this page */ }
        if (now - S.tRating > (S.rating.me ? 12000 : 2500)) {
            S.tRating = now;
            try {
                const r = readRatings(rd, meBottom);
                if (r.me !== S.rating.me || r.opp !== S.rating.opp) {
                    S.rating = {me: r.me, opp: r.opp};
                    updateDebug();
                }
            } catch (e) { /* no ratings on this page */ }
        }
        try {
            const res = readResult();
            if (res && !S.result) setResult(res, rd.board.join(''));
        } catch (e) { /* no result box */ }
    }

    /**
     * Auto move: after a suggestion for MY turn it waits a moment (a human-like random time when Human-Like is on), checks that the board
     * is still the same, then plays the move and checks that the board really changed. One try for each position; never two moves at
     * the same time.
     */
    function maybeAutoMove(my, sig, ctx, res, mv, obs) {
        if (!settings.automove || !settings.enabled || S.closed) return;
        if (obs.turn !== S.mine) return;                                                       // never for the opponent's turn
        if (S.guessed) {
            sayAuto('Auto move waits: I am not sure whose turn it is. Set "My piece" to White or Black.', true);
            return;
        }
        const key = sig + obs.turn;
        if (S.autoKey === key) return;
        if (S.autoBusy || automove.busy()) return;
        S.autoKey = key;
        if (settings.smartClock) freshClocks();
        const fast = !settings.smartClock && lowClock(8);                                      // no Smart Clock: still instant when almost flagged
        const ad = {ms: autoDelayNow()};
        const elapsed = S.posAt ? Math.max(0, Date.now() - S.posAt) : 0;
        // A chosen number of seconds is the exact time from when the new position appeared: no extra random wait and nothing
        // added for Human-Like or low clock. The search was fitted inside it (autoThinkBudget), so what is left is the wait.
        const delayMs = ad.ms;
        const wait = fast ? Math.min(delayMs, 80) : autoWaitMs(delayMs, elapsed);
        const tier = settings.smartClock && ad.ms !== autoDelayModel().ms ? ' (Smart Clock, ' + clockMe().toFixed(0) + ' s left)' : '';
        sayAuto(wait > 0 ? 'Auto move: playing in ' + (wait < 1000 ? (wait / 1000).toFixed(2) : (wait / 1000).toFixed(1)) + ' s' + tier + '…' : 'Auto move: playing now…');
        setTimeout(async () => {
            if (my !== S.job || S.closed || !settings.automove || !settings.enabled) return;
            let rd = null;
            try { rd = readBoard(); } catch (e) { rd = null; }
            if (!rd || rd.board.join('') !== sig) {
                sayAuto('Auto move stopped: the board changed.', true);
                return;
            }
            const promo = res.move.length > 4 ? res.move[4] : '';
            const expected = applyUci(ctx.board, res.move);
            S.autoBusy = true;
            let r;
            try {
                r = await automove.play(rd, mv.from, mv.to, promo, expected, panel.host);
            } catch (e) {
                r = {ok: false, reason: 'Auto move failed: ' + errText(e)};
            }
            S.autoBusy = false;
            if (S.closed) return;
            if (r.refused) {
                stopAuto('Auto move turned itself OFF. ' + r.reason);
            } else if (r.ok) {
                // the page usually showed the new position already ("Waiting for the opponent"): the line is added under that text
                const line = 'Auto move: played (' + r.how + ').';
                S.autoNote = {t: Date.now(), text: line};
                const cur = S.lastRd;
                if (my === S.job || (cur && cur.board.join('') === expected.join(''))) sayAuto(line);
            } else if (my === S.job) {
                sayAuto('Auto move: ' + r.reason, true);
            }
            updateDebug();
        }, wait);
    }

    /** Turns Auto move OFF (the page refused the move) and says why. */
    function stopAuto(text) {
        if (settings.automove) save('automove', false);
        S.stopNote = {t: Date.now(), text};
        S.job++;
        panel.refresh();
        panel.setStatus(text, null, true);
    }

    // ---------------------------------------------------------------- my turn
    const makeCtx = (fen, board, turn, cancelled, onInfo, extraOpts) => {
        const opts = {think: settings.thinkLevel, elo: pickRating(), human: settings.human, aggressive: settings.aggressive, fastMate: settings.fastMate, avoidDraws: settings.avoidDraws, gambit: settings.gambit, gambitName: settings.gambitName, three: settings.three, timeLeft: clockMe(), autoGuard: 0, safeMode: settings.safeMode, smartClock: settings.smartClock, brilliant: settings.brilliantMode, tricky: settings.trickyMode && !settings.brilliantMode, superHuman: settings.superHuman, trickStats: settings.trickStats, oppProfile: settings.oppProfile, oppStyle: S.oppStyle || ''};
        if (extraOpts) Object.assign(opts, extraOpts);
        return {fen, board: board.slice(), turn, seen, meter, cancelled, onInfo, opts};
    };
    const moveObj = (mv, kind, label, sub) => ({from: mv.from, to: mv.to, kind, label, sub});
    /** The squares that stay free while "Block other squares" is on: the squares of every shown move (best, mid and worst), plus the
     *  whole file of a promoting pawn. */
    function blockAllow(board, ucis) {
        const allow = [];
        for (const uci of ucis || []) {
            const mv = parseUci(uci);
            if (!mv) continue;
            allow.push(mv.from, mv.to);
            const pc = board[mv.from];
            if (uci.length > 4 || ((pc === 'P' || pc === 'p') && (rankOf(mv.to) === 7 || rankOf(mv.to) === 0))) for (let r = 0; r < 8; r++) allow.push(idx(fileOf(mv.to), r));
        }
        return allow;
    }
    function applyBlocker(cur, board, ucis) {
        if (settings.block > 0 && settings.enabled && !S.guessed && !S.hidden && !S.result && ucis && ucis.length) blocker.show(cur.el, cur.flipped, blockAllow(board, ucis), settings.block, board.join(''));
        else if (blocker.active()) blocker.clear();
    }

    /**
     * The middle and the worst move of the position: taken from the wide pass over every legal move (Best / Mid / Worst boxes ON),
     * so all three boxes are drawn together with the best move from the deep main search.
     */
    function rankMoves(lines, bestMove) {
        const valid = (lines || []).filter((l) => l && l.move && (l.cp !== null || l.mate !== null));
        if (valid.length < 2) return [];
        const worst = valid[valid.length - 1];
        const midIdx = Math.floor(valid.length / 2);
        let mid = valid[midIdx];
        if (mid.move === worst.move || mid.move === bestMove) mid = valid.find((l, i) => i > 0 && i < valid.length - 1 && l.move !== bestMove && l.move !== worst.move && i >= midIdx - 1) || null;
        const out = [];
        if (mid && mid.move !== bestMove) {
            const m = parseUci(mid.move);
            if (m) out.push({uci: mid.move, obj: moveObj(m, 'mid', winLabel(mid.cp, mid.mate))});
        }
        if (worst.move !== bestMove) {
            const m = parseUci(worst.move);
            if (m) out.push({uci: worst.move, obj: moveObj(m, 'worst', winLabel(worst.cp, worst.mate))});
        }
        return out;
    }

    function analyze(rd, obs) {
        const my = ++S.job;
        S.autoNote = null;
        const key = keyOf(rd.board, obs.turn);
        const sig = rd.board.join('');
        stopAll();
        S.thinking = true;
        S.thinkMsg = 'Thinking…';
        panel.setStatus(S.thinkMsg);
        const elapsed = S.posAt ? Math.max(0, Date.now() - S.posAt) : 0;
        if (settings.smartClock && settings.automove) freshClocks();
        const ad = {ms: autoDelayNow()};
        const myAuto = settings.automove && obs.turn === S.mine && !obs.turnGuessed;
        let autoGuard = 0;
        if (myAuto && ad.ms > 0) autoGuard = autoThinkBudget(ad.ms, elapsed);
        const ctx = makeCtx(obs.fen, rd.board, obs.turn, () => my !== S.job, (i) => {
            if (my !== S.job || !S.thinking) return;
            S.thinkMsg = 'Thinking… depth ' + i.depth + (i.nodes ? ' · ' + fmtNum(i.nodes) + ' nodes' : '') + (i.ms ? ' · ' + (i.ms / 1000).toFixed(1) + ' s' : '');
            panel.setStatus(S.thinkMsg);
        }, {autoGuard});
        decide(ctx).then((res) => {
            if (my !== S.job || S.closed) return;
            if (res.gameOver) {
                mateResult(obs.turn, res.gameOver, rd);
                return;
            }
            S.trail = res.trail || [];
            const mv = parseUci(res.move);
            const pc = mv ? ctx.board[mv.from] : '.';
            if (!mv || pc === '.' || colorOf(pc) !== obs.turn) {
                say('The engine answered with a move that does not fit the board (' + res.move + '). The page may have changed; trying again on the next move.', null, true);
                return;
            }
            if (res.lines) storeEval(key, res.lines, res.info && res.info.depth, res.info && res.info.kind);
            classifyLatest();
            const cur = S.lastRd;
            const bestObj = {obj: moveObj(mv, 'best', winLabel(res.cp, res.mate)), sig, board: ctx.board};
            // Best / Mid / Worst: the middle and worst come from the wide pass over every legal move; the best move from the deep main search.
            // All three boxes (and the squares left free by "Block other squares") are drawn together, never a moment later.
            const ranks = settings.three && !lowClock(30) ? rankMoves(res.boxLines || res.lines, res.move) : [];
            const shown = [bestObj.obj].concat(ranks.map((r) => r.obj));
            const shownUcis = [res.move].concat(ranks.map((r) => r.uci));
            if (settings.danger) {
                const dg = dangerTags(ctx.board, obs.turn, {lines: res.lines, mate: res.mate});
                S.dangerLine = dg.danger ? dg.text : '';
                if (cur && cur.board.join('') === sig) overlay.setDanger(dg.danger ? 'Danger: ' + dg.tags.slice(0, 2).join('; ') : null);
            } else { S.dangerLine = ''; overlay.setDanger(null); }
            if (settings.evalBar && cur && cur.board.join('') === sig) overlay.setEvalBar(Object.assign(evalBarModel(res.cp, res.mate, obs.turn), {flipped: !!cur.flipped}));
            else if (!settings.evalBar) overlay.hideEvalBar();
            if (cur && cur.board.join('') === sig) {
                overlay.show(cur.el, cur.flipped, shown);
                applyBlocker(cur, ctx.board, shownUcis);
            }
            S.expectBoard = applyUci(ctx.board, res.move);
            S.expectAcc = res.accuracy;
            S.expectBlunder = !!res.blunder;
            S.trick = res.trick || null;
            S.engineLine = engineText(res.info);
            const evalLine = evalText(res.cp, res.mate, obs.turn);
            const lineLine = settings.lineShown && res.pv && res.pv.length > 1 ? 'Line: ' + lineText(ctx.board, res.pv, 6) : '';
            say([res.note, evalLine, S.engineLine ? 'Engine: ' + S.engineLine : (res.engine ? 'Engine: ' + res.engine : ''), lineLine].filter(Boolean).join('\n') + (S.guessed ? '\n(Whose turn it is was guessed.)' : ''), describeMove(ctx.board, mv),
                !!(res.info && res.info.kind === 'cloud'));
            if (settings.openingReplies) {
                try { S.openLine = openingLineText(ctx.board, obs.turn, [], gambits.openingName(ctx.board, obs.turn)); } catch (e) { S.openLine = ''; }
            } else S.openLine = '';
            updateOppProfile();
            refreshInfo();
            maybeAutoMove(my, sig, ctx, res, mv, obs);
        }).catch((e) => {
            if (my !== S.job || S.closed || (e && e.cancelled)) return;
            say('No answer: ' + errText(e), null, true);
        });
    }

    // ---------------------------------------------------------------- the opponent's turn
    // No search here by default: the position is analysed once, after the opponent has moved. Only the hidden features that show
    // something during his turn (opening replies, opponent profile, eval bar), when switched on, ask for one short search.
    async function watch(rd, obs) {
        const my = S.job;
        const key = keyOf(rd.board, obs.turn);
        if (!settings.enabled || S.guessed || lowClock(15) || !(settings.openingReplies || settings.oppProfile || settings.evalBar)) return;
        let ev = S.evals.get(key);
        let rLines = null;
        if (!ev || ev.over || ev.depth < 10) {
            const T = Math.max(250, Math.min(1000, Math.round(thinkTime(THINK_MS[settings.thinkLevel], clockMe()) * 0.4)));
            let r;
            try {
                r = await runEngines(['sf', 'pat'], {fen: obs.fen, movetime: T, multipv: 3, cancelled: () => my !== S.job}, []);
            } catch (e) {
                if (e && e.gameOver && my === S.job) mateResult(obs.turn, kingAttacked(rd.board, obs.turn) ? 'mate' : 'stalemate', rd);
                return;
            }
            if (my !== S.job || S.closed) return;
            rLines = r.res.lines;
            ev = storeEval(key, r.res.lines, r.res.depth, r.kind);
            classifyLatest();
        }
        if (!rLines && ev && ev.top) rLines = ev.top;
        if (settings.evalBar && ev) overlay.setEvalBar(Object.assign(evalBarModel(ev.cp, ev.mate, obs.turn), {flipped: !!rd.flipped}));
        if (settings.openingReplies) {
            try { S.openLine = openingLineText(rd.board, obs.turn, rLines || [], gambits.openingName(rd.board, obs.turn)); } catch (e) { S.openLine = ''; }
        } else S.openLine = '';
        updateOppProfile();
        refreshInfo();
    }
    const waitText = (obs) => 'Waiting for the opponent…\nYou play ' + sideName(S.mine) + ', it is ' + sideName(obs.turn) + "'s turn." + (obs.turnGuessed ? '\n(Whose turn it is was guessed. If that is wrong, set "My piece".)' : '') + autoNoteText();

    async function onPosition(rd, fresh) {
        overlay.clear();
        S.job++;
        stopAll();
        const obs = tracker.observe(rd.board, rd.last, rd.bottom);
        S.mine = settings.side === 'auto' ? rd.bottom : settings.side;
        if (!obs) {
            S.turn = null;
            say('Waiting: the position on the page does not look like a real position (a piece may be in the air).', null, true);
            return;
        }
        const sigNow = rd.board.join('');
        if (blocker.active() && blocker.sig() !== sigNow) blocker.clear();            // another position: the move was played (or the game changed)
        const variant = detectVariant(rd);
        if (variant) {
            blocker.clear();
            S.turn = obs.turn;
            S.thinking = false;
            say('This looks like ' + variant + '. My engines only know normal chess, so I do not suggest moves here: they could be illegal.\nVariants are not supported yet.');
            if (S.variantAsked !== variant) {
                S.variantAsked = variant;
                panel.ask('This page looks like ' + variant + '. Stockfish 19 and Patricia only play normal chess, so their moves can be wrong or illegal here.\n\nIf this is a normal game, you can make the helper work anyway.', 'It is normal chess: work anyway', () => {
                    S.variantIgnore = location.host + location.pathname;
                    if (S.lastRd) onPosition(S.lastRd, false);
                });
            }
            return;
        }
        S.variantAsked = null;
        if (window.__chApp) window.__chApp.turn(obs.turn === S.mine, sameBoard(rd.board, START_BOARD));
        panel.clearAsk();                                                // a "this looks like a variant" question from an earlier page goes away
        if (fresh && S.turn && S.turn !== obs.turn) {
            if (S.turn === other(S.mine) && obs.turn === S.mine) S.oppTimes.push(Math.max(0, Math.min(600, (Date.now() - (S.turnAt || Date.now())) / 1000)));
            S.turnAt = Date.now();
        } else if (!S.turnAt) S.turnAt = Date.now();
        S.turn = obs.turn;
        S.guessed = obs.turnGuessed;
        S.curFen = obs.fen;
        S.tbLine = ''; S.dangerLine = ''; S.openLine = '';
        overlay.setDanger(null);
        try {
            const opName = settings.opening ? gambits.openingName(rd.board, obs.turn) : '';
            panel.setOpeningLine(opName ? 'Opening: ' + opName : '');
            if (settings.openingReplies) S.openLine = openingLineText(rd.board, obs.turn, [], opName);
        } catch (e) { panel.setOpeningLine(''); }
        const key = rd.board.join('') + obs.turn;
        S.adapterLine = settings.siteAdapters ? 'Site adapter: ' + (rd.adapter || rd.kind || 'generic') + ' module' : 'Site adapter: generic reader only';
        if (settings.evalBar) {
            const ev0 = S.evals.get(key);
            if (ev0 && !ev0.over) overlay.setEvalBar(Object.assign(evalBarModel(ev0.cp, ev0.mate, obs.turn), {flipped: !!rd.flipped}));
        } else overlay.hideEvalBar();
        if (settings.tablebase && pieceCount(rd.board) <= TB_MAX_PIECES) {
            if (S.tbFen !== obs.fen) {
                S.tbFen = obs.fen;
                const tbTok = ++S.tbJob;
                tablebaseLookup(obs.fen).then((r) => {
                    if (tbTok !== S.tbJob || S.closed || !r.text) return;
                    let txt = 'Tablebase: ' + r.text;
                    const j = r.json;
                    const mv0 = j && j.moves && j.moves.length ? j.moves[0] : null;
                    if (mv0) {
                        const sanM = mv0.san || shortMove(rd.board, mv0.uci) || mv0.uci;
                        txt += ' · best ' + sanM;
                        if (mv0.dtz !== undefined && mv0.dtz !== null) txt += ' (DTZ ' + mv0.dtz + ')';
                    }
                    S.tbLine = txt;
                    refreshInfo();
                }).catch((e) => { if (tbTok === S.tbJob) { S.tbLine = 'Tablebase: unavailable (' + errText(e) + ')'; refreshInfo(); } });
            }
        } else { S.tbJob++; S.tbLine = ''; S.tbFen = ''; }
        if (fresh) {
            if (sameBoard(rd.board, START_BOARD)) {                    // a new game
                meter.reset();
                seen.clear();
                S.expectBoard = null;
                S.trick = null;
                S.result = null;
                S.soundKey = '';
            }
            if (settings.sound && obs.turn === S.mine && !obs.turnGuessed && S.soundKey !== key) {
                S.soundKey = key;
                playTurnSound();
            }
            if (S.result && S.resultSig && S.resultSig !== rd.board.join('')) S.result = null;       // the game goes on (a take-back) or it is another game
            if (S.expectBoard && sameBoard(S.expectBoard, rd.board) && S.expectAcc !== null && S.expectAcc !== undefined) meter.add(S.expectAcc, S.expectBlunder);
            // Tricky Mode learns: our trick is on the board, and then the opponent's answer to it
            if (S.trick && sameBoard(rd.board, S.trick.after)) S.trick.played = true;
            else if (S.trick) {
                const reply = S.trick.played ? inferMove(S.trick.after, rd.board) : null;
                if (reply) save('trickStats', learnTrick(settings.trickStats, S.trick, reply));
                S.trick = null;
            }
            S.expectBoard = null;
            if (S.lastPos !== key) seen.set(key, (seen.get(key) || 0) + 1);
            S.lastPos = key;
            recordPosition(rd, obs);
            classifyLatest();
            updateOppProfile();
            refreshInfo();
        }
        if (S.result) {
            blocker.clear();
            say('GAME OVER: ' + resultWords(S.result).line + '.');
            return;
        }
        if (!settings.enabled) {
            blocker.clear();
            say('The helper is OFF.');
            return;
        }
        if (!settings.both && obs.turn !== S.mine) {
            blocker.clear();
            say(waitText(obs));
            watch(rd, obs);
            return;
        }
        analyze(rd, obs);
    }

    function tick() {
        if (S.closed) return;
        if (blocker.active() && blocker.held()) {                    // a piece is being carried: the page may redraw the board, and nothing is decided until it is let go
            setTimeout(tick, 80);
            return;
        }
        S.polls = (S.polls || 0) + 1;
        const pollFast = () => {
            const ad = {ms: autoDelayNow()};
            return settings.automove ? ((ad.ms > 0 && ad.ms <= 300) ? 30 : 60) : 120;    // faster when Auto move is ON (the delay counts from the new position)
        };
        let delayMs = S.everFound ? pollFast() : Math.min(8000, 1500 + S.polls * 400);
        try {
            siteArrows.set(settings.hideArrows && S.everFound);
            if (document.hidden && !window.__chApp) {
                delayMs = 1000;
            } else {
                const rd = readBoard();
                if (!rd) {
                    if (S.everFound) {
                        if (!S.lostSince) S.lostSince = Date.now();
                        if (Date.now() - S.lostSince > 1500) {
                            if (overlay.shown()) overlay.clear();
                            if (blocker.active() || blocker.released()) blocker.clear();
                        }
                        if (Date.now() - S.lostSince > 6000) {
                            if (!S.notFoundShown) {
                                S.notFoundShown = true;
                                S.job++;
                                say('The board is not visible on this page right now.');
                            }
                            delayMs = 600;
                        }
                    }
                } else {
                    S.lostSince = 0;
                    S.notFoundShown = false;
                    if (!S.mounted && !boardIsSane(rd.board)) {                   // something that only looks like a board (an advert, a picture): stay hidden
                        setTimeout(tick, 3000);
                        return;
                    }
                    if (!S.mounted) {
                        S.mounted = true;
                        S.everFound = true;
                        delayMs = pollFast();                             // the very next poll confirms the position: keep it quick when Auto move is ON
                        panel.mount();
                        panel.setStatus('Board found. Starting the engine…');
                        Engines.get(settings.aggressive ? 'pat' : 'sf').catch(() => {});
                        Engines.get('sf').catch(() => {});
                    }
                    S.lastRd = rd;
                    pageInfo(rd);
                    const sig = rd.board.join('') + (rd.flipped ? 'f' : 'n');
                    if (sig !== S.stableSig) {
                        S.stableSig = sig;
                        S.stableCount = 1;
                        S.posAt = Date.now();                                     // the Auto move delay counts from this moment
                    } else {
                        S.stableCount++;
                    }
                    if (S.stableCount >= 2 && sig !== S.actedSig) {
                        const fresh = !S.forceAgain;
                        S.forceAgain = false;
                        S.actedSig = sig;
                        onPosition(rd, fresh);
                    }
                }
            }
        } catch (e) {
            panel.setStatus('A small error in the helper: ' + errText(e), null, true);
        }
        setTimeout(tick, delayMs);
    }

    panel.onChange = () => {                                         // a setting changed: look at the position again with the new setting
        S.actedSig = '';
        S.forceAgain = true;
        blocker.clear();
        siteArrows.set(settings.hideArrows && S.everFound);
        if (!settings.enabled) overlay.clear();
        if (!settings.evalBar) overlay.hideEvalBar();
        if (settings.aggressive) Engines.get('pat').catch(() => {});
        updateDebug();
    };
    panel.onClose = () => {
        S.closed = true;
        S.job++;
        overlay.clear();
        overlay.host.remove();
        blocker.clear();
        blocker.host.remove();
        siteArrows.set(false);
        for (const k of ['sf', 'pat']) if (Engines[k].engine) Engines[k].engine.terminate();
    };
    // Alt+H hides or shows the whole helper (the window, the boxes and the blocker)
    window.addEventListener('keydown', (e) => {
        if (!(e.altKey && !e.ctrlKey && !e.metaKey && String(e.key).toLowerCase() === 'h') || S.closed || !S.mounted) return;
        S.hidden = !S.hidden;
        panel.host.style.display = S.hidden ? 'none' : '';
        overlay.host.style.display = S.hidden ? 'none' : '';
        if (S.hidden) blocker.clear();
        else { S.actedSig = ''; S.forceAgain = true; }
        e.preventDefault();
    }, true);

    try {
        if (window.__chessHelperDebug && typeof window.__chessHelperDebug === 'object') { window.__chessHelperDebug.readBoard = readBoard; window.__chessHelperDebug.automove = automove; window.__chessHelperDebug.state = S; window.__chessHelperDebug.decide = decide; window.__chessHelperDebug.makeCtx = makeCtx; window.__chessHelperDebug.seen = seen; }      // for the tests
    } catch (e) { /* not available */ }

    if (window.__chApp) {
        panel.mount();
        panel.setStatus(window.__chApp.hint);
        setTimeout(tick, 300);
    } else if (window.top !== window.self) {                         // inside a frame: only act when this frame holds a chess board
        setTimeout(tick, 2500);
    } else {
        setTimeout(tick, 1200);
        setTimeout(updateEngines, 20000);                            // the engine auto-update, once the page has settled
    }
})();

