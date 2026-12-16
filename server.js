const express = require('express');
const http = require('http');
const os = require('os');
const path = require('path');
const { Server } = require('socket.io');
const WORD_BANK = require('./words');
// รวมทุกหมวดเป็นรายการ { w: คำ, cat: หมวด }
const WORDS = Object.entries(WORD_BANK).flatMap(([cat, list]) => list.map((w) => ({ w, cat })));

const PORT = process.env.PORT || 3000;
const app = express();
const server = http.createServer(app);
const io = new Server(server);

app.use(express.static(path.join(__dirname, 'public')));

// ---------- ค่าคงที่ของเกม ----------
const CHOOSE_TIME = 8;       // วินาทีให้คนวาดเลือกคำ
const TURN_END_TIME = 4;     // วินาทีโชว์เฉลยก่อนตาถัดไป
const MAX_PLAYERS = 30;
const AVATAR_COLORS = ['#ef4444', '#f97316', '#eab308', '#22c55e', '#14b8a6', '#3b82f6', '#8b5cf6', '#ec4899', '#64748b', '#a16207', '#0891b2', '#be123c'];

const segmenter = new Intl.Segmenter('th', { granularity: 'grapheme' });
const graphemes = (s) => Array.from(segmenter.segment(s), (x) => x.segment);
const normalize = (s) => String(s).toLowerCase().replace(/\s+/g, '').trim();

const rooms = new Map();

function makeCode() {
  const letters = 'ABCDEFGHJKLMNPQRSTUVWXYZ';
  let code;
  do {
    code = Array.from({ length: 4 }, () => letters[Math.floor(Math.random() * letters.length)]).join('');
  } while (rooms.has(code));
  return code;
}

function shuffle(arr) {
  const a = [...arr];
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}

function levenshtein(a, b) {
  const dp = Array.from({ length: a.length + 1 }, (_, i) => [i]);
  for (let j = 1; j <= b.length; j++) dp[0][j] = j;
  for (let i = 1; i <= a.length; i++) {
    for (let j = 1; j <= b.length; j++) {
      dp[i][j] = Math.min(dp[i - 1][j] + 1, dp[i][j - 1] + 1, dp[i - 1][j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
    }
  }
  return dp[a.length][b.length];
}

function createRoom() {
  const room = {
    code: makeCode(),
    players: new Map(),
    hostId: null,
    settings: { rounds: 1, drawTime: 30 },
    state: 'lobby',
    round: 0,
    drawnThisRound: new Set(),
    lastDrawerId: null,
    drawerId: null,
    word: null,
    wordChoices: [],
    wordCat: null,
    usedWords: new Set(),   // คำที่ถูกเลือกไปวาดแล้ว (ห้ามซ้ำ)
    shownWords: new Set(),  // คำที่เคยโผล่ให้เลือก (เลี่ยงก่อนถ้าทำได้)
    revealed: new Set(),
    strokes: [],
    correctOrder: [],
    turnGains: {},
    phaseEndsAt: 0,
    timers: [],
    colorIdx: 0,
  };
  rooms.set(room.code, room);
  return room;
}

function clearTimers(room) {
  room.timers.forEach(clearTimeout);
  room.timers = [];
}

function hintFor(room) {
  if (!room.word) return [];
  return graphemes(room.word).map((g, i) => (g === ' ' ? ' ' : room.revealed.has(i) ? g : '_'));
}

function publicState(room) {
  return {
    code: room.code,
    state: room.state,
    round: room.round,
    totalRounds: room.settings.rounds,
    settings: room.settings,
    hostId: room.hostId,
    drawerId: room.drawerId,
    hint: room.state === 'drawing' ? hintFor(room) : [],
    category: room.state === 'drawing' ? room.wordCat : null,
    golden: room.golden || null,
    timeLeft: Math.max(0, Math.round((room.phaseEndsAt - Date.now()) / 1000)),
    players: [...room.players.values()].map((p) => ({
      id: p.id,
      name: p.name,
      score: p.score,
      color: p.color,
      guessed: p.guessed,
      hasDrawn: room.drawnThisRound.has(p.id),
      streak: p.streak || 0,
    })),
  };
}

function broadcast(room) {
  io.to(room.code).emit('state', publicState(room));
}

function sysMsg(room, text, kind = 'info') {
  io.to(room.code).emit('chat', { system: true, kind, text });
}

// ---------- ลำดับการเล่น ----------
function startGame(room) {
  clearTimers(room);
  room.players.forEach((p) => { p.score = 0; p.guessed = false; p.streak = 0; });
  room.round = 1;
  room.drawnThisRound = new Set();
  room.usedWords = new Set();
  room.shownWords = new Set();
  room.lastDrawerId = null;
  sysMsg(room, `เริ่มเกม! ทั้งหมด ${room.settings.rounds} รอบ`, 'good');
  nextTurn(room);
}

function nextTurn(room) {
  clearTimers(room);
  if (room.players.size < 2) return backToLobby(room, 'ผู้เล่นไม่พอ (ต้องมีอย่างน้อย 2 คน)');

  // สุ่มคนวาดจากคนที่ยังไม่ได้วาดในรอบนี้ (ไม่ซ้ำคนที่วาดไปแล้ว)
  let candidates = [...room.players.keys()].filter((id) => !room.drawnThisRound.has(id));
  if (candidates.length === 0) {
    room.round++;
    if (room.round > room.settings.rounds) return gameOver(room);
    room.drawnThisRound = new Set();
    sysMsg(room, `— รอบที่ ${room.round} —`, 'good');
    candidates = [...room.players.keys()];
    // ขึ้นรอบใหม่ ไม่ให้คนเดิมวาดติดกันสองตา
    if (candidates.length > 1) candidates = candidates.filter((id) => id !== room.lastDrawerId);
  }
  const drawerId = candidates[Math.floor(Math.random() * candidates.length)];
  // ตาพิเศษ: ตาสุดท้ายของเกม = "โค้งสุดท้าย" x2, ตาอื่นมีโอกาส 20% เป็น "คำทอง" x2
  const isFinalTurn = room.round === room.settings.rounds && candidates.length === 1;
  room.golden = isFinalTurn ? 'final' : Math.random() < 0.2 ? 'gold' : null;
  room.drawerId = drawerId;
  room.lastDrawerId = drawerId;
  room.drawnThisRound.add(drawerId);
  room.word = null;
  room.revealed = new Set();
  room.strokes = [];
  room.correctOrder = [];
  room.turnGains = {};
  room.players.forEach((p) => { p.guessed = false; });

  room.state = 'choosing';
  // สุ่ม 3 คำ: คำที่ถูกวาดไปแล้วจะไม่กลับมาอีก
  // เลือกจากคำที่ยังไม่เคยโผล่ก่อน ถ้าไม่พอค่อยเติมจากคำที่เคยโผล่แต่ยังไม่มีใครวาด
  let unused = WORDS.filter((x) => !room.usedWords.has(x.w));
  if (unused.length < 3) { room.usedWords = new Set(); unused = WORDS; }
  const fresh = shuffle(unused.filter((x) => !room.shownWords.has(x.w)));
  const seen = shuffle(unused.filter((x) => room.shownWords.has(x.w)));
  room.wordChoices = [...fresh, ...seen].slice(0, 3);
  room.wordChoices.forEach((x) => room.shownWords.add(x.w));
  room.phaseEndsAt = Date.now() + CHOOSE_TIME * 1000;
  io.to(room.code).emit('clearCanvas');
  io.to(drawerId).emit('chooseWord', room.wordChoices);
  io.to(room.code).emit('turnStart', { drawer: room.players.get(drawerId).name, drawerId, golden: room.golden });
  sysMsg(room, `${room.players.get(drawerId).name} กำลังเลือกคำ...`);
  broadcast(room);
  room.timers.push(setTimeout(() => chooseWord(room, Math.floor(Math.random() * 3)), CHOOSE_TIME * 1000));
}

function chooseWord(room, idx) {
  if (room.state !== 'choosing') return;
  clearTimers(room);
  const choice = room.wordChoices[idx] ?? room.wordChoices[0];
  room.word = choice.w;
  room.usedWords.add(choice.w);
  room.wordCat = choice.cat;
  room.state = 'drawing';
  const total = room.settings.drawTime * 1000;
  room.phaseEndsAt = Date.now() + total;
  io.to(room.drawerId).emit('yourWord', room.word);
  sysMsg(room, `${room.players.get(room.drawerId).name} เริ่มวาดแล้ว! พิมพ์คำตอบในช่องแชทได้เลย`);
  broadcast(room);

  // เปิดใบ้ตัวอักษรเมื่อเวลาผ่านไป 50% และ 75% (ไม่เปิดเกินครึ่งคำ)
  const g = graphemes(room.word);
  const maxReveal = Math.floor(g.length / 2);
  [0.5, 0.75].forEach((frac, n) => {
    if (n >= maxReveal) return;
    room.timers.push(setTimeout(() => {
      const hidden = g.map((_, i) => i).filter((i) => !room.revealed.has(i) && g[i] !== ' ');
      if (hidden.length > 1) {
        room.revealed.add(hidden[Math.floor(Math.random() * hidden.length)]);
        broadcast(room);
      }
    }, total * frac));
  });
  room.timers.push(setTimeout(() => endTurn(room, 'timeup'), total));
}

function endTurn(room, reason) {
  if (room.state !== 'drawing' && room.state !== 'choosing') return;
  clearTimers(room);
  const drawer = room.players.get(room.drawerId);
  const word = room.word || '(ยังไม่ได้เลือกคำ)';
  room.state = 'turnEnd';
  room.phaseEndsAt = Date.now() + TURN_END_TIME * 1000;
  // ใครทายไม่ถูกในตานี้ ไฟลุก (ทายถูกติดกัน) ดับ
  if (room.word) room.players.forEach((p) => { if (p.id !== room.drawerId && !p.guessed) p.streak = 0; });

  const reasons = {
    timeup: 'หมดเวลา!',
    allGuessed: 'ทุกคนทายถูกหมดแล้ว!',
    drawerLeft: 'คนวาดออกจากห้อง',
  };
  const results = [...room.players.values()]
    .map((p) => ({ name: p.name, color: p.color, gained: room.turnGains[p.id] || 0, isDrawer: p.id === room.drawerId }))
    .sort((a, b) => b.gained - a.gained);

  io.to(room.code).emit('turnEnd', { word, reason: reasons[reason] || '', drawer: drawer?.name, results, golden: room.golden });
  sysMsg(room, `เฉลย: "${word}"`, 'good');
  broadcast(room);
  room.timers.push(setTimeout(() => nextTurn(room), TURN_END_TIME * 1000));
}

function gameOver(room) {
  clearTimers(room);
  room.state = 'gameOver';
  room.drawerId = null;
  room.word = null;
  room.golden = null;
  const ranking = [...room.players.values()]
    .sort((a, b) => b.score - a.score)
    .map((p) => ({ name: p.name, score: p.score, color: p.color }));
  io.to(room.code).emit('gameOver', ranking);
  sysMsg(room, `จบเกม! ผู้ชนะคือ ${ranking[0]?.name ?? '-'} 🎉`, 'good');
  broadcast(room);
}

function backToLobby(room, why) {
  clearTimers(room);
  room.state = 'lobby';
  room.drawerId = null;
  room.word = null;
  room.golden = null;
  room.round = 0;
  room.drawnThisRound = new Set();
  room.players.forEach((p) => { p.guessed = false; });
  io.to(room.code).emit('clearCanvas');
  if (why) sysMsg(room, why, 'bad');
  broadcast(room);
}

// ---------- คะแนน: ทายถูกเร็ว = ได้มาก แล้วไล่ลงมาตามลำดับ ----------
function handleCorrect(room, player) {
  const order = room.correctOrder.length; // 0 = คนแรก
  const total = room.settings.drawTime * 1000;
  const remaining = Math.max(0, room.phaseEndsAt - Date.now());
  const orderPts = Math.max(20, 100 - order * 20);           // 100, 80, 60, 40, 20...
  const speedPts = Math.round(50 * (remaining / total));      // โบนัสความไวสูงสุด 50
  const mult = room.golden ? 2 : 1;                           // ตาคำทอง/โค้งสุดท้าย คะแนน x2
  player.streak = (player.streak || 0) + 1;
  const streakPts = Math.min(30, (player.streak - 1) * 10);   // ไฟลุก: ทายถูกติดกัน +10 ต่อครั้ง สูงสุด +30
  const gained = (orderPts + speedPts) * mult + streakPts;

  player.guessed = true;
  player.score += gained;
  room.turnGains[player.id] = gained;
  room.correctOrder.push(player.id);

  // คนวาดได้คะแนนตามสัดส่วนคนที่ทายถูก (สูงสุด 120 ไม่ว่าห้องจะมีกี่คน)
  const drawer = room.players.get(room.drawerId);
  if (drawer) {
    const guesserCount = Math.max(1, room.players.size - 1);
    const target = Math.round((120 * room.correctOrder.length) / guesserCount) * (room.golden ? 2 : 1);
    const prev = room.turnGains[drawer.id] || 0;
    drawer.score += target - prev;
    room.turnGains[drawer.id] = target;
  }

  io.to(player.id).emit('youGuessed', { word: room.word, gained, place: order + 1, streak: player.streak });
  io.to(room.code).emit('correct', { id: player.id, name: player.name, gained, place: order + 1, streak: player.streak, golden: room.golden });
  sysMsg(room, `${player.name} ทายถูก! (อันดับ ${order + 1}, +${gained})`, 'good');
  broadcast(room);

  const guessers = [...room.players.values()].filter((p) => p.id !== room.drawerId);
  if (guessers.every((p) => p.guessed)) endTurn(room, 'allGuessed');
}

// ---------- Socket ----------
io.on('connection', (socket) => {
  let room = null;

  socket.on('join', ({ name, code }, ack) => {
    name = String(name || '').trim().slice(0, 16);
    if (!name) return ack?.({ error: 'กรุณาใส่ชื่อ' });
    if (code) {
      room = rooms.get(String(code).toUpperCase().trim());
      if (!room) return ack?.({ error: 'ไม่พบห้องนี้' });
      if (room.players.size >= MAX_PLAYERS) return ack?.({ error: 'ห้องเต็มแล้ว' });
    } else {
      room = createRoom();
    }
    const player = {
      id: socket.id,
      name,
      score: 0,
      guessed: false,
      streak: 0,
      color: AVATAR_COLORS[room.colorIdx++ % AVATAR_COLORS.length],
    };
    room.players.set(socket.id, player);
    if (!room.hostId) room.hostId = socket.id;
    socket.join(room.code);
    ack?.({ ok: true, code: room.code, id: socket.id });
    sysMsg(room, `${name} เข้าห้องแล้ว`);
    broadcast(room);
    // ส่งภาพที่วาดอยู่ให้คนที่เข้ามากลางทาง
    if (room.strokes.length) socket.emit('syncCanvas', room.strokes);
  });

  socket.on('settings', (s) => {
    if (!room || socket.id !== room.hostId || room.state !== 'lobby') return;
    const rounds = parseInt(s.rounds, 10);
    const drawTime = parseInt(s.drawTime, 10);
    if (rounds >= 1 && rounds <= 10) room.settings.rounds = rounds;
    if (drawTime >= 30 && drawTime <= 240) room.settings.drawTime = drawTime;
    broadcast(room);
  });

  socket.on('start', () => {
    if (!room || socket.id !== room.hostId) return;
    if (room.state !== 'lobby' && room.state !== 'gameOver') return;
    if (room.players.size < 2) return socket.emit('chat', { system: true, kind: 'bad', text: 'ต้องมีผู้เล่นอย่างน้อย 2 คน' });
    startGame(room);
  });

  socket.on('pickWord', (idx) => {
    if (room && socket.id === room.drawerId) chooseWord(room, Number(idx));
  });

  // ----- การวาด (รับเฉพาะคนวาดตอนกำลังวาด) -----
  const canDraw = () => room && room.state === 'drawing' && socket.id === room.drawerId;

  socket.on('stroke:start', (d) => {
    if (!canDraw() || !d) return;
    const stroke = { t: 'line', c: String(d.c).slice(0, 9), s: Math.min(60, Math.max(1, +d.s || 4)), p: [[+d.x, +d.y]] };
    room.strokes.push(stroke);
    socket.to(room.code).emit('stroke:start', stroke);
  });
  socket.on('stroke:points', (pts) => {
    if (!canDraw() || !Array.isArray(pts)) return;
    const stroke = room.strokes[room.strokes.length - 1];
    if (!stroke || stroke.t !== 'line') return;
    const clean = pts.slice(0, 200).map((p) => [+p[0], +p[1]]);
    stroke.p.push(...clean);
    socket.to(room.code).emit('stroke:points', clean);
  });
  socket.on('fill', (d) => {
    if (!canDraw() || !d) return;
    const f = { t: 'fill', c: String(d.c).slice(0, 9), x: Math.round(+d.x), y: Math.round(+d.y) };
    room.strokes.push(f);
    socket.to(room.code).emit('fill', f);
  });
  socket.on('undo', () => {
    if (!canDraw()) return;
    room.strokes.pop();
    io.to(room.code).emit('syncCanvas', room.strokes);
  });
  socket.on('clear', () => {
    if (!canDraw()) return;
    room.strokes = [];
    io.to(room.code).emit('clearCanvas');
  });

  // ----- อีโมจิลอยบนกระดาน -----
  const REACTIONS = ['👍', '😂', '😮', '🔥', '👏', '❤️', '🤔', '💀'];
  let lastReact = 0;
  socket.on('react', (emoji) => {
    if (!room || !REACTIONS.includes(emoji)) return;
    const now = Date.now();
    if (now - lastReact < 600) return; // กันกดรัว
    lastReact = now;
    const p = room.players.get(socket.id);
    if (p) io.to(room.code).emit('react', { emoji, color: p.color });
  });

  // ----- แชท / ทายคำ -----
  socket.on('chat', (text) => {
    if (!room) return;
    const player = room.players.get(socket.id);
    if (!player) return;
    text = String(text || '').trim().slice(0, 80);
    if (!text) return;
    const msg = { name: player.name, color: player.color, text };

    if (room.state === 'drawing' && room.word) {
      const isDrawer = socket.id === room.drawerId;
      const target = normalize(room.word);
      const guess = normalize(text);

      if (isDrawer) {
        if (guess.includes(target)) return socket.emit('chat', { system: true, kind: 'bad', text: 'ห้ามบอกคำตอบนะ!' });
      } else if (!player.guessed) {
        if (guess === target) return handleCorrect(room, player);
        const tg = graphemes(target);
        const gg = graphemes(guess);
        if (tg.length >= 3 && levenshtein(tg, gg) === 1) {
          // เกือบถูก: บอกเฉพาะคนทาย และไม่โชว์ข้อความให้คนอื่นเห็น (กันคำตอบหลุด)
          socket.emit('chat', msg);
          return socket.emit('chat', { system: true, kind: 'warn', text: `"${text}" เกือบถูกแล้ว!` });
        }
        return io.to(room.code).emit('chat', msg);
      }
      // คนวาดและคนที่ทายถูกแล้ว คุยกันเองได้ (คนอื่นไม่เห็น เพื่อไม่ให้หลุดคำตอบ)
      const insiders = [room.drawerId, ...room.correctOrder];
      insiders.forEach((id) => io.to(id).emit('chat', { ...msg, secret: true }));
      return;
    }
    io.to(room.code).emit('chat', msg);
  });

  socket.on('disconnect', () => {
    if (!room) return;
    const player = room.players.get(socket.id);
    room.players.delete(socket.id);
    room.drawnThisRound.delete(socket.id);
    if (room.players.size === 0) {
      clearTimers(room);
      rooms.delete(room.code);
      return;
    }
    if (room.hostId === socket.id) {
      room.hostId = room.players.keys().next().value;
      sysMsg(room, `${room.players.get(room.hostId).name} เป็นหัวห้องคนใหม่`);
    }
    if (player) sysMsg(room, `${player.name} ออกจากห้อง`, 'bad');

    const inGame = ['choosing', 'drawing', 'turnEnd'].includes(room.state);
    if (inGame && room.players.size < 2) return backToLobby(room, 'ผู้เล่นไม่พอ กลับไปห้องรอ');
    if (socket.id === room.drawerId && (room.state === 'choosing' || room.state === 'drawing')) {
      return endTurn(room, 'drawerLeft');
    }
    if (room.state === 'drawing') {
      const guessers = [...room.players.values()].filter((p) => p.id !== room.drawerId);
      if (guessers.length && guessers.every((p) => p.guessed)) return endTurn(room, 'allGuessed');
    }
    broadcast(room);
  });
});

server.listen(PORT, () => {
  console.log(`\n🎨 เกมวาดภาพทายคำ พร้อมแล้ว!`);
  console.log(`   เครื่องนี้:      http://localhost:${PORT}`);
  Object.values(os.networkInterfaces()).flat().forEach((i) => {
    if (i && i.family === 'IPv4' && !i.internal) console.log(`   เพื่อนในวง LAN: http://${i.address}:${PORT}`);
  });
  console.log('');
});
