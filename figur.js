/* Figur – Hauptcharakter, Geländewagen und Fangnetz der Zooinsel
   Braucht THREE (0.158), ZooTiere und Bauten. Maße in Metern, Boden y = 0, Blick nach +Z.

   const ich = Figur.person(stoff);  ich.kleide(aussehen);  scene.add(ich.gruppe);
   ich.pose('gehen', dt, tempo)      // 'stehen', 'gehen', 'rennen', 'sitzen', 'winken', 'werfen'
   const auto = Figur.wagen(stoff);  auto.lackiere(aussehen);  auto.fahre(dt, tempo, lenkung)
   Figur.AUSWAHL                     // alles, was man an Figur und Wagen einstellen kann
*/
(function (g) {
'use strict';
const T3 = g.THREE, B = g.Bauten, { V, M, S, K } = B.teile, { mix } = g.ZooTiere.bau;
const P = (a, b, c, d, e, f, t) => B.teile.P(a, b, c, d, e, f, (x, y, z) => x > a && x < d && y > b && y < e && z > c && z < f && t(x, y, z));
const { sin, cos, abs, max, min, floor, hypot, atan2, PI } = Math, VP = .07;

/* ---------- Auswahl: [Schlüssel, Name] oder [Schlüssel, Name, Farbe] ---------- */
const AUSWAHL = {
  haut: { name: 'Haut', w: [['a','Hell',0xffdcc2],['b','Rosig',0xf6c3a0],['c','Warm',0xe3a878],['d','Oliv',0xc68a5a],['e','Braun',0x9a6240],['f','Dunkel',0x6b4230]] },
  frisur: { name: 'Frisur', w: [['kurz','Kurz'],['wuschel','Wuschel'],['lang','Lang'],['zopf','Zopf'],['iro','Iro'],['glatze','Glatze']] },
  haar: { name: 'Haarfarbe', w: [['a','Schwarz',0x2b2126],['b','Dunkelbraun',0x54341f],['c','Braun',0x8a5a32],['d','Blond',0xe8bf62],['e','Rot',0xc7512a],['f','Grau',0xb4b6bd],['g','Blau',0x3f7fe0],['h','Pink',0xff77ad]] },
  hut: { name: 'Hut', w: [['safari','Safarihut'],['kappe','Kappe'],['zunft','Zunfthut'],['muetze','Wollmütze'],['helm','Helm'],['ohne','Ohne']] },
  hutfarbe: { name: 'Hutfarbe', w: [['a','Sand',0xd9bd84],['b','Schwarz',0x2e2b33],['c','Rot',0xd8443a],['d','Grün',0x3f8f5a],['e','Blau',0x3a6fc4],['f','Gelb',0xffc93d],['g','Weiß',0xf4f1ea]] },
  brille: { name: 'Brille', w: [['ohne','Ohne'],['rund','Brille'],['sonne','Sonnenbrille']] },
  bart: { name: 'Bart', w: [['ohne','Ohne'],['schnauz','Schnauzer'],['voll','Vollbart'],['kinn','Kinnbart']] },
  oben: { name: 'Oberteil', w: [['ranger','Rangerhemd'],['karo','Karohemd'],['weste','Zunftweste'],['streifen','Streifen'],['shirt','T-Shirt']] },
  hemd: { name: 'Hemdfarbe', w: [['a','Khaki',0xc9b07a],['b','Grün',0x5a9a52],['c','Rot',0xd5483e],['d','Blau',0x3f7fd0],['e','Orange',0xf08a35],['f','Weiß',0xf6f3ec],['g','Lila',0x8a62c9],['h','Schwarz',0x34313a]] },
  hose: { name: 'Hose', w: [['a','Sand',0xb79a67],['b','Jeans',0x3e5f97],['c','Schwarz',0x35323b],['d','Braun',0x7a5436],['e','Grün',0x55703f],['f','Grau',0x8a8f99]] },
  ruecken: { name: 'Rucksack', w: [['sack','Rucksack'],['netz','Netzrolle'],['ohne','Ohne']] },
  lack: { name: 'Wagenlack', w: [['a','Safari',0xd8b26a],['b','Grün',0x4f9a5b],['c','Rot',0xd8453a],['d','Blau',0x3b7dd8],['e','Orange',0xff8f33],['f','Weiß',0xf3f0e8],['g','Lila',0x8d63d2],['h','Schwarz',0x3a3842]] },
  aufbau: { name: 'Aufbau', w: [['offen','Offen'],['plane','Planendach'],['traeger','Dachträger']] } };
const START = { haut: 'b', frisur: 'kurz', haar: 'c', hut: 'safari', hutfarbe: 'a', brille: 'ohne', bart: 'ohne', oben: 'ranger', hemd: 'b', hose: 'a', ruecken: 'sack', lack: 'a', aufbau: 'offen' };
const farbe = (k, a) => { const L = AUSWAHL[k].w; return (L.find(q => q[0] === a[k]) || L[0])[2]; };
const sauber = a => { const o = { ...START }; for (const k in AUSWAHL) if (a && AUSWAHL[k].w.some(q => q[0] === a[k])) o[k] = a[k]; return o; };
const zufall = () => { const o = {}; for (const k in AUSWAHL) { const L = AUSWAHL[k].w; o[k] = L[floor(Math.random()*L.length)][0]; } return o; };

/* ---------- Person: Gelenk = Ursprung jedes Teils ---------- */
const dkl = (c, t = .2) => mix(c, 0x1a1218, t), hl = (c, t = .25) => mix(c, 0xffffff, t);
function kopf(a) { return B.modell(n => {
  const H = farbe('haut', a), F = farbe('haar', a), C = farbe('hutfarbe', a), hut = a.hut !== 'ohne', px = (v, w) => abs(v - w) < VP*.51;
  V(n, [M(-.32, .02, -.27, .32, .6, .27)], (x, y, z) => { // Gesicht liegt vorne auf der Haut
    if (z > .2) { const X = abs(x); if (X > .1 && X < .22 && y > .2 && y < .37) return y > .3 && (x > 0 ? X < .16 : X > .16) ? 0xffffff : 0x3a262a; if (X > .21 && X < .3 && y > .12 && y < .2) return mix(H, 0xff6a6a, .4); if (X < .08 && y > .08 && y < .14) return mix(H, 0xa8323a, .62); if (X < .04 && y > .18 && y < .25) return dkl(H, .16); }
    return y < .08 ? dkl(H, .12) : H; }, { ton: .02 });
  V(n, [M(-.39, .22, -.07, -.32, .36, .07), M(.32, .22, -.07, .39, .36, .07)], dkl(H, .08), { ton: 0 });
  if (a.bart === 'voll') V(n, [M(-.35, -.05, -.02, .35, .2, .34)], (x, y, z) => abs(x) < .1 && y > .07 && y < .14 && z > .25 ? 0xa8424a : F, { schnitt: (x, y, z) => z > .14 || abs(x) > .28 }); if (a.bart === 'kinn') V(n, [M(-.11, -.1, .2, .11, .07, .34)], F);
  if (a.bart === 'schnauz' || a.bart === 'voll') V(n, [M(-.2, .13, .26, .2, .21, .36)], dkl(F, .1), { schnitt: (x, y) => abs(x) > .03 || y > .16 });
  if (a.brille !== 'ohne') { const so = a.brille === 'sonne'; V(n, [M(-.3, .17, .27, .3, .41, .35)], (x, y) => { const X = abs(x); if (X < .05) return y > .28 && y < .35 ? 0x2b2730 : -1; const r = X < .12 || X > .23 || y < .24 || y > .34; return r ? 0x2b2730 : so ? 0x3b3f58 : -1; }, { ton: 0 }); V(n, [M(-.36, .28, -.05, -.32, .35, .3), M(.32, .28, -.05, .36, .35, .3)], 0x2b2730, { ton: 0 }); }
  const oben = hut ? .5 : .74; const h = (x, y, z, q) => q > .75 ? hl(F, .14) : q < .25 ? dkl(F, .14) : F;
  if (a.frisur !== 'glatze') { const wu = a.frisur === 'wuschel', la = a.frisur === 'lang'; if (a.frisur !== 'iro') { V(n, [M(-.37, .38, -.33, .37, hut ? .58 : .7, .3)], h, { flaum: wu && !hut ? .8 : 0, schnitt: (x, y, z) => y > .5 || z < .12 || abs(x) > .3 }); V(n, [M(-.37, la ? -.2 : .12, -.34, .37, .5, -.14)], h, { flaum: wu ? .6 : 0 }); V(n, [M(-.38, la ? -.12 : .3, -.2, -.31, .5, .1), M(.31, la ? -.12 : .3, -.2, .38, .5, .1)], h); if (!hut) V(n, [M(-.3, .52, .2, .22, .68, .36)], h); if (wu) V(n, [K(-.3, .5, -.1, .16, .18, .2), K(.3, .5, -.1, .16, .18, .2)], h, { flaum: .7 }); } else V(n, [M(-.07, .4, -.34, .07, hut ? .58 : .9, .3)], h); if (a.frisur === 'zopf') V(n, [K(0, .3, -.42, .11, .13, .1), S(0, .24, -.46, .04, -.24, -.5, .1, .05)], h); }
  if (a.hut === 'safari') { V(n, [M(-.56, .54, -.52, .56, .61, .56)], C, { schnitt: (x, y, z) => hypot(x, z) < .57 }); V(n, [M(-.33, .6, -.31, .33, .86, .31)], (x, y, z) => y < .69 ? 0x6b4630 : abs(x) < .05 && y > .8 ? dkl(C) : C); }
  if (a.hut === 'zunft') { V(n, [M(-.64, .54, -.6, .64, .61, .64)], C, { schnitt: (x, y, z) => hypot(x, z) < .65 }); V(n, [M(-.31, .6, -.29, .31, .9, .29)], (x, y) => y < .69 ? hl(C, .18) : C); }
  if (a.hut === 'kappe') { V(n, [M(-.37, .48, -.33, .37, .76, .32)], (x, y, z) => z > .25 && abs(x) < .12 && y > .56 && y < .72 ? 0xffffff : abs(x) < .04 ? dkl(C, .14) : C); V(n, [M(-.26, .48, .3, .26, .55, .62)], dkl(C)); }
  if (a.hut === 'muetze') { V(n, [M(-.38, .42, -.34, .38, .8, .34)], (x, y, z) => y < .55 ? hl(C, .4) : floor((x + z + 9)/.14) % 2 ? C : dkl(C, .1)); V(n, [K(0, .88, 0, .13, .13, .13)], 0xffffff, { flaum: .5 }); }
  if (a.hut === 'helm') { V(n, [K(0, .5, 0, .44, .38, .44, 2.6)], (x, y) => abs(x) < .06 ? hl(C, .35) : C, { schnitt: (x, y) => y > .47 }); V(n, [M(-.34, .46, .36, .34, .54, .56)], dkl(C)); V(n, [M(-.09, .62, .36, .09, .78, .52)], (x, y, z) => z > .42 ? 0xfff2a8 : 0x3a3842, { ton: 0 }); }
}, VP); }
function rumpf(a) { return B.modell(n => { const C = farbe('hemd', a), T = a.oben, D = dkl(C, .16), H = farbe('haut', a);
  V(n, [M(-.28, 0, -.17, .28, .56, .17)], (x, y, z) => { const vo = z > .1, X = abs(x); if (y < .08) return vo && X < .06 ? 0xffd45a : 0x5a3a26; if (vo && X < .08 && y > .47) return H;
    if (T === 'ranger') return vo && X > .1 && X < .23 && y > .3 && y < .44 ? (y > .4 ? dkl(C, .28) : D) : vo && X < .04 ? D : C; if (T === 'karo') { const u = floor((x + 2)/.14) % 2, v = floor((y + 2)/.14) % 2; return u && v ? dkl(C, .34) : u || v ? D : hl(C, .22); }
    if (T === 'weste') return vo && X < .1 ? 0xfaf7f0 : vo && abs(X - .15) < .04 && floor(y/.07) % 2 ? 0xf2d27a : C; if (T === 'streifen') return floor(y/.14) % 2 ? C : 0xfaf7f0; return vo && hypot(x, y - .32) < .1 ? 0xffe27a : C; }, { ton: .025 });
  if (T === 'ranger' || T === 'karo') V(n, [M(-.2, .5, -.2, .2, .6, .2)], dkl(C, .12), { schnitt: (x, y, z) => !(z > .05 && abs(x) < .08) });
  if (a.ruecken === 'sack') { V(n, [M(-.25, .06, -.45, .25, .56, -.17)], (x, y, z) => z < -.37 && abs(x) < .14 && y < .3 ? 0x8a4f2c : y > .46 ? 0xb06a3a : 0xa05a30); V(n, [S(-.26, .6, -.31, .26, .6, -.31, .1)], 0x3f8fb0); for (const s of [-1, 1]) V(n, [M(s*.18 - .035, .1, .15, s*.18 + .035, .56, .22)], 0x7a4526); } if (a.ruecken === 'netz') { V(n, [S(-.28, .34, -.31, .28, .34, -.31, .18)], (x, y, z) => (floor((x + 2)/.07) + floor((y + z + 4)/.07)) % 2 ? 0xfff4d8 : 0xd8c08c); V(n, [S(-.22, .1, .18, .22, .54, .18, .05)], 0x7a4526); } }, VP); }
const arm = a => B.modell(n => { const C = a.oben === 'weste' ? 0xfaf7f0 : farbe('hemd', a), H = farbe('haut', a), lang = a.oben === 'weste' || a.oben === 'karo'; V(n, [M(-.1, -.5, -.1, .1, .05, .1)], (x, y) => y < -.4 ? H : y > (lang ? -.4 : -.22) ? a.oben === 'karo' && floor((y + 2)/.14) % 2 ? dkl(C, .2) : a.oben === 'streifen' && floor((y + 2)/.14) % 2 ? 0xfaf7f0 : C : H, { ton: .025 }); }, VP);
const bein = a => B.modell(n => { const C = farbe('hose', a); V(n, [M(-.12, -.6, -.13, .12, .02, .13)], (x, y) => y < -.4 ? 0x6b4630 : C, { ton: .03 }); V(n, [M(-.13, -.63, -.14, .13, -.48, .22)], (x, y) => y < -.57 ? 0x3a2a24 : 0x7a5036); }, VP);
function person(stoff) {
  const gr = new T3.Group(), mach = (p, x, y, z) => { const q = new T3.Group(), m = new T3.Mesh(new T3.BufferGeometry(), stoff); m.castShadow = m.receiveShadow = true; q.add(m); q.position.set(x, y, z); p.add(q); q.m = m; return q; };
  const hu = new T3.Group(); hu.position.y = .63; gr.add(hu); const t = { rumpf: mach(hu, 0, 0, 0), bl: mach(hu, -.14, 0, 0), br: mach(hu, .14, 0, 0) }; t.kopf = mach(t.rumpf, 0, .56, 0); t.al = mach(t.rumpf, -.38, .48, 0); t.ar = mach(t.rumpf, .38, .48, 0);
  let z = 0, b = 0; const o = { gruppe: gr, aus: { ...START }, kleide(a) { o.aus = a = sauber(a); const s = (q, geo) => { q.m.geometry.dispose(); q.m.geometry = geo; }; s(t.kopf, kopf(a)); s(t.rumpf, rumpf(a)); const A = arm(a), L = bein(a); s(t.al, A); s(t.ar, A); s(t.bl, L); s(t.br, L); },
    pose(art, dt, v = 0) { z += dt; const e = 1 - Math.exp(-dt*14), R = (q, x, y = 0, zz = 0) => { q.rotation.x += (x - q.rotation.x)*e; q.rotation.y += (y - q.rotation.y)*e; q.rotation.z += (zz - q.rotation.z)*e; }; const at = sin(z*2)*.03;
      if (art === 'gehen' || art === 'rennen') { const r = art === 'rennen'; b += dt*(4 + v*1.5); const s = sin(b), A = r ? .95 : .6; R(t.bl, s*A); R(t.br, -s*A); R(t.al, -s*A*.9, 0, -.12); R(t.ar, s*A*.9, 0, .12); R(t.rumpf, r ? .18 : .06, s*.08); R(t.kopf, r ? -.1 : 0, -s*.05); hu.position.y = .63 + abs(cos(b))*(r ? .08 : .04) - .02; return; }
      hu.position.y += (.63 - hu.position.y)*e;
      if (art === 'sitzen') { R(t.bl, -1.45, .12); R(t.br, -1.45, -.12); R(t.al, -1.15, .18, 0); R(t.ar, -1.15, -.18, 0); R(t.rumpf, -.05, -v*.16, v*.05); R(t.kopf, 0, v*-.35); }
      else if (art === 'werfen') { R(t.bl, -1.45, .12); R(t.br, -1.45, -.12); R(t.al, -1.15, .18); R(t.ar, -2.9, 0, .3); R(t.rumpf, .12); R(t.kopf, -.1); }
      else if (art === 'winken') { R(t.bl, 0); R(t.br, 0); R(t.al, .05, 0, -.14); R(t.ar, -.1, 0, 2.6 + sin(z*11)*.35); R(t.rumpf, at, 0, sin(z*3)*.04); R(t.kopf, -.05, 0, sin(z*3)*.1); }
      else { R(t.bl, 0); R(t.br, 0); R(t.al, at, 0, -.1 - at); R(t.ar, at, 0, .1 + at); R(t.rumpf, at*.5); R(t.kopf, at, sin(z*.7)*.3); } } };
  return o; }

/* ---------- Geländewagen ---------- */
const RAD_X = .98, RAD_Z = 1.3, RAD_R = .52;
function karosse(a) { return B.modell(n => { const C = farbe('lack', a), D = dkl(C, .2), Hh = hl(C, .3), gr = 0x3d3a44, me = 0x9aa0ab;
  V(n, [M(-.8, .5, -2, .8, .75, 2)], gr); // Rahmen
  V(n, [M(-.98, .72, -2.05, .98, 1.22, 2.05)], (x, y, z) => { const X = abs(x); if (X > .8 && y > 1.02 && y < 1.12) return 0xfff6e2; if (z > 1.95) return y > .85 && y < 1.12 && X < .5 ? (floor((x + 2)/.125) % 2 ? gr : D) : X > .62 && X < .88 && y > .86 && y < 1.12 ? 0xfff0a0 : C; if (z < -1.95) return X > .72 && y > .85 && y < 1.1 ? 0xff5a4a : C; if (X > .85 && abs(z - .1) < .46 && (abs(abs(z - .1) - .42) < .05)) return D; return y < .85 ? D : C; },
    { schnitt: (x, y, z) => !(abs(x) > .7 && y < 1.12 && (hypot(y - .52, z - RAD_Z) < .68 || hypot(y - .52, z + RAD_Z) < .68)) && !(abs(x) < .8 && y > .86 && z < .62 && z > -1.9) });
  V(n, [M(-.9, 1.2, .78, .9, 1.42, 1.98)], (x, y, z) => abs(x) < .14 ? Hh : abs(x) > .78 ? D : C); V(n, [M(-.8, .84, -1.95, .8, .96, .62)], 0x6b5a4e); // Haube, Boden
  for (const s of [-1, 1]) for (const z of [-1, 1]) V(n, [P(s > 0 ? .86 : -1.14, .4, z*RAD_Z - .8, s > 0 ? 1.14 : -.86, 1.28, z*RAD_Z + .8, (x, y, q) => { const r = hypot(y - .52, q - z*RAD_Z); return r > .66 && r < .8 && y > .62; })], gr);
  V(n, [M(-.86, 1.22, .6, .86, 1.98, .72)], (x, y) => abs(x) > .74 || y > 1.86 || y < 1.34 || abs(x) < .06 ? gr : -1); // Scheibenrahmen
  V(n, [M(-.8, .95, .3, .8, 1.36, .62)], 0x4a4450); V(n, [M(-.6, 1.28, .2, -.2, 1.62, .32)], (x, y) => { const r = hypot(x + .4, y - 1.45); return r > .12 && r < .2 || r < .07 ? 0x2b2730 : -1; }); // Armaturen, Lenkrad
  for (const x of [-.4, .4]) { V(n, [M(x - .28, .95, -.5, x + .28, 1.12, .05)], 0x8a5a3a); V(n, [M(x - .28, 1.1, -.62, x + .28, 1.62, -.48)], (a, y) => y > 1.5 ? 0xa8714a : 0x8a5a3a); }
  V(n, [P(-.95, 1.15, -.8, .95, 2.15, -.68, (x, y) => abs(x) > .83 || y > 2.03)], gr); // Überrollbügel
  for (const s of [-1, 1]) V(n, [M(s*.92 - .05, 1.22, -2, s*.92 + .05, 1.5, -.75)], (x, y, z) => y > 1.4 || floor((z + 4)/.25) % 2 ? me : -1); V(n, [M(-.95, 1.22, -2.05, .95, 1.5, -1.95)], (x, y) => y > 1.4 || floor((x + 4)/.25) % 2 ? me : -1); // Ladefläche
  V(n, [M(-.95, .55, 2.05, .95, .8, 2.25)], gr); V(n, [M(-.62, .75, 2.1, -.5, 1.35, 2.22), M(.5, .75, 2.1, .62, 1.35, 2.22), M(-.62, 1.25, 2.1, .62, 1.36, 2.22)], me); V(n, [M(-.95, .55, -2.2, .95, .8, -2.05)], gr); // Stoßfänger
  V(n, [P(-.5, .7, -2.45, .5, 1.7, -2.1, (x, y) => hypot(x, y - 1.2) < .46)], (x, y) => hypot(x, y - 1.2) < .2 ? me : gr); V(n, [M(1, 1.1, .55, 1.12, 2.15, .68), M(1, 2.05, .55, 1.12, 2.2, .85)], 0x2b2730); // Ersatzrad, Schnorchel
  V(n, [M(-1.22, 1.4, .62, -.98, 1.62, .72), M(.98, 1.4, .62, 1.22, 1.62, .72)], gr);
  if (a.aufbau !== 'offen') { V(n, [M(-.86, 1.95, .55, -.74, 2.15, .7), M(.74, 1.95, .55, .86, 2.15, .7)], gr); if (a.aufbau === 'plane') V(n, [M(-.98, 2.1, -.85, .98, 2.25, .8)], (x, y, z) => floor((z + 4)/.25) % 2 ? 0xf2e6c6 : hl(C, .45)); else { V(n, [M(-.95, 2.1, -.85, .95, 2.22, .75)], (x, y, z) => abs(x) > .82 || abs(z + .05) > .68 || floor((z + 4)/.25) % 2 ? gr : -1); V(n, [M(-.6, 2.22, -.6, .1, 2.6, .1)], 0xa8714a); V(n, [S(.45, 2.36, -.6, .45, 2.36, .4, .14)], 0x3f8fb0); for (const x of [-.6, -.2, .2, .6]) V(n, [M(x - .12, 2.2, .72, x + .12, 2.44, .86)], (a, y, z) => z > .8 ? 0xfff0a0 : gr, { ton: 0 }); } }
}, .125); }
const radGeo = () => B.modell(n => V(n, [P(-.2, -.55, -.55, .2, .55, .55, (x, y, z) => hypot(y, z) < .52)], (x, y, z) => { const r = hypot(y, z); return r < .12 ? 0xe9edf2 : r < .28 ? (abs(x) > .1 ? 0xb9bfc9 : 0x77737e) : (floor((Math.atan2(y, z) + 9)/.4) % 2) && r > .42 ? 0x45414b : 0x2f2c35; }), .1);
function wagen(stoff) {
  const gr = new T3.Group(), k = new T3.Group(), m = new T3.Mesh(new T3.BufferGeometry(), stoff); gr.add(k); k.add(m); m.castShadow = m.receiveShadow = true; const rg = radGeo(), raeder = []; for (const z of [1, -1]) for (const x of [-1, 1]) { const q = new T3.Group(), r = new T3.Mesh(rg, stoff); r.castShadow = true; q.position.set(x*RAD_X, RAD_R, z*RAD_Z); q.add(r); gr.add(q); raeder.push([q, r, z]); }
  const sitz = new T3.Group(); sitz.position.set(-.4, .47, -.22); k.add(sitz); const last = [[-.46, .96, -1.2], [.46, .96, -1.45], [-.3, .96, -1.75]].map(p => { const q = new T3.Group(); q.position.set(...p); k.add(q); return q; }); let t = 0, ny = 0, rl = 0;
  return { gruppe: gr, sitz, last, lackiere(a) { m.geometry.dispose(); m.geometry = karosse(sauber(a)); }, fahre(dt, v, lenk, gas = 0) { t += dt; for (const [q, r, z] of raeder) { r.rotation.x += v*dt/RAD_R; if (z > 0) q.rotation.y += (lenk*.55 - q.rotation.y)*min(1, dt*10); } const f = min(1, abs(v)/9); rl += (lenk*f*.07 - rl)*min(1, dt*6); ny += (-gas*.05 - ny)*min(1, dt*5); k.rotation.z = rl; k.rotation.x = ny; k.position.y = sin(t*19)*.012*(1 + f) + sin(t*7.3)*.03*f; } }; }
const netzGeo = () => B.modell(n => { V(n, [P(-1.1, -.07, -1.1, 1.1, .07, 1.1, (x, y, z) => { const r = hypot(x, z); return r < 1.08 && (r > .97 || abs(((x + z + 22) % .5) - .25) < .06 || abs(((x - z + 22) % .5) - .25) < .06); })], (x, y, z) => hypot(x, z) > .95 ? 0xff8f33 : 0xfff4d8, { ton: .03 }); for (let i = 0; i < 6; i++) V(n, [K(cos(i*PI/3)*1.05, -.05, sin(i*PI/3)*1.05, .13, .13, .13)], 0x6b7280); }, .1);
const haubeGeo = () => B.modell(n => { V(n, [P(-1.2, 0, -1.2, 1.2, 1.1, 1.2, (x, y, z) => { const r = Math.pow(Math.pow(hypot(x, z), 3) + y*y*y, 1/3), w = atan2(x, z), q = hypot(x, z); return r < 1.04 && r > .94 && (y < .1 || abs(((w + PI)/(PI/5)) % 1 - .5) < .07/max(.3, q) || abs((y + .05) % .36 - .18) < .04); })], (x, y) => y < .1 ? 0xff8f33 : 0xfff4d8, { ton: .03 }); }, .075);
g.Figur = { version: 1, haubeGeo, AUSWAHL, START, sauber, zufall, person, wagen, netzGeo };
})(window);
