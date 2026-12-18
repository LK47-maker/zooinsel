/* Insel – Planet, Landschaft, Terraforming und Baulogik der Zooinsel
   Braucht THREE (0.158), ZooTiere und Bauten.

   Gerechnet wird auf zwei flachen Karten (x, z in Metern), gezeichnet auf einer Kugel mit Radius R:
     Nordhälfte: Mitte = 0/0, Zoo bei +Z.   Südhälfte: Mitte = 1000/0 (x > 500 heißt Süden).
   Ränder rechnet ix() selbst um. Was sich bewegt, läuft am besten als Einheitsvektor n über die
   Kugel (w.geh) und holt sich mit w.zu(n) die Kartenkoordinaten.
   Die Insel wächst in 15 Schritten (w.wachse), bis Land den ganzen Planeten bedeckt.

   const w = Insel.baue(scene);
   w.ort(x, z)                  // {pos, quat, h}: Platz und Aufrichtung auf der Kugel
   w.hoehe(x, z)                // Bodenhöhe in Metern, unter 0 steht Wasser
   w.region(x, z)               // 'wald','bambus','dschungel','wueste','savanne','eis','vulkan','zauber','zoo','meer'
   w.begehbar(x, z)             // false bei Wasser, Lava, Häusern, Zäunen, Stämmen
   w.gehege()                   // [{id, biom, x, z, w, d, rot}] fertige Gehege im Zoo
   w.bauten                     // alle Bauten, auch die Auffangstation
   w.geh(n, f, meter)           // Einheitsvektor n samt Blickrichtung f über die Kugel schieben
   w.zu(n)                      // [x, z] zu einem Einheitsvektor
   w.passt(x, z, {zoo, tief})   // darf etwas Bewegtes hier hin? Bäume zählen nicht
   w.orte                       // benannte Gebiete im Neuland: [{id, q (Bereich), name, text, x, z, s}], wächst mit
   w.ortAn(x, z)                // Gebiet im Neuland an dieser Stelle oder null
   w.imZoo(x, z)                // gehört diese Stelle schon zum Zoo?
   w.kandidaten()               // Grundstücke, die als Nächstes dazukommen können; w.oeffne(id) nimmt eins dazu
   w.zooAnteil()                // 0 bis 1: wie viel vom Planeten Zoo ist
   w.wachse(1)                  // nächster Wachstumsschritt, w.wuchs steht zwischen 0 und 15
*/
(function (g) {
'use strict';
const T3 = g.THREE, B = g.Bauten, { hash, rausch, mix } = g.ZooTiere.bau;
const { PI, sin, cos, abs, min, max, hypot, floor, round, sqrt, atan2, exp } = Math, TAU = PI*2, GRAD = PI/180;
const clamp = (v, a = 0, b = 1) => v < a ? a : v > b ? b : v, lerp = (a, b, t) => a + (b - a)*t, glatt = (a, b, v) => { v = clamp((v - a)/(b - a)); return v*v*(3 - 2*v); };
const R = 140, N = 448, HALB = 224, HS = .5, TIEF = -12, NN = N*N, GES = NN*2, SUED = 1000, AEQ = R*PI/2;
const ALT = 256, AH = 128, VERS = HALB - AH; // Urinsel: eigenes 256er-Raster in der Mitte der Nordhälfte

/* ---------- Karte <-> Kugel ---------- */
const OBEN = new T3.Vector3(0, 1, 0), KIPP = new T3.Quaternion(1, 0, 0, 0), vn = new T3.Vector3(), qy = new T3.Quaternion();
const punkt = (x, z, h, v = new T3.Vector3()) => { let s = 1; if (x > 500) { x -= SUED; s = -1; } const r = hypot(x, z), k = r < 1e-5 ? 1/R : sin(r/R)/r; return v.set(x*k*(R + h), s*cos(r/R)*(R + h), s*z*k*(R + h)); };
const flach = p => { const l = p.length(), s = p.y < 0 ? -1 : 1, r = Math.acos(clamp(s*p.y/l, -1, 1))*R, q = hypot(p.x, p.z) || 1; return [p.x/q*r + (s < 0 ? SUED : 0), s*p.z/q*r, l - R]; };
const dreh = (x, z, ry = 0, q = new T3.Quaternion()) => { punkt(x, z, 0, vn).normalize(); if (x > 500) { vn.y = -vn.y; vn.z = -vn.z; q.setFromUnitVectors(OBEN, vn).premultiply(KIPP); } else q.setFromUnitVectors(OBEN, vn); return ry ? q.multiply(qy.setFromAxisAngle(OBEN, ry)) : q; };
const ix = (x, z) => { let s = 0; if (x > 500) { x -= SUED; s = 1; } const rr = x*x + z*z; if (rr > AEQ*AEQ) { const r = sqrt(rr), f = (2*AEQ - r)/r; x *= f; z *= -f; s ^= 1; } const i = floor(x + HALB), j = floor(z + HALB); return i < 0 || j < 0 || i >= N || j >= N ? -1 : s*NN + i + j*N; };
const mitte = k => { const s = k >= NN, m = s ? k - NN : k; return [m % N - HALB + .5 + (s ? SUED : 0), floor(m/N) - HALB + .5]; };
const bogen = (x, z) => x > 500 ? 2*AEQ - hypot(x - SUED, z) : hypot(x, z); // Meter bis zum Nordpol

/* ---------- Boden-Arten und Bereiche ---------- */
// [hell, dunkel, Erde, Punkte, Punktanteil]
const BODEN = {
  wald: [0x6fb552, 0x5da348, 0x8a5f3c, 0xf4f0c0, .006], bambus: [0x93d066, 0x7fbf57, 0x8f6644, 0xffb9d2, .02], dschungel: [0x4fa65a, 0x3f924e, 0x7a5236, 0xff9a4a, .008],
  wueste: [0xf4d596, 0xe9c17c, 0xc98a56, 0xfae3b2, .05], savanne: [0xdcc662, 0xcbb24d, 0xa56a3d, 0xe8d67e, .06], eis: [0xf4faff, 0xdcecfa, 0x8fc3ee, 0xffffff, .05],
  vulkan: [0x7d6a62, 0x6a5853, 0x57403e, 0x9a8478, .05], zauber: [0xb2e69a, 0x9cd68c, 0x8a6a9a, 0xffc4f2, .07], strand: [0xf6e2ae, 0xebd197, 0xc9a56c, 0xfff2cc, .03],
  meer: [0xe4d29c, 0xd4bd86, 0xb99c6c, 0xff9a8a, .012], weg: [0xe6cf9f, 0xd8bd88, 0xa88458, 0xc9ab76, .12], platz: [0xf0dfba, 0xdfc798, 0xb39468, 0xffffff, .02], erde: [0xb98658, 0xa97849, 0x8a5f3c, 0xcf9f70, .06],
  fels: [0xa59a92, 0x938881, 0x7a6f6a, 0xbdb3aa, .05], lava: [0xff8a2a, 0xff5a1e, 0x8f2f24, 0xffd24a, .2], zoo: [0x8fd268, 0x7fc45a, 0x9a6b45, 0xb6ea90, .05], gletscher: [0xbfe4fb, 0xa4d5f6, 0x7cbdea, 0xffffff, .08] };
const BN = Object.keys(BODEN), BI = Object.fromEntries(BN.map((k, i) => [k, i]));
const REGION = {
  wald: { name: 'Wald', bau: 'Dichter Mischwald mit See und Lichtung', tag: [-10, -2], sicht: [0, 8], o: '#d7f2cf', akz: '#2f7a45' },
  savanne: { name: 'Savanne', w: -53, bau: 'Weites Gras, Wasserloch und Affenbrotbaum', tag: [-52, 47], sicht: [-59, 41], o: '#d2efff', akz: '#8a6414' },
  wueste: { name: 'Wüste', w: -92, bau: 'Dünen, Felsbogen und eine Oase', tag: [-84, 2], sicht: [-74, 0], o: '#ffe2c4', akz: '#a8502c' },
  vulkan: { name: 'Vulkan', w: -134, bau: 'Feuerberg mit Lavastrom bis ins Meer', tag: [-56, -64], sicht: [-50, -48], o: '#ffd9c2', akz: '#8f2f24' },
  eis: { name: 'Eisland', w: 180, bau: 'Gletscher, Schneetannen und Iglu', tag: [12, -86], sicht: [4, -70], o: '#f1f9ff', akz: '#2857ad' },
  zauber: { name: 'Zauberhain', w: 138, bau: 'Kristalle, Riesenpilze und schwebende Inseln', tag: [50, -50], sicht: [52, -52], o: '#fbe6ff', akz: '#7a3cb8' },
  bambus: { name: 'Bambushain', w: 99, bau: 'Bambus, Kirschblüten und ein Torbogen am Teich', tag: [86, -20], sicht: [72, -6], o: '#d9f3df', akz: '#b9481f' },
  dschungel: { name: 'Dschungel', w: 58, bau: 'Urwaldriesen rund um einen alten Tempel', tag: [60, 28], sicht: [62, 40], o: '#ffeab0', akz: '#23704a' },
  zoo: { name: 'Zoo', bau: 'Hier stellst du deine Tiere aus', sicht: [0, 78], o: '#d2efff', akz: '#2d5fae' } };
const RING = ['savanne', 'dschungel', 'bambus', 'zauber', 'eis', 'vulkan', 'wueste'];
const GRENZE = [[-72, 'savanne'], [-113, 'wueste'], [-157, 'vulkan']], GRENZO = [[79, 'dschungel'], [119, 'bambus'], [158, 'zauber']];

/* ---------- Zoo-Grundstücke: 3 x 3 Parzellen zu 22 m ---------- */
const ZX = -33, ZZ = 40, ZP = 22;
const parzelle = (x, z) => { const c = floor((x - ZX)/ZP), r = floor((z - ZZ)/ZP); return c < 0 || r < 0 || c > 2 || r > 2 ? -1 : c + r*3; };
const parzMitte = p => [ZX + (p % 3 + .5)*ZP, ZZ + (floor(p/3) + .5)*ZP];
const START = [3, 4, 7];
/* Der ganze Planet ist in Grundstücke zu 22 x 22 m geteilt, im selben Raster wie der erste Zoo. 0 bis 8 ist der alte Zoo,
   danach folgt der Rest. Am Äquator schneidet die Straße die Grundstücke ab; kleine Reste gehören zum Nachbarn. */
const PZ = new Int16Array(GES).fill(-1), PARZ = [], SEG = [];
(() => {
  const roh = new Map(), vonZ = (S, x, z) => { if (hypot(x, z) > AEQ) return -1; return PZ[S*NN + floor(x + HALB) + floor(z + HALB)*N]; };
  const hol = (S, c, r) => { const k = S + '_' + c + '_' + r; let i = roh.get(k); if (i === undefined) { roh.set(k, i = PARZ.length); PARZ.push({ S, k: [], nb: new Set() }); } return i; };
  for (let p = 0; p < 9; p++) hol(0, p % 3, floor(p/3));
  for (let S = 0; S < 2; S++) for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) { const x = i - HALB + .5, z = j - HALB + .5; if (hypot(x, z) > AEQ) continue; const k = S*NN + i + j*N, p = hol(S, floor((x - ZX)/ZP), floor((z - ZZ)/ZP)); PZ[k] = p; PARZ[p].k.push(k); }
  for (const P of [...PARZ].sort((a, b) => a.k.length - b.k.length)) { if (P.k.length >= 210) break; const n = new Map(); for (const k of P.k) for (const d of [1, -1, N, -N]) { const q = PZ[k + d]; if (q >= 0 && PARZ[q] !== P && PARZ[q].S === P.S) n.set(q, (n.get(q) || 0) + 1); } let b = -1, bw = 0; for (const [q, c] of n) if (c > bw) { bw = c; b = q; } if (b < 0) continue; for (const k of P.k) { PZ[k] = b; PARZ[b].k.push(k); } P.k = []; }
  { const neu = new Int16Array(PARZ.length).fill(-1), L = PARZ.filter(P => P.k.length); PARZ.forEach((P, i) => { neu[i] = L.indexOf(P); }); for (let k = 0; k < GES; k++) if (PZ[k] >= 0) PZ[k] = neu[PZ[k]]; PARZ.length = 0; PARZ.push(...L); }
  for (const P of PARZ) { let x = 0, z = 0, f = 0; for (const k of P.k) { const [a, b] = mitte(k), u = a - P.S*SUED, r = hypot(u, b) || 1; x += u; z += b; f += sin(r/R)*R/r; } P.x = x/P.k.length + P.S*SUED; P.z = z/P.k.length; P.fl = f/(4*PI*R*R); }
  // Grenzstücke zu 2 m: zwischen den Grundstücken und rund um den Äquator
  const dazu = (x, z, ry, a, b, l, nx, nz, eq) => { if (a < 0 || b < 0 || a === b) return; SEG.push({ x, z, ry, a, b, l, nx, nz, eq, i: SEG.length }); PARZ[a].nb.add(b); PARZ[b].nb.add(a); };
  for (let S = 0; S < 2; S++) for (let g0 = -14; g0 <= 14; g0++) for (let i = -160; i < 160; i++) { const l = ((i % 11) + 11) % 11; { const x = ZX + g0*ZP, z = ZZ + i*2 + 1; dazu(x + S*SUED, z, PI/2, vonZ(S, x - .5, z), vonZ(S, x + .5, z), l, 1, 0); } { const z = ZZ + g0*ZP, x = ZX + i*2 + 1; dazu(x + S*SUED, z, 0, vonZ(S, x, z - .5), vonZ(S, x, z + .5), l, 0, 1); } }
  for (let i = 0; i < 440; i++) { const a = i/440*TAU, r = AEQ - 1.6; dazu(sin(a)*AEQ, cos(a)*AEQ, a, vonZ(0, sin(a)*r, cos(a)*r), vonZ(1, sin(a)*r, -cos(a)*r), i % 11, 0, 0, a + 1e-9); }
})();

/* ---------- Form der Insel ---------- */
const umriss = a => 103 + sin(a*3 + .6)*4 + sin(a*5 + 2)*3 + sin(a*9)*1.4 + 13*exp(-((a/.42)**2)) - 7*exp(-(((abs(a) - .72)/.1)**2));
const TEICH = [[9, -9, 10, 2.5], [-62, 47, 8, 1.5], [-82, 6, 6.5, 1.5], [79, -14, 8, 1.5], [43, -66, 6, 1.5], [60, 60, 5.5, 1.5], [12, -88, 6, 2]];
const INSELN = [[104, -102, 9], [-108, 98, 10], [106, 100, 8], [-106, -106, 7]];
const VULKAN = [-58, -55], GLETSCHER = [-4, -80];
const flussX = z => 0; // Platzhalter für spätere Flüsse
function fluss(x, z) { // vom Waldsee nach Osten zwischen Bambushain und Dschungel
  if (x < 12) return 9; const m = -9 + (x - 12)*.3 + sin(x*.09)*4; return abs(z - m) - (2 + (x - 12)*.018); }
function region(x, z) {
  const r = hypot(x, z), a0 = atan2(x, z); if (parzelle(x, z) >= 0) return 'zoo';
  if (r > umriss(a0)) return 'meer'; const n = (rausch(x*.07, 4, z*.07) - .5);
  if (r + n*16 < 35) return 'wald'; const a = a0/GRAD + n*15;
  if (a < 0) { if (a > -33 && z > 30) return 'savanne'; for (const [g0, k] of GRENZE) if (a > g0) return k; return 'eis'; }
  if (a < 33 && z > 30) return 'dschungel'; for (const [g0, k] of GRENZO) if (a < g0) return k; return 'eis';
}
/* Wege: Ring, Speichen und Stichwege zu den Wahrzeichen; < 0 heißt auf dem Weg */
const strecke = (x, z, a, b, c, d) => { const u = c - a, v = d - b, t = clamp(((x - a)*u + (z - b)*v)/(u*u + v*v)); return hypot(x - a - u*t, z - b - v*t); };
const STICH = [[0,40,0,22], [0,22,-6,10], [-6,10,-30,8], [-30,8,-56,5], [0,22,20,27], [20,27,44,34], [44,34,55,36], [-6,10,-14,-12], [-14,-12,-10,-34], [-10,-34,-3,-54], [0,37,-36,37], [-36,37,-52,36], [56,-36,44,-44]];
function weg(x, z) {
  const r = hypot(x, z), a = atan2(x, z); let d = 99;
  if (abs(a) > .78 || z < 30) d = abs(r - 55 - 3*sin(a*3)) - 1.3;
  for (const s of STICH) d = min(d, strecke(x, z, ...s) - 1.3);
  return d + (rausch(x*.4, 8, z*.4) - .5)*.8;
}
const HUEGEL = { wald: 3.4, savanne: 1.6, wueste: 3.6, vulkan: 3, eis: 3, zauber: 4.4, bambus: 3.2, dschungel: 4, zoo: 0, meer: 0 };

function erzeuge() { // die Urinsel, Schritt 0
  const roh = new Float32Array(ALT*ALT), reg = new Array(ALT*ALT), wd = new Float32Array(ALT*ALT), Gr = new Uint8Array(ALT*ALT), H = new Int16Array(ALT*ALT);
  for (let j = 0; j < ALT; j++) for (let i = 0; i < ALT; i++) {
    const k = i + j*ALT, x = i - AH + .5, z = j - AH + .5, r = hypot(x, z), u = umriss(atan2(x, z)), e = u - r + (rausch(x*.16, 2, z*.16) - .5)*5, q = reg[k] = region(x, z), w = wd[k] = weg(x, z);
    let h = e < 0 ? max(-5, -.6 + e*.24) : e < 5 ? .6 + e*.06 : 1.25 + min(1, (e - 5)/26)*.5;
    if (e > 5 && HUEGEL[q]) { let n = rausch(x*.055, 1, z*.055)*.7 + rausch(x*.13, 6, z*.13)*.3; if (q === 'wueste') n = 1 - abs(rausch(x*.05 + z*.03, 3, z*.05)*2 - 1)*1.1; if (q === 'zauber') n = floor(n*5)/4; h += HUEGEL[q]*max(0, n - .22)*1.4*glatt(5, 20, e)*glatt(.5, 9, w); }
    for (const [a, b, c] of INSELN) { const d = hypot(x - a, z - b) + (rausch(x*.3, 5, z*.3) - .5)*5; if (d < c + 9) h = max(h, (c - d)*.24 + .3); }
    roh[k] = h;
  }
  // weich machen, damit Bereichsgrenzen keine Stufen bekommen
  const t = new Float32Array(ALT*ALT); for (let p = 0; p < 2; p++) { for (let j = 2; j < ALT-2; j++) for (let i = 2; i < ALT-2; i++) { let s = 0; for (let a = -2; a <= 2; a++) for (let b = -2; b <= 2; b++) s += roh[i+a + (j+b)*ALT]; t[i + j*ALT] = s/25; } for (let k = 0; k < t.length; k++) if (roh[k] > .9) roh[k] = t[k]; }
  for (let j = 0; j < ALT; j++) for (let i = 0; i < ALT; i++) {
    const k = i + j*ALT, x = i - AH + .5, z = j - AH + .5, q = reg[k], n = rausch(x*.2, 3, z*.2); let h = roh[k], b = q;
    if (h > 0 && h < .95 && q !== 'zoo') b = q === 'eis' ? 'eis' : q === 'vulkan' ? 'vulkan' : 'strand'; if (h <= 0) b = 'meer'; if (q === 'meer' && h > .3) b = h > .9 ? 'dschungel' : 'strand';
    if (q === 'wald' && h > 3.4 && n > .6) b = 'fels';
    { // Vulkan
      const d = hypot(x - VULKAN[0], z - VULKAN[1]), a = atan2(x - VULKAN[0], z - VULKAN[1]), f = d*(1 + .07*sin(a*5) + .05*sin(a*9 + 1)); if (f < 27) { const s = 1 - f/27; h = max(h, h + 25*Math.pow(s, 1.35)); if (f < 6.4) { h = min(h, 15.5 + max(0, f - 4.6)*1.2); if (f < 5) { h = 15; b = 'lava'; } else b = 'fels'; } else if (s > .45 && n > .45) b = 'fels'; }
      const u = -(x - VULKAN[0])*.93 + (z - VULKAN[1])*.37, v = -(x - VULKAN[0])*.37 - (z - VULKAN[1])*.93, m = sin(u*.22)*2.2; if (u > 4 && abs(v - m) < 1.7 && h > -.5) { b = 'lava'; h = max(.5, h - (abs(v - m) < 1 ? 1 : .5)); } else if (u > 4 && abs(v - m) < 2.8 && h > 0) b = 'fels'; }
    { const d = hypot((x - GLETSCHER[0])*.82, z - GLETSCHER[1]) + (rausch(x*.18, 7, z*.18) - .5)*9; if (d < 22 && h > .4) { const s = 1 - d/22; h += floor(s*19*(.75 + n*.5)/2)*1.6; if (s > .12 && n > .5) b = 'gletscher'; } }
    const w = wd[k]; let nass = 0; if (q !== 'zoo') { for (const [a, c, r, tf] of TEICH) { const d = r - hypot(x - a, z - c) + (rausch(x*.28, 4, z*.28) - .5)*3.4; if (d > 0) { h = min(h, -.5 - min(tf, d*.5)); nass = 1; } else if (d > -3.2) { h = min(h, .6 + max(0, -d - .6)*.45); if (d > -1.8) b = q === 'eis' ? 'eis' : 'strand'; } }
      const d = fluss(x, z); if (x > 12 && h > -.4) { if (d < 0) { h = min(h, -1); nass = 1; } else if (d < 4) { h = min(h, .6 + max(0, d - .6)*.6); if (d < 1.2) b = 'strand'; } } if (nass) b = 'meer'; }
    if (w < 0 && h > 0 && b !== 'lava' && q !== 'zoo') { b = 'weg'; h = max(.5, h); }
    if (q === 'zoo') { const p = parzelle(x, z), fest = START.includes(p); h = 1.5; b = 'zoo'; if (!fest) { const rn = min(x - ZX - (p % 3)*ZP, ZX + (p % 3 + 1)*ZP - x, z - ZZ - floor(p/3)*ZP, ZZ + (floor(p/3) + 1)*ZP - z), m = (rausch(x*.17, 11, z*.17)*.75 + rausch(x*.4, 12, z*.4)*.25 - .5)*glatt(0, 5, rn); h += m*7; b = n > .62 ? 'erde' : 'wald'; h = max(.5, h); if (p === 1 && abs(x) < 3.4) h = 1.5; }
      if (abs(x) < 2) b = h === 1.5 ? 'weg' : b; if (p === 4 && z > 65 && z < 69 || p === 3 && x > -31 && z > 65 && z < 69) b = 'weg'; if (hypot(x, z - 92) < 8.4) b = 'platz'; if (z > 98 && abs(x) < 4) b = 'platz'; }
    else { const dz = max(ZX - x, x + ZX, ZZ - z, z - ZZ - 3*ZP); if (dz < 7 && h > .4) h = lerp(1.5, h, glatt(0, 7, dz)); if (z > 106 && abs(x) < 4 && h > 0) { b = 'platz'; } }
    H[k] = round(h/HS); if (H[k] === 0) H[k] = h > 0 ? 1 : -1; Gr[k] = BI[b];
  }
  return { H, G: Gr, reg };
}

/* ---------- Wachstum: in 15 Schritten vom Eiland bis zum ganzen Planeten ---------- */
const MAXW = 15, RAD = Array.from({ length: MAXW + 1 }, (_, g) => g === MAXW ? 2*AEQ + 60 : R*Math.acos(cos(103/R)*(1 - g/MAXW) - g/MAXW)); // jeder Schritt bringt gleich viel Fläche
const kueste = (a, g) => { if (!g) return umriss(a); const f = min(1, sin(min(RAD[g]/R, PI - .2))*1.2); return max(umriss(a) + 5, RAD[g] + f*(sin(a*3 + g*.7)*4 + sin(a*5 + 2)*2.4 + sin(a*9 + g)*1.3)); };
const rk = (p, m, s = 0) => rausch(p.x*R*m + s, p.y*R*m + s, p.z*R*m - s); // Rauschen auf der Kugel, ohne Naht
const MERID = [0, 1.2, 2.3, -1.2, -2.3], NORM = a => { a = (a + PI) % TAU; return (a < 0 ? a + TAU : a) - PI; };
function weg2(p, s, a) { // Straßen im Neuland: Äquator, zwei Ringe, fünf Meridiane, Platz am Südpol
  let d = min(abs(s - 137 - 5*sin(a*3)) - 1.5, abs(s - 304 - 6*sin(a*4)) - 1.5); const u = sin(s/R)*R;
  if (s > 100 && s < 428) for (const m of MERID) d = min(d, abs(NORM(a - m - sin(s*.03 + m)*.12))*u - 1.5);
  return min(d + (rk(p, .4) - .5)*.8, abs(s - AEQ) - 2.2); }
// Bereiche jenseits der Urinsel: 30 Keimpunkte, jeder mit Landschaft, Teich und Wahrzeichen
const KEIM = (() => { const L = [], F = ['dschungel', 'eis', 'wueste', 'zauber', 'savanne', 'bambus', 'vulkan', 'wald'], M = 30, Z = { wueste: 'bogen', savanne: 'baobab', bambus: 'torii', dschungel: 'tempel', eis: 'iglu', zauber: 'schwebe' };
  const frei = (n, r) => { const s = Math.acos(clamp(n.y, -1, 1))*R, a = atan2(n.x, n.z); return s > 150 + r && abs(s - AEQ) > r + 8 && s < 2*AEQ - 14 - r && weg2(n, s, a) > r + 1.5; };
  for (let i = 0; i < M; i++) { const y = .42 - (i + .5)/M*1.38, q = sqrt(1 - y*y), a = i*2.39996, n = new T3.Vector3(sin(a)*q, y, cos(a)*q), K = { n, q: F[(i*3 + floor(i/8)) % 8], teile: [] }; L.push(K);
    const such = (r, v, ab = []) => { for (let d = v; d < 40; d += 3) for (let j = 0; j < 12; j++) { const w = j/12*TAU + i, t = new T3.Vector3(cos(w), 0, sin(w)); t.addScaledVector(n, -t.dot(n)).normalize(); const m = n.clone().multiplyScalar(cos(d/R)).addScaledVector(t, sin(d/R)).normalize(); if (frei(m, r) && ab.every(o => o.n.angleTo(m)*R > o.r + r + 2)) return m; } return null; };
    const dazu = (typ, r, v, o) => { const m = such(r, v, K.teile); if (m) K.teile.push({ typ, n: m, r, ...o }); };
    if (K.q === 'vulkan') dazu('kegel', 19, 0); if (K.q === 'eis') dazu('gletscher', 17, 0); if (Z[K.q]) dazu('bau', K.q === 'dschungel' ? 8 : 6, 4, { z: Z[K.q] }); if (K.q === 'zauber') dazu('bau', 5, 12, { z: 'schwebe', dh: 12 }); if (K.q !== 'vulkan') dazu('teich', K.q === 'wald' ? 10 : 6.5, 10); }
  return L; })();
// Jedes Gebiet im Neuland hat einen eigenen Namen. Am Ende steht, was dort wächst.
const NAMEN = { wald: ['Eichenwald', 'Finsterwald', 'Pilzwald', 'Seenwald'], savanne: ['Goldsavanne', 'Dornsavanne', 'Windsavanne', 'Abendsavanne'], wueste: ['Salzwüste', 'Glutwüste', 'Steinwüste', 'Kaktuswüste'], eis: ['Frostland', 'Polarland', 'Schneeland', 'Nordlichtland'],
  vulkan: ['Donnervulkan', 'Aschevulkan', 'Rauchvulkan', 'Drachenvulkan'], zauber: ['Sternenhain', 'Kristallhain', 'Feenhain', 'Mondhain'], bambus: ['Pandahain', 'Jadehain', 'Kirschblütenhain'], dschungel: ['Nebeldschungel', 'Lianendschungel', 'Regendschungel'] };
const DABEI = { kegel: 'Feuerberg', gletscher: 'Gletscher', bogen: 'Felsbogen', baobab: 'Affenbrotbaum', torii: 'Torbogen', tempel: 'Tempel', iglu: 'Iglu', schwebe: 'schwebender Insel', teich: 'Teich' };
{ const n = {}; [...KEIM].sort((a, b) => b.n.y - a.n.y).forEach(K => { const i = n[K.q] = (n[K.q] || 0) + 1; K.name = NAMEN[K.q][i - 1] || REGION[K.q].name + ' ' + (i + 1); }); KEIM.forEach((K, i) => K.i = i); }
const WAHR2 = KEIM.flatMap((K, i) => K.teile.filter(t => t.typ === 'bau').map(t => { const [x, z] = flach(t.n); return [t.z, round(x), round(z), i*1.3, t.z === 'schwebe' ? t.dh || 8 : 0, 1]; })).concat([['weltenbaum', SUED, 0, 0, 0, 1]]);
const ECKEN = [-157, -113, -72, 0, 79, 119, 158];
const bester = { q: '', rand: 0, a: null, b: null };
function region2(p, x, z, s, a) {
  const n = rk(p, .07, 4) - .5, o = bester; o.a = o.b = null; const g = s + n*24 - 150;
  if (g < 0) { const nn = (rausch(x*.07, 4, z*.07) - .5)*15, w = a/GRAD + nn; o.q = 'eis'; if (w < 0) { for (const [g0, k] of GRENZE) if (w > g0) { o.q = k; break; } } else for (const [g0, k] of GRENZO) if (w < g0) { o.q = k; break; } let d = 99; for (const e of ECKEN) d = min(d, abs(w - e)); o.rand = min(d*GRAD*sin(s/R)*R, -g); return o; }
  const v = rk(p, .045, 9)*.16 - .08, v2 = rk(p, .045, 31)*.16 - .08, X = p.x + v, Y = p.y + v2, Z = p.z - v; let d1 = -9, d2 = -9; for (const K of KEIM) { const d = X*K.n.x + Y*K.n.y + Z*K.n.z; if (d > d1) { d2 = d1; o.b = o.a; d1 = d; o.a = K; } else if (d > d2) { d2 = d; o.b = K; } }
  o.q = o.a.q; o.rand = min(g, (Math.acos(clamp(d2, -1, 1)) - Math.acos(clamp(d1, -1, 1)))*R*.5); return o; }
const SEE = [168, -9 + 156*.3 + sin(168*.09)*4, 13], ende = { h: 0, b: '', q: '', i: -1 }, np = new T3.Vector3();
/* Ein Feld der gewachsenen Insel. alt = [Höhe, Boden, Bereich, Abstand zur alten Küste] oder null */
function neuFeld(x, z, g, alt) {
  const p = punkt(x, z, 0, np).multiplyScalar(1/R), s = bogen(x, z), a = atan2(p.x, p.z), nord = x < 500, o = ende; o.i = -1;
  if (alt && (alt[3] > 14 || alt[0] > 5 || alt[2] === 'zoo' || alt[0] < 0 && alt[3] > 3 || alt[1] === 'lava')) { o.h = alt[0]*HS; o.b = alt[1]; o.q = alt[2]; return o; }
  const e = kueste(a, g) - s + (rk(p, .16) - .5)*5; if (e < 0 && alt && alt[0] > 0) { o.h = alt[0]*HS; o.b = alt[1]; o.q = alt[2]; return o; }
  const r = region2(p, x, z, s, a), q = r.q, w = weg2(p, s, a), n = rausch(x*.2, 3, z*.2), ae = abs(s - AEQ); let h = e < 0 ? max(-5, -.6 + e*.24) : e < 5 ? .6 + e*.06 : 1.25 + min(1, (e - 5)/26)*.5, b = q;
  o.q = e < 0 ? 'meer' : q; o.i = e > 0 && r.a ? r.a.i : -1;
  if (e > 5) { let m = rausch(x*.055, 1, z*.055)*.7 + rausch(x*.13, 6, z*.13)*.3; if (q === 'wueste') m = 1 - abs(rausch(x*.05 + z*.03, 3, z*.05)*2 - 1)*1.1; h += HUEGEL[q]*max(0, m - .22)*1.5*glatt(5, 20, e)*glatt(.5, 9, w)*glatt(0, 8, r.rand); }
  if (alt) h = lerp(h, alt[0]*HS, glatt(2, 14, alt[3]));
  if (h > 0 && h < .95) b = q === 'eis' || q === 'vulkan' ? q : 'strand'; if (q === 'wald' && h > 3.6 && n > .6) b = 'fels';
  if (nord && x < -20 && z < -20) { // Ausläufer des ersten Vulkans und sein Lavastrom
    const dx = x - VULKAN[0], dz = z - VULKAN[1], d = hypot(dx, dz), a = atan2(dx, dz), f = d*(1 + .07*sin(a*5) + .05*sin(a*9 + 1)); if (f < 27) { const s = 1 - f/27; h = max(h, h + 25*Math.pow(s, 1.35)); }
    const u = -dx*.93 + dz*.37, v = -dx*.37 - dz*.93, m = sin(u*.22)*2.2, l = u > 62 ? hypot(u - 62, v - m) - 6 : min(abs(v - m) - 1.7, hypot(u - 62, v - m) - 6); if (u > 4 && h > -.5) { if (l < 0) { b = 'lava'; h = max(.5, h - .5); } else if (l < 1.3 && h > 0) b = 'fels'; } }
  for (const K of [r.a, r.b]) if (K) for (const t of K.teile) { const d = sqrt(max(0, 2 - 2*p.dot(t.n)))*R; if (d > t.r*1.5 + 9 || e < 3) continue;
    if (t.typ === 'kegel') { const f = d*(.9 + rk(p, .12, 3)*.25); if (f < 19) { const c = 1 - f/19; h += 17*Math.pow(c, 1.35)*glatt(3, 18, e); if (f < 4.4 && e > 16) { h = f < 3.4 ? 10.5 : min(h, 11.5); b = f < 3.4 ? 'lava' : 'fels'; } else if (c > .4 && n > .45) b = 'fels'; } }
    else if (t.typ === 'gletscher') { const f = d + (rk(p, .18, 7) - .5)*9; if (f < 17) { const c = 1 - f/17; h += floor(c*15*(.75 + n*.5)/2)*1.6*glatt(3, 18, e); if (c > .12 && n > .5) b = 'gletscher'; } }
    else if (t.typ === 'bau') h = lerp(1.9, h, glatt(t.r - 1, t.r + 5, d)); 
    else { const f = t.r - d + (rk(p, .28, 4) - .5)*3.4; if (f > 0) { h = min(h, -.5 - min(1.5, f*.5)); b = 'meer'; } else if (f > -3.2) { h = min(h, .6 + max(0, -f - .6)*.45); if (f > -1.8) b = q === 'eis' ? 'eis' : 'strand'; } } }
  if (nord && x > 12) { const f = min(x < SEE[0] ? fluss(x, z) : 9, hypot(x - SEE[0], z - SEE[1]) - SEE[2] + (rk(p, .28, 4) - .5)*3.4); if (h > -.4) { if (f < 0) { h = min(h, -1); b = 'meer'; } else if (f < 4) { h = min(h, .6 + max(0, f - .6)*.6); if (f < 1.2) b = 'strand'; } } }
  if (e > 3 && ae < 9 && b !== 'meer') { h = lerp(1.5, h, glatt(2.6, 9, ae)); if (h >= .95 && b === 'strand') b = q; }
  if (s > 2*AEQ - 17 && e > 3) { h = lerp(1.5, h, glatt(9, 16, 2*AEQ - s)); if (s > 2*AEQ - 9) b = 'platz'; }
  if (w < 0 && h > 0 && b !== 'lava' && b !== 'platz') { b = 'weg'; h = max(.5, h); }
  if (nord && z > 30 && z < 124) { const dz = max(ZX - x, x + ZX, ZZ - z, z - ZZ - 3*ZP); if (dz < 7 && h > .4) h = lerp(1.5, h, glatt(0, 7, dz)); if (z > 106 && z < 119 && abs(x) < 4 && h > 0) b = 'platz'; }
  if (h <= 0) b = 'meer'; o.h = h; o.b = b; return o;
}


/* ---------- Bepflanzung ---------- */
const WUCHS = { // [Art, Dichte, Größe, Streuung]
  wald: [['baum',.055,1],['eiche',.03,1],['tanne',.05,1],['busch',.02,1],['farn',.02,1],['pilz',.008,1],['stamm',.004,1],['stumpf',.004,1],['fels',.006,.9],['blume',.01,1]],
  bambus: [['bambus',.05,1],['kirsche',.016,1],['fels',.005,1],['farn',.014,1],['blume',.02,1]],
  dschungel: [['urwald',.028,1],['palme',.024,1],['farn',.05,1.2],['busch',.03,1.2],['blume',.008,1]],
  wueste: [['kaktus',.012,1],['rotfels',.005,1],['halm',.006,.8],['knochen',.0011,1]],
  savanne: [['akazie',.0085,1],['halm',.055,1],['fels',.004,1],['busch',.004,.9]],
  eis: [['schneetanne',.02,1],['eis',.011,1],['fels',.003,.9]],
  vulkan: [['kohlbaum',.013,1],['basalt',.012,1],['fels',.006,1]],
  zauber: [['zauberbaum',.024,1],['kristall',.013,1],['riesenpilz',.014,1],['blume',.035,1],['pilz',.02,1]],
  zoo: [['baum',.03,.9],['tanne',.02,.9],['busch',.03,1],['fels',.016,.9],['stumpf',.01,1],['blume',.02,1]], meer: [['palme',.05,1],['busch',.03,1]] };
const PFLANZ = { wald: ['baum','tanne','eiche'], bambus: ['bambus','kirsche','bambus'], dschungel: ['urwald','palme','farn'], wueste: ['kaktus','kaktus','rotfels'], savanne: ['akazie','halm','busch'], eis: ['schneetanne','schneetanne','eis'], vulkan: ['kohlbaum','basalt'], zauber: ['zauberbaum','riesenpilz','kristall'], zoo: ['baum','kirsche','busch'], meer: ['palme'] };
// Gehege-Ausstattung: [Art, x, z] von -1 bis 1
const DEKO = { bambus: [['bambus',-.62,-.6],['bambus',.6,-.66],['farn',-.5,.3],['kirsche',.62,.2]], dschungel: [['palme',-.6,-.6],['farn',.6,-.6],['busch',.6,.3],['farn',-.62,.35]], wueste: [['kaktus',-.6,-.55],['rotfels',.55,-.55],['halm',.6,.45]], savanne: [['akazie',-.5,-.5],['halm',.55,-.6],['halm',-.6,.5],['fels',.6,.3]], eis: [['eis',-.58,-.58],['schneetanne',.6,-.6],['eis',.62,.35]], vulkan: [['basalt',-.56,-.56],['kohlbaum',.58,-.55],['fels',.6,.4]], zauber: [['riesenpilz',-.56,-.56],['kristall',.58,-.58],['blume',.5,.4],['blume',-.55,.4]] };
const WAHR = [['eingang',0,105,0],['torii',66,-20,.9],['tempel',68,44,-1.1],['bogen',-66,-14,.5],['baobab',-70,32,0],['iglu',22,-72,.4],['schwebe',62,-58,.6,9],['schwebe',50,-74,2,13,.7],['schwebe',74,-46,4,12,.6],['regenbogen',58,-66,-.5,1]];

/* ================================================================= */
function baue(szene, o = {}) {
  const w = { R, N, stand: { offen: new Set(START) }, bauten: [], wurzel: new T3.Group(), beiAenderung: null, wuchs: 0 }; szene.add(w.wurzel);
  const ur = erzeuge(), H = new Int16Array(GES).fill(-10), G = new Uint8Array(GES).fill(BI.meer), reg = new Array(GES).fill('meer'), fest = new Int16Array(GES).fill(-1), dinge = [], zelle = new Int32Array(GES).fill(-1), natK = new Int32Array(GES).fill(-1);
  for (let j = VERS - 20; j < N - VERS + 20; j++) for (let i = VERS - 20; i < N - VERS + 20; i++) { const k = i + j*N, a = i - VERS, b = j - VERS; if (a >= 0 && b >= 0 && a < ALT && b < ALT) { const q = a + b*ALT; H[k] = ur.H[q]; G[k] = ur.G[q]; reg[k] = ur.reg[q]; } else { const x = i - HALB + .5, z = j - HALB + .5; H[k] = min(-1, round(max(-5, -.6 + (umriss(atan2(x, z)) - hypot(x, z))*.24)/HS)); } }
  const H0 = H.slice(), G0 = G.slice();
  w.H = H; w.G = G; w.BN = BN; w.zelle = ix; w.mitte = mitte; w.bogen = bogen; w.radius = () => RAD[w.wuchs];
  w.hoehe = (x, z) => { const k = ix(x, z); return k < 0 ? -5 : H[k]*HS; }; w.region = (x, z) => { const k = ix(x, z); return k < 0 ? 'meer' : reg[k]; }; w.parzelle = (x, z) => { const k = ix(x, z); return k < 0 ? -1 : PZ[k]; }; w.parzMitte = p => [PARZ[p].x, PARZ[p].z]; w.parzZahl = PARZ.length;
  const pz = k => k < 0 ? -1 : PZ[k], wildAlt = p => p >= 0 && p < 9 && !w.stand.offen.has(p); // eines der neun ersten Grundstücke, noch abgesteckt
  w.imZoo = (x, z) => w.stand.offen.has(pz(ix(x, z)));
  let kand = null; w.kandidaten = () => { if (kand) return kand; kand = new Set(); const off = w.stand.offen; for (const p of off) for (const q of PARZ[p].nb) { if (off.has(q) || kand.has(q)) continue; const P = PARZ[q], a = P.S ? atan2(P.x - SUED, -P.z) : atan2(P.x, P.z); let n = 0; for (const k of P.k) if (H[k] > 0) n++; if (q < 9 || n > P.k.length*.4 || kueste(a, w.wuchs) - bogen(P.x, P.z) > 8) kand.add(q); } return kand; };
  w.zooAnteil = () => { if (w.stand.offen.size >= PARZ.length) return 1; let f = 0; for (const p of w.stand.offen) f += PARZ[p].fl; return min(.999, f); };

  w.punkt = punkt; w.dreh = dreh; w.flach = flach; w.zu = n => flach(n);
  const ga = new T3.Vector3(); w.geh = (n, f, m) => { const c = cos(m/R), q = sin(m/R); ga.copy(n); n.multiplyScalar(c).addScaledVector(f, q).normalize(); f.multiplyScalar(c).addScaledVector(ga, -q); f.addScaledVector(n, -f.dot(n)).normalize(); };
  w.ort = (x, z, ry = 0) => { const h = w.hoehe(x, z); return { pos: punkt(x, z, h), quat: dreh(x, z, ry), h }; };
  const sp = new T3.Vector3();
  w.strahl = ray => { // Blickstrahl auf den Boden -> {x, z, k, h}
    const b = ray.origin.dot(ray.direction), c = ray.origin.lengthSq() - (R + 32)**2, d = b*b - c; if (d < 0) return null; let t = max(0, -b - sqrt(d)), v = 0;
    for (let s = 0; s < 900; s++) { ray.at(t, sp); const [x, z, h] = w.flach(sp), b = max(w.hoehe(x, z), -.1), u = h - b; if (u < .04) return { x, z, h: b, k: ix(x, z) }; v = max(.06, min(u*.35, 3)); t += v; if (h > 60 && s > 30) return null; } return null; };

  /* ---------- Landschaft: grobe Stücke für die Ferne, feine in der Nähe ---------- */
  const tex = (() => { const k = document.createElement('canvas'); k.width = k.height = 64; const c = k.getContext('2d'), d = c.createImageData(64, 64); for (let i = 0; i < 4096; i++) { const x = i % 64, y = i >> 6, v = 255*(.9 + .1*hash(x, 3, y) - (hash(x >> 1, 5, y >> 1) > .9 ? .06 : 0)); d.data[i*4] = d.data[i*4+1] = d.data[i*4+2] = v; d.data[i*4+3] = 255; } c.putImageData(d, 0, 0); const t = new T3.CanvasTexture(k); t.wrapS = t.wrapT = T3.RepeatWrapping; t.magFilter = T3.NearestFilter; t.minFilter = T3.LinearMipmapLinearFilter; t.colorSpace = T3.SRGBColorSpace; t.anisotropy = 4; return t; })();
  const LOCH = { uLoch: { value: new T3.Vector4(0, 0, 0, 0) }, uWelle: { value: 1e4 }, uHoch: { value: 0 } }; w.lochH = LOCH.uHoch; w.loch = LOCH.uLoch.value; w.welle = LOCH.uWelle;
  // Guckloch: was zwischen Kamera und Figur steht, wird gerastert durchsichtig. Welle: Land steigt beim Wachsen aus dem Meer.
  const loch = (m, welle) => { m.onBeforeCompile = s => { Object.assign(s.uniforms, LOCH); if (welle) s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nuniform float uWelle; varying float vHo;').replace('#include <begin_vertex>', `#include <begin_vertex>\nvHo = length(position); if (uWelle < 9000.) { float L = length(position); float bo = acos(clamp(position.y/L, -1., 1.))*${R}.; float q = clamp((bo - uWelle + 14.)/14., 0., 1.); transformed -= position/L*q*q*18.; }`);
    s.fragmentShader = s.fragmentShader.replace('#include <common>', '#include <common>\nuniform vec4 uLoch;' + (welle ? ' uniform float uHoch; varying float vHo;' : '')).replace('#include <clipping_planes_fragment>', `#include <clipping_planes_fragment>
if (uLoch.z > 0. && vViewPosition.z < uLoch.w${welle ? ' && vHo > uHoch' : ''}) { float q = length(gl_FragCoord.xy - uLoch.xy)/uLoch.z; vec2 g = floor(gl_FragCoord.xy/2.); float m = fract(dot(g, vec2(.5, .25)) + mod(g.x*g.y, 2.)*.125); if (q < 1. && m > q*q*q - .12) discard; }`); }; return m; };
  const stoff = loch(new T3.MeshLambertMaterial({ vertexColors: true, map: tex }), true), bauStoff = loch(new T3.MeshLambertMaterial({ vertexColors: true })); w.bauStoff = bauStoff;
  const E1 = N + 1, ks = new Float32Array(E1*E1), kc = new Float32Array(E1*E1); for (let j = 0; j < E1; j++) for (let i = 0; i < E1; i++) { const r = hypot(i - HALB, j - HALB); ks[i + j*E1] = r < 1e-5 ? 1/R : sin(r/R)/r; kc[i + j*E1] = cos(r/R); }
  const tc = new T3.Color(), lin = h => { tc.setHex(h); return [tc.r, tc.g, tc.b]; }, TON = BN.map(n => BODEN[n].slice(0, 4).map(lin)), ANTEIL = BN.map(n => BODEN[n][4]), LAVA = BI.lava, PLATZ = BI.platz, WEG = BI.weg;
  /* Am Äquator stoßen die zwei Karten aneinander. Jede zeichnet ein Feld über den Rand, der Saum holt sich die Werte der anderen Seite. */
  const saumA = [], saumB = [], rand = new Uint8Array(GES); for (let S = 0; S < 2; S++) for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) { const x = i - HALB + .5, z = j - HALB + .5, r = hypot(x, z); if (r <= AEQ) continue; const k = S*NN + i + j*N; rand[k] = 1; if (r < HALB + 1) { saumA.push(k); saumB.push(ix(x + S*SUED, z)); } }
  // Liegt das Gegenstück selbst noch hinter dem Äquator, nimm den nächsten echten Nachbarn, sonst bleibt dort eine Rinne
  for (let n = 0; n < saumB.length; n++) { const b = saumB[n]; if (b < 0 || !rand[b]) continue; const S = b >= NN ? 1 : 0, m = b - S*NN, i = m % N, j = floor(m/N); let best = -1, bd = 1e9;
    for (let c = -2; c <= 2; c++) for (let a = -2; a <= 2; a++) { const ii = i + a, jj = j + c; if (ii < 0 || jj < 0 || ii >= N || jj >= N) continue; const q = S*NN + ii + jj*N; if (rand[q]) continue; const d = a*a + c*c; if (d < bd) { bd = d; best = q; } } saumB[n] = best; }
  const saum = () => { for (let i = 0; i < saumA.length; i++) { const a = saumA[i], b = saumB[i]; if (b < 0) continue; H[a] = H[b]; G[a] = G[b]; reg[a] = reg[b]; } };
  const pP = [], pN = [], pC = [], pU = [], pI = [], GR = 64, KL = 32, RZ = 221.4;
  function form(S, ia, ja, gr, st) { // ein Stück Landschaft, st = Schrittweite in Feldern
    pP.length = pN.length = pC.length = pU.length = pI.length = 0; let n = 0; const off = S*NN, sg = S ? -1 : 1;
    const ho = (i, j) => i < 0 || j < 0 || i >= N || j >= N ? TIEF : H[off + i + j*N];
    const ecke = (i, j, y, nx, ny, nz, r, g0, b, u, v) => { const e = i + j*E1, f = R + y, s = ks[e], X = i - HALB, Z = j - HALB; pP.push(X*s*f, sg*kc[e]*f, sg*Z*s*f); pN.push(nx, sg*ny, sg*nz); pC.push(r, g0, b); pU.push(u, v); n++; };
    for (let j = ja; j < ja + gr; j += st) for (let i = ia; i < ia + gr; i += st) {
      const k = off + i + j*N, hk = H[k]; if (hk <= -10 && ho(i+st,j) <= -10 && ho(i,j+st) <= -10) continue; const x = i - HALB, z = j - HALB, rd = hypot(x + st/2, z + st/2); if (rd > RZ) continue;
      const y = hk*HS - (rd > AEQ ? .05 : 0), b = G[k], T = TON[b], t = hash(i*3 + 1, 5, j*3 + 2), nz = rausch(i*.21, 9, j*.21);
      let f = clamp((nz > .5 ? 0 : 1)*.75 + t*.25), r, g0, bl, hell = b === LAVA ? 1.5 : 1; const A = T[0], D = T[1];
      if (b === PLATZ) f = (i/st + j/st) & 1 ? .1 : .9; if (b === WEG) f = t;
      if (t > 1 - ANTEIL[b]) [r, g0, bl] = T[3]; else { r = lerp(A[0], D[0], f); g0 = lerp(A[1], D[1], f); bl = lerp(A[2], D[2], f); } r *= hell; g0 *= hell; bl *= hell;
      const e0 = i + j*E1, f0 = ks[e0], NX = (x + st/2)*f0, NY = kc[e0], NZ = (z + st/2)*f0;
      const W = ho(i-st,j) > hk, O = ho(i+st,j) > hk, Nn = ho(i,j-st) > hk, Su = ho(i,j+st) > hk, ao = (a, q, d) => b === LAVA ? 1 : [1, .84, .72, .64][(a ? 1 : 0) + (q ? 1 : 0) + (d ? 1 : 0)];
      const a0 = ao(W, Nn, ho(i-st,j-st) > hk), a1 = ao(W, Su, ho(i-st,j+st) > hk), a2 = ao(O, Su, ho(i+st,j+st) > hk), a3 = ao(O, Nn, ho(i+st,j-st) > hk), u = x/8, v = z/8, q = .125*st; let s = n;
      ecke(i, j, y, NX, NY, NZ, r*a0, g0*a0, bl*a0, u, v); ecke(i, j+st, y, NX, NY, NZ, r*a1, g0*a1, bl*a1, u, v+q); ecke(i+st, j+st, y, NX, NY, NZ, r*a2, g0*a2, bl*a2, u+q, v+q); ecke(i+st, j, y, NX, NY, NZ, r*a3, g0*a3, bl*a3, u+q, v);
      if (a0 + a2 >= a1 + a3) pI.push(s, s+1, s+2, s, s+2, s+3); else pI.push(s+1, s+2, s+3, s+1, s+3, s);
      for (let m = 0; m < 4; m++) {
        const di = m === 0 ? 1 : m === 1 ? -1 : 0, dj = m === 2 ? 1 : m === 3 ? -1 : 0, hn = ho(i + di*st, j + dj*st); if (hn >= hk) continue;
        const [i0, j0, i1, j1] = m === 0 ? [i+st,j+st,i+st,j] : m === 1 ? [i,j,i,j+st] : m === 2 ? [i,j+st,i+st,j+st] : [i+st,j,i,j], yu = max(hn, TIEF)*HS, S0 = T[2], lip = b === LAVA ? y - .5 : y - .22, NXs = di ? di*NY : NX*.2, NZs = dj ? dj*NY : NZ*.2, NYs = -(di*NX + dj*NZ);
        const wand = (ya, yb, r, g0, b, d) => { s = n; const ua = (i0 + j0)/8, ub = ua + q; ecke(i0, j0, yb, NXs, NYs, NZs, r*d, g0*d, b*d, ua, yb/8); ecke(i1, j1, yb, NXs, NYs, NZs, r*d, g0*d, b*d, ub, yb/8); ecke(i1, j1, ya, NXs, NYs, NZs, r, g0, b, ub, ya/8); ecke(i0, j0, ya, NXs, NYs, NZs, r, g0, b, ua, ya/8); pI.push(s, s+1, s+2, s, s+2, s+3); };
        if (st > 1) { wand(y, yu, lerp(r, S0[0], .6), lerp(g0, S0[1], .6), lerp(bl, S0[2], .6), .9); continue; }
        wand(y, max(yu, lip), r, g0, bl, 1); let o_ = lip; const sc = lerp(.92, 1.06, t);
        if (o_ > yu) { const tief = y - yu; if (tief > 1.2) { const m1 = max(yu, y - 1 - t*.5); wand(o_, m1, S0[0]*sc, S0[1]*sc, S0[2]*sc, .95); wand(m1, yu, S0[0]*sc*.84, S0[1]*sc*.82, S0[2]*sc*.84, .8); } else wand(o_, yu, S0[0]*sc, S0[1]*sc, S0[2]*sc, .84); }
      }
    }
    const q = new T3.BufferGeometry(); q.setAttribute('position', new T3.Float32BufferAttribute(pP, 3)); q.setAttribute('normal', new T3.Float32BufferAttribute(pN, 3)); q.setAttribute('color', new T3.Float32BufferAttribute(pC, 3)); q.setAttribute('uv', new T3.Float32BufferAttribute(pU, 2)); q.setIndex(n > 65535 ? new T3.Uint32BufferAttribute(pI, 1) : new T3.Uint16BufferAttribute(pI, 1)); if (n) q.computeBoundingSphere(); q.userData.leer = !n; return q;
  }
  const grob = [], vonK = new Map(), feinA = new Set(); for (let S = 0; S < 2; S++) for (let cj = 0; cj < N/GR; cj++) for (let ci = 0; ci < N/GR; ci++) {
    const mx = (ci + .5)*GR - HALB, mz = (cj + .5)*GR - HALB; if (hypot(max(0, abs(mx) - GR/2), max(0, abs(mz) - GR/2)) > RZ) continue; const st = (S, ia, ja, gr, schritt) => ({ S, ia, ja, gr, st: schritt, m: null, neu: true, c: punkt(ia + gr/2 - HALB + S*SUED, ja + gr/2 - HALB, 2), zuletzt: 0 });
    const g0 = st(S, ci*GR, cj*GR, GR, 2); g0.kinder = [[0,0],[1,0],[0,1],[1,1]].map(([a, b]) => st(S, ci*GR + a*KL, cj*GR + b*KL, KL, 1)); grob.push(g0); vonK.set(S + '_' + ci + '_' + cj, g0); }
  function netzBau(t) { const q = form(t.S, t.ia, t.ja, t.gr, t.st); if (!t.m) { t.m = new T3.Mesh(q, stoff); t.m.receiveShadow = t.m.castShadow = true; w.wurzel.add(t.m); if (t.st === 1) feinA.add(t); } else { t.m.geometry.dispose(); t.m.geometry = q; } t.neu = false; t.leer = q.userData.leer; }
  let wasserNeu = true; const eine = (S, i, j) => { const g0 = vonK.get(S + '_' + floor(i/GR) + '_' + floor(j/GR)); if (!g0) return; g0.neu = true; g0.kinder[(floor(i/KL) & 1) + (floor(j/KL) & 1)*2].neu = true; };
  const schmutz = k => { const S = k >= NN ? 1 : 0, m = k - S*NN, i = m % N, j = floor(m/N), a = i % KL, b = j % KL; eine(S, i, j); if (!a && i) eine(S, i-1, j); if (a === KL-1) eine(S, i+1, j); if (!b && j) eine(S, i, j-1); if (b === KL-1) eine(S, i, j+1); const x = i - HALB + .5, z = j - HALB + .5, r = hypot(x, z); if (r > 215) { const f = (2*AEQ - r)/r; eine(1 - S, clamp(floor(x*f + HALB), 0, N-1), clamp(floor(-z*f + HALB), 0, N-1)); saum(); } wasserNeu = true; w.neu = true; };
  /* Jeden Frame: was sieht die Kamera, welche Stücke braucht sie fein? Baut nur wenige Millisekunden am Stück. */
  const fru = new T3.Frustum(), fruM = new T3.Matrix4(), kug = new T3.Sphere(), cn = new T3.Vector3(); let takt = 0;
  w.netze = (cam, d, fokus, zeitMax = 7) => { takt++; fru.setFromProjectionMatrix(fruM.multiplyMatrices(cam.projectionMatrix, cam.matrixWorldInverse)); cn.copy(cam.position); const D = cn.length(); cn.divideScalar(D); const hor = cos(min(PI, Math.acos(min(1, R/D)) + .62)), fein = d < 330, L = [];
    for (const g0 of grob) { const vorn = g0.c.dot(cn)/g0.c.length() > hor; kug.center.copy(g0.c); kug.radius = 54; const da = vorn && fru.intersectsSphere(kug); let fertig = fein && da;
      if (fein && da) for (const t of g0.kinder) { t.zuletzt = takt; if (t.neu || !t.m) { L.push(t); t.w = t.c.distanceToSquared(fokus) - (t.m ? 1e5 : 0); if (!t.m) fertig = false; } }
      if (!fertig && vorn && g0.neu) { L.push(g0); g0.w = g0.c.distanceToSquared(fokus)*.5; } if (g0.m) g0.m.visible = vorn && !fertig && !g0.leer; for (const t of g0.kinder) if (t.m) t.m.visible = fertig && !t.leer; }
    if (L.length) { L.sort((a, b) => a.w - b.w); const t0 = performance.now(); for (const t of L) { netzBau(t); if (performance.now() - t0 > zeitMax) break; } w.neuSchatten = true; }
    if (feinA.size > 170) for (const t of feinA) if (takt - t.zuletzt > 300) { w.wurzel.remove(t.m); t.m.geometry.dispose(); t.m = null; t.neu = true; feinA.delete(t); if (feinA.size < 130) break; }
    return L.length; };

  /* ---------- Meer: ganze Kugel, flaches Wasser hell, Schaum am Ufer ---------- */
  const tiefD = new Uint8Array(GES), tiefT = new T3.DataTexture(tiefD, N*2, N, T3.RedFormat); tiefT.magFilter = tiefT.minFilter = T3.LinearFilter; tiefT.unpackAlignment = 1;
  const uni = { uT: { value: 0 }, uTief: { value: tiefT }, uP: { value: .5 } }; w.uni = uni;
  const meer = (() => { const p = [], n = [], f = [], ix = [], A = 64, Q = 110; for (let S = 0; S < 2; S++) { const u = S ? -1 : 1, b0 = p.length/3; for (let a = 0; a <= A; a++) { const th = Math.pow(a/A, 1.1)*PI/2, r = th*R; for (let q = 0; q <= Q; q++) { const s = q/Q*TAU, x = sin(s)*sin(th), y = cos(th)*u, z = cos(s)*sin(th)*u; p.push(x*R, y*R, z*R); n.push(x, y, z); f.push(sin(s)*r, cos(s)*r, S); if (a && q) { const b = b0 + a*(Q+1) + q; ix.push(b - Q - 2, b - 1, b, b - Q - 2, b, b - Q - 1); } } } }
    const q = new T3.BufferGeometry(); q.setAttribute('position', new T3.Float32BufferAttribute(p, 3)); q.setAttribute('normal', new T3.Float32BufferAttribute(n, 3)); q.setAttribute('fl', new T3.Float32BufferAttribute(f, 3)); q.setIndex(ix);
    const m = new T3.MeshLambertMaterial({ color: 0xffffff, transparent: true }); m.onBeforeCompile = s => { Object.assign(s.uniforms, uni); s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nattribute vec3 fl; varying vec3 vF;').replace('#include <begin_vertex>', '#include <begin_vertex>\nvF = fl;');
      s.fragmentShader = s.fragmentShader.replace('#include <common>', `#include <common>
varying vec3 vF; uniform float uT, uP; uniform sampler2D uTief;
float hs(vec2 p){ p = fract(p*vec2(.1031,.1130)); p += dot(p, p.yx + 33.33); return fract((p.x + p.y)*p.x); }`).replace('#include <map_fragment>', `
vec2 q = (floor(vF.xy/uP) + .5)*uP; vec2 c = (q + 224.)/448.; float d = 8.;
if (c.x > 0. && c.y > 0. && c.x < 1. && c.y < 1.) d = texture2D(uTief, vec2((c.x + vF.z)*.5, c.y)).r*8.;
float n = hs(floor(q/2.) + 7.); float e = d + (n - .5)*.35;
vec3 f = e < .55 ? vec3(.56,.93,.92) : e < 1.3 ? vec3(.36,.83,.89) : e < 2.3 ? vec3(.22,.69,.86) : e < 3.6 ? vec3(.14,.55,.80) : e < 4.8 ? vec3(.10,.45,.73) : vec3(.075,.37,.66);
vec2 wz = vec2(floor(q.x/(uP*6.) + floor(uT*1.2 + q.y*.7)*.5), floor(q.y/uP)); float g1 = hs(wz + 3.1);
f += step(.972, g1)*vec3(.16,.17,.15)*(uP > 1.5 ? .55 : 1.);
float ufer = .34 + .16*sin(uT*1.3 + q.x*.35 + q.y*.28); if (d < ufer && d > .02) f = mix(f, vec3(1.), .85);
diffuseColor.rgb = pow(f, vec3(2.2))*.92; diffuseColor.a = d > 4. ? 1. : mix(.74, .97, clamp(d/4., 0., 1.));`); };
    const me = new T3.Mesh(q, m); me.renderOrder = 2; me.receiveShadow = true; w.wurzel.add(me); return me; })();
  const kern = new T3.Mesh(new T3.SphereGeometry(R - 6.2, 48, 32), new T3.MeshLambertMaterial({ color: 0x1c6ea8 })); w.wurzel.add(kern);
  const wasser = () => { for (let S = 0; S < 2; S++) for (let j = 0; j < N; j++) { let k = S*NN + j*N, t = j*N*2 + S*N; for (let i = 0; i < N; i++, k++, t++) { const h = H[k]; tiefD[t] = h < 0 ? h < -15 ? 255 : -h*16 : 0; } } tiefT.needsUpdate = true; };

  /* ---------- Dinge: Bäume, Felsen, Zaunteile (instanziert, zwei Detailstufen) ---------- */
  const arten = {}, vd = new T3.Vector3(); let weggang = [];
  const artVon = t => arten[t] || (arten[t] = { fein: null, grob: null, fern: null, kap: 0, n: 0 });
  const neuDing = (typ, x, z, ry, s, ton = 1, b = -1, dh = 0) => { const v = punkt(x, z, 0, vd), d = { typ, x, z, ry, s, ton, b, dh, an: true, k: ix(x, z), a: v.x/R, c: v.y/R, e: v.z/R, zu: hash(x*3, 77, z*3) }; if (STARR.test(typ)) { const u = x > 500 ? x - SUED : x, r = hypot(u, z) || 1, e = (cos(ry)*u - sin(ry)*z)/r; d.sx = hypot(e, sqrt(max(0, 1 - e*e))*sin(r/R)*R/r); } dinge.push(d); artVon(typ).n++; if (b < 0 && d.k >= 0) zelle[d.k] = dinge.length - 1; w.neu = true; return d; };
  function saat() {
    for (let j = 2; j < ALT-2; j++) for (let i = 2; i < ALT-2; i++) {
      const k = i + VERS + (j + VERS)*N, b = BN[G[k]], q = reg[k], x = i - AH + .5, z = j - AH + .5; if (H[k] < 1 || b === 'weg' || b === 'platz' || b === 'lava') continue;
      if (q === 'zoo' && START.includes(parzelle(x, z))) continue; if (b === 'strand' || q === 'meer') { const m = hash(i, 21, j); if (H[k] > 1 && m < .012) neuDing('palme', x, z, m*900, .8 + hash(i, 22, j)*.3); else if (m > .985 && q !== 'eis' && H[k] === 1) neuDing('schilf', x, z, m*900, .9); continue; }
      if (hypot(x + 7, z - 20) < 9 + rausch(x*.3, 2, z*.3)*3 && q === 'wald') { if (hash(i, 23, j) < .025) neuDing(hash(i, 24, j) < .5 ? 'blume' : 'stumpf', x, z, i, 1); continue; } // Lichtung
      if (WAHR.some(([t, a, c]) => !/schwebe|regen/.test(t) && hypot(x - a, z - c) < (t === 'tempel' ? 8 : t === 'bogen' ? 6 : 4.4))) continue;
      const steil = max(abs(H[k] - H[k-1]), abs(H[k] - H[k+1]), abs(H[k] - H[k-N]), abs(H[k] - H[k+N])); if (steil > 2) continue; if (q === 'vulkan' && H[k] > 18) continue; if (q === 'eis' && H[k] > 16 && hash(i, 4, j) > .3) continue;
      if (WEG_NAH(k) || z > 98 && abs(x) < 11 && q !== 'zoo') continue; const dichte = .45 + glatt(.35, .65, rausch(x*.09, 13, z*.09))*1.1; let m = hash(i, 17, j)/dichte; for (const [t, d, s] of WUCHS[q] || []) { if (m < d) { if (!B.KLEIN.test(t) && [[-1,0],[0,-1],[-1,-1],[1,-1]].some(([a, c]) => { const q = zelle[k + a + c*N]; return q >= 0 && !B.KLEIN.test(dinge[q].typ); })) break; const v = hash(i, 18, j); neuDing(t, x + (hash(i, 19, j) - .5)*.5, z + (hash(i, 20, j) - .5)*.5, v*TAU, s*(.78 + v*.5), .9 + hash(i, 25, j)*.2); break; } m -= d; }
    }
  }
  const WEG_NAH = k => { for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) { const g = G[k + a + b*N]; if (g === WEG || g === LAVA) return true; } return false; };
  const natur1 = d => { natK[d.k] = dinge.length - 1; d.nat = true; return d; };
  function saat2(k, an) { // Bewuchs auf Neuland, hängt nur vom Feld selbst ab und ist deshalb nach dem Laden gleich
    const alt = natK[k]; if (alt >= 0) { const d = dinge[alt]; if (d.an) { d.an = false; if (zelle[k] === alt) zelle[k] = -1; } d.nat = false; artVon(d.typ).n--; natK[k] = -1; } if (zelle[k] >= 0 || fest[k] >= 0) return;
    const S = k >= NN ? 1 : 0, m0 = k - S*NN, i = m0 % N + S*1000, j = floor(m0/N), b = BN[G0[k]], q = reg[k], h = H0[k]; if (h < 1 || b === 'weg' || b === 'platz' || b === 'lava' || b === 'meer' || q === 'zoo') return; const [x, z] = mitte(k);
    const setz = (t, s, v) => { const d = natur1(neuDing(t, x + (hash(i, 19, j) - .5)*.5, z + (hash(i, 20, j) - .5)*.5, v*900, s, .9 + hash(i, 25, j)*.2)); if (!an) { d.an = false; zelle[k] = -1; } };
    if (b === 'strand' || q === 'meer') { const m = hash(i, 21, j); if (h > 1 && m < .012) setz('palme', .8 + hash(i, 22, j)*.3, m); else if (m > .985 && q !== 'eis' && h === 1) setz('schilf', .9, m); return; }
    if (WAHR2N.some(p => (p.x*(vd.copy(punkt(x, z, 0, vd)).x) + p.y*vd.y + p.z*vd.z)/R > .9976)) return; const st = max(abs(h - H0[k-1]), abs(h - H0[k+1]), abs(h - H0[k-N]), abs(h - H0[k+N])); if (st > 2 || q === 'vulkan' && h > 18 || q === 'eis' && h > 16 && hash(i, 4, j) > .3) return;
    for (let a = -1; a <= 1; a++) for (let c = -1; c <= 1; c++) { const g0 = G0[k + a + c*N]; if (g0 === WEG || g0 === LAVA) return; }
    const dichte = .4 + glatt(.35, .65, rausch(x*.09, 13, z*.09))*1.0, m = hash(i, 17, j)/dichte; let u = m; for (const [t, d, s] of WUCHS[q] || []) { if (u < d) { if (!B.KLEIN.test(t)) for (const [a, c] of [[-1,0],[0,-1],[-1,-1],[1,-1],[1,0],[0,1],[1,1],[-1,1]]) if (hash(i + a, 17, j + c)/dichte < m) return; const v = hash(i, 18, j); setz(t, s*(.78 + v*.5), v); return; } u -= d; }
  }
  /* Namen fürs Neuland: ein Schild je Gebiet, mitten auf dem Land, das schon da ist */
  const ortK = new Int8Array(GES).fill(-1); w.orte = []; w.ortAn = (x, z) => { const k = ix(x, z); return k < 0 || ortK[k] < 0 ? null : w.orte.find(o => o.id === ortK[k]) || null; };
  function benenne() {
    const L = KEIM.map(() => ({ n: 0, v: new T3.Vector3() })), v = new T3.Vector3(); for (let k = 0; k < GES; k++) { const i = ortK[k]; if (i < 0 || rand[k]) continue; const [x, z] = mitte(k); punkt(x, z, 0, v); L[i].n++; L[i].v.add(v); }
    w.orte = KEIM.filter(K => L[K.i].n > 700).map(K => { const [x, z] = flach(L[K.i].v.normalize().multiplyScalar(R)), da = [...new Set(K.teile.filter(t => t.n.angleTo(OBEN)*R < RAD[w.wuchs] - 14).map(t => DABEI[t.z || t.typ]))]; return { id: K.i, q: K.q, name: K.name, text: 'Neuland' + (da.length ? ' mit ' + (da.length > 1 ? da.slice(0, -1).join(', ') + ' und ' : '') + da[da.length - 1] : RAD[w.wuchs] > K.n.angleTo(OBEN)*R + 45 ? ', weit und wild' : ', das gerade erst aus dem Meer kommt'), x, z, s: bogen(x, z) }; }); }
  const WAHR2N = WAHR2.map(q => punkt(q[1], q[2], 0).normalize()), gesetzt = new Set();
  function landung(von, bis, g0) { // Land bis zur neuen Küste ausrechnen; was du geformt oder bebaut hast, bleibt
    const neu = [], unb = []; for (let S = 0; S < 2; S++) for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) { const k = S*NN + i + j*N; if (rand[k]) continue; const x0 = i - HALB + .5, z = j - HALB + .5, r = hypot(x0, z), s = S ? 2*AEQ - r : r; if (s < von || s > bis) continue;
      let alt = null; const a = i - VERS, b = j - VERS; if (!S && a >= 0 && b >= 0 && a < ALT && b < ALT) { const q = a + b*ALT; alt = [ur.H[q], BN[ur.G[q]], ur.reg[q], umriss(atan2(x0, z)) - r]; }
      const f = neuFeld(x0 + S*SUED, z, g0, alt); let h = round(f.h/HS); if (!h) h = f.h > 0 ? 1 : -1; const c = BI[f.b]; ortK[k] = f.i; if (h === H0[k] && c === G0[k] && f.q === reg[k]) continue;
      const frei = H[k] === H0[k] && G[k] === G0[k] && fest[k] < 0; H0[k] = h; G0[k] = c; reg[k] = f.q; if (frei) { H[k] = h; G[k] = c; } neu.push(k); unb.push(frei); }
    for (const q of WAHR2) if (!gesetzt.has(q) && bogen(q[1], q[2]) < RAD[g0] - 14) { gesetzt.add(q); zeichen(...q); }
    neu.forEach((k, n) => saat2(k, unb[n])); saum(); for (const t of grob) { const s = t.c.angleTo(OBEN)*R; if (s > von - 50 && s < bis + 50) { t.neu = true; for (const c of t.kinder) c.neu = true; } } benenne(); wasserNeu = true; w.neu = true; return neu.length; }
  w.wachse = (n = 1) => { const von = w.wuchs, bis = min(MAXW, von + n); if (bis === von) return null; w.wuchs = bis; kand = null; const kannt = new Set(w.orte.map(o => o.id)); landung(von ? RAD[von] - 62 : 60, RAD[bis] + 40, bis); hecke(); w.vergiss(); w.geaendert(); return { neu: w.orte.filter(o => !kannt.has(o.id)).map(o => o.name), von: von ? RAD[von] + 4 : 112, bis: min(2*AEQ, RAD[bis]) + 24 }; };

  const STUFE = ['fein', 'grob', 'fern'], mt = new T3.Matrix4(), ps = new T3.Vector3(), qt = new T3.Quaternion(), sk = new T3.Vector3(), qk = new T3.Quaternion(), XA = new T3.Vector3(1, 0, 0);
  const baumStoff = w.baumStoff = loch(new T3.MeshLambertMaterial({ vertexColors: true })), STARR = /^(z_|hecke|tor|bock|schnur)/; w.durchsicht = an => { if (baumStoff.transparent === an) return; baumStoff.transparent = an; baumStoff.opacity = an ? .42 : 1; baumStoff.needsUpdate = true; };
  const netz = (t, stufe, kap) => { const m = new T3.InstancedMesh(B.teil(t, stufe), STARR.test(t) ? bauStoff : baumStoff, kap); m.castShadow = m.receiveShadow = true; m.frustumCulled = false; m.count = 0; for (let i = 0; i < 1; i++) m.setColorAt(0, tc.setRGB(1, 1, 1)); w.wurzel.add(m); return m; };
  const platz = t => { const a = arten[t]; if (a.n > a.kap || !a.fein) { a.kap = ceil16(a.n*1.15 + 24); for (const f of STUFE) { if (a[f]) { w.wurzel.remove(a[f]); a[f].dispose(); } a[f] = netz(t, f, a.kap); } } return a; }, ceil16 = v => Math.ceil(v/16)*16;
  const vM = new T3.Matrix4(), liste = [];
  w.verteile = (n, d, cam, spiel) => { // nur zeigen, was im Blick ist
    const weit = d > 270, sicht = spiel ? d*1.1 + 26 : d*.72 + 14, stufe = d < 95 ? 'fein' : d < 270 ? 'grob' : 'fern', cs = cos(min(PI, sicht/R)), we = w.welle.value < 9000 ? cos(min(PI, max(0, w.welle.value - 10)/R)) : -2; for (const t in arten) { const a = platz(t); a.fein.count = a.grob.count = a.fern.count = 0; }
    const e = vM.multiplyMatrices(cam.projectionMatrix, cam.matrixWorldInverse).elements, D = cam.position.length(), ca = cam.position.x/D, cb = cam.position.y/D, cc = cam.position.z/D, hor = R/D - .07; liste.length = 0;
    for (const q of dinge) { if (!q.an || q.aus) continue; if (weit) { if (q.a*ca + q.c*cb + q.e*cc < hor || B.KLEIN.test(q.typ)) continue; } else { if (q.a*n.x + q.c*n.y + q.e*n.z < cs) continue; const x = q.a*R, y = q.c*R, z = q.e*R, cw = e[3]*x + e[7]*y + e[11]*z + e[15]; if (cw < 1 || abs(e[0]*x + e[4]*y + e[8]*z + e[12]) > cw*1.3 + 12 || abs(e[1]*x + e[5]*y + e[9]*z + e[13]) > cw*1.3 + 14) continue; } if (we > -2 && q.c < we) continue; liste.push(q); }
    const grenze = (weit ? 4200 : stufe === 'grob' ? 3000 : 2600)/liste.length;
    const setze = (q, kipp, gr = 1) => { const a = arten[q.typ], m = a[stufe]; if (m.count >= a.kap) return; const i = m.count++; dreh(q.x, q.z, q.ry, qt); if (kipp) qt.multiply(qk.setFromAxisAngle(XA, kipp*kipp*1.5)); const s = q.s*gr*(kipp ? 1 - glatt(.8, 1, kipp) : 1) || .001; m.setMatrixAt(i, mt.compose(punkt(q.x, q.z, (q.k < 0 ? 0 : H[q.k]*HS) + q.dh, ps), qt, sk.set(s*(q.sx || 1), s, s))); m.setColorAt(i, tc.setRGB(q.ton, q.ton, q.ton)); };
    for (const q of liste) if (grenze >= 1 || q.zu < grenze || q.b !== -1) setze(q, 0, q.auf === undefined ? 1 : q.auf);
    if (!weit) for (const f of weggang) if (f.q.a*n.x + f.q.c*n.y + f.q.e*n.z > cs) setze(f.q, max(.01, f.t));
    for (const t in arten) for (const f of STUFE) { const m = arten[t][f]; m.visible = m.count > 0; if (m.count) { m.instanceMatrix.needsUpdate = true; if (m.instanceColor) m.instanceColor.needsUpdate = true; } }
  };
  /* Umfahren: Pflanzen kippen um und wachsen später nach. Felsen und Bäume gehören weiter zur Welt. */
  const umgefahren = []; w.umfahren = (x, z, r) => { let n = 0; const c = Math.ceil(r); for (let a = -c; a <= c; a++) for (let b = -c; b <= c; b++) { const k = ix(x + a, z + b); if (k < 0 || zelle[k] < 0) continue; const q = dinge[zelle[k]]; if (!q.an || q.aus || q.b !== -1 || hypot(q.x - x, q.z - z) > r + .4) continue; q.aus = true; weggang.push({ q, t: 0 }); umgefahren.push({ q, t: 22 + Math.random()*10 }); n += B.KLEIN.test(q.typ) ? .2 : 1; w.neu = true; w.staub(q.x, q.z, 4, 0xb9d98a); } return n; };
  const umLauf = dt => { for (let i = umgefahren.length - 1; i >= 0; i--) { const u = umgefahren[i]; if ((u.t -= dt) > 0) continue; if (u.q.aus) { if (w.spielerNah && w.spielerNah(u.q) ) { u.t = 4; continue; } u.q.aus = false; u.q.auf = .02; u.t = 0; w.neu = true; } else if (u.q.auf !== undefined) { u.q.auf += dt*1.8; if (u.q.auf >= 1) { delete u.q.auf; umgefahren.splice(i, 1); } w.neu = true; } else umgefahren.splice(i, 1); } };
  w.hoeheG = (x, z) => { const a = floor(x - .5) + .5, b = floor(z - .5) + .5, u = x - a, v = z - b, h = (p, q) => H[ix(p, q)]*HS; return lerp(lerp(h(a, b), h(a + 1, b), u), lerp(h(a, b + 1), h(a + 1, b + 1), u), v); };
  w.passt = (x, z, o = {}) => { const k = ix(x, z); if (k < 0 || G[k] === LAVA && H[k] > 0 || H[k]*HS < (o.tief === undefined ? -1.2 : o.tief)) return false; if (heckeZ.has(k)) return false; const tor = z > 102 && z < 108 && abs(x) < 3.6, p = pz(k); if (wildAlt(p) || !o.zoo && w.stand.offen.has(p)) return false; return tor ? !!o.zoo : fest[k] < 0; };
  w.faelle = (k, hart) => { const i = zelle[k]; if (i < 0 || !dinge[i].an || dinge[i].b === -2) return false; const q = dinge[i]; q.an = false; zelle[k] = -1; w.neu = true; if (!hart) { weggang.push({ q, t: 0 }); w.staub(q.x, q.z, 5, 0xb9d98a); } return true; };
  w.ding = k => zelle[k] >= 0 && dinge[zelle[k]].an ? dinge[zelle[k]] : null;

  /* ---------- Kleine Würfel: Staub, Späne, Rauch, Funken ---------- */
  const TN = 260, teilchen = Array.from({ length: TN }, () => ({ l: 0 })), tm = new T3.InstancedMesh(new T3.BoxGeometry(1, 1, 1), new T3.MeshLambertMaterial(), TN); tm.frustumCulled = false; for (let i = 0; i < TN; i++) tm.setColorAt(i, tc); w.wurzel.add(tm); let ti = 0, tAn = 0;
  const wurf = (x, z, h, f, o = {}) => { const p = teilchen[ti++ % TN], r = () => Math.random() - .5, v = o.v || 2; Object.assign(p, { x: x + r()*(o.br || 1), z: z + r()*(o.br || 1), h, vx: r()*v, vz: r()*v, vh: (o.auf || 2.4)*(.5 + Math.random()*.7), g: o.g === undefined ? -7 : o.g, s: (o.s || .28)*(.7 + Math.random()*.6), l: (o.l || .8)*(.7 + Math.random()*.6) }); p.L = p.l; tm.setColorAt((ti - 1) % TN, tc.setHex(f)); tm.instanceColor.needsUpdate = true; tAn = 1; };
  w.staub = (x, z, n = 6, f = 0xe8d7b5, o) => { for (let i = 0; i < n; i++) wurf(x, z, max(0, w.hoehe(x, z)) + .2, f, o); };

  /* ---------- Wolken, Rauch, Wahrzeichen ---------- */
  const wolken = new T3.InstancedMesh(B.zeichen('wolke'), new T3.MeshLambertMaterial({ vertexColors: true, emissive: 0x9fb4c8, emissiveIntensity: .35 }), 30); wolken.frustumCulled = false; w.wurzel.add(wolken);
  const zFuss = (t, x, z, dh) => { const L = []; if (dh) return L; const r = t === 'tempel' ? 5 : t === 'bogen' || t === 'iglu' || t === 'weltenbaum' ? 3 : 1; if (t === 'eingang') { for (let a = -7; a <= 6; a++) for (let b = -1; b <= 0; b++) L.push(ix(x + a + .5, z + b + .5)); } else for (let a = -r; a <= r; a++) for (let b = -r; b <= r; b++) { const k = ix(x + a, z + b); if (k >= 0) L.push(k); } return L; };
  w.zeichen = []; const zeichen = (t, x, z, ry, dh = 0, s = 1) => { const m = new T3.Mesh(B.zeichen(t), bauStoff); m.castShadow = m.receiveShadow = t !== 'regenbogen'; const h = max(0, w.hoehe(x, z)); m.userData = { t, x, z, h: h + dh, ry, dh, s, bo: bogen(x, z), id: t + '_' + x + '_' + z, fuss: zFuss(t, x, z, dh) }; punkt(x, z, h + dh, m.position); dreh(x, z, ry, m.quaternion); m.scale.setScalar(s); w.wurzel.add(m); w.zeichen.push(m);
    for (const k of m.userData.fuss) fest[k] = 9999; return m; };
  /* Wahrzeichen auf Zoo-Grund: verschieben oder einlagern. Schwebende haben keinen Fußabdruck, nur ihre Mitte zählt. */
  const zLos = m => { for (const k of m.userData.fuss) if (fest[k] === 9999) fest[k] = -1; m.userData.fuss = []; };
  const zStell = (m, x, z, ry, h) => { const u = m.userData; zLos(m); Object.assign(u, { x, z, ry, h: (h === undefined ? max(0, w.hoehe(x, z)) : h*HS) + u.dh, bo: bogen(x, z), lager: false, bewegt: true }); u.fuss = zFuss(u.t, x, z, u.dh); for (const k of u.fuss) fest[k] = 9999; punkt(x, z, u.h, m.position); dreh(x, z, ry, m.quaternion); m.visible = true; w.neu = true; };
  w.zeichenAn = k => { if (k < 0) return null; const [x, z] = mitte(k); for (const m of w.zeichen) { const u = m.userData; if (u.lager) continue; if (u.fuss.includes(k)) return m; if (u.dh && hypot(u.x - x, u.z - z) < (u.t === 'regenbogen' ? 6 : 4)) return m; } return null; };
  w.zeichenImZoo = m => { const u = m.userData, L = u.fuss.length ? u.fuss : [ix(u.x, u.z)]; return L.every(k => k >= 0 && w.stand.offen.has(PZ[k])); };
  w.pruefeZeichen = (m, x, z) => { const u = m.userData, L = u.dh ? [ix(x, z)] : zFuss(u.t, x, z, 0), eigen = new Set(u.fuss), hs = []; let grund = '';
    for (const k of L) { if (k < 0) { grund = 'Hier ist die Karte zu Ende'; break; } if (fest[k] >= 0 && !eigen.has(k)) { grund = 'Hier steht schon etwas'; break; } if (!w.stand.offen.has(PZ[k])) { grund = 'Das geht nur auf Grundstücken, die zum Zoo gehören'; break; } if (k >= NN !== L[0] >= NN) { grund = 'Hier läuft die Straße um den Planeten'; break; } if (heckeZ.has(k)) { grund = 'Hier steht die Hecke'; break; } if (G[k] === LAVA) { grund = 'Auf Lava baut keiner'; break; } if (H[k] < 1) { grund = 'Nicht ins Wasser'; break; } hs.push(H[k]); }
    if (grund) return { ok: false, grund, L, h: 0, offen: 0 }; hs.sort((a, b) => a - b); const h = max(1, hs[hs.length >> 1]); let offen = 0; if (!u.dh) for (const k of L) if (H[k] !== h || w.ding(k)) offen++; return { ok: true, L, h, offen }; };
  w.setzeZeichen = (m, x, z, ry, h) => { const u = m.userData; if (!u.lager) w.staub(u.x, u.z, 16, 0xc9b59a, { br: 4, v: 3 }); if (!u.dh) for (const k of zFuss(u.t, x, z, 0)) { w.faelle(k, true); if (H[k] !== h) H[k] = h; schmutz(k); } zStell(m, x, z, ry, u.dh ? undefined : h); w.staub(x, z, 26, 0xffc93d, { br: 6, v: 3 }); w.vergiss(); w.geaendert(); };
  w.lagereZeichen = m => { const u = m.userData; w.staub(u.x, u.z, 22, 0xc9b59a, { br: 5, v: 4 }); zLos(m); u.lager = u.bewegt = true; m.visible = false; w.neu = true; w.vergiss(); w.geaendert(); };
  w.lagerZeichen = () => w.zeichen.filter(m => m.userData.lager);
  for (const q of WAHR) zeichen(...q);
  { const x = 56, z = -9 + 44*.3 + sin(56*.09)*4, m = new T3.Mesh(B.zeichen('bruecke'), bauStoff); punkt(x, z, .5, m.position); dreh(x, z, PI/2, m.quaternion); m.castShadow = m.receiveShadow = true; w.wurzel.add(m); }
  const schilder = {}; function parzSchilder() { for (let p = 0; p < 9; p++) { const an = !w.stand.offen.has(p); if (an && !schilder[p]) { const [x, z] = parzMitte(p), m = schilder[p] = new T3.Mesh(B.zeichen('schild'), bauStoff); m.userData = { x, z }; m.castShadow = true; w.wurzel.add(m); } if (schilder[p]) { schilder[p].visible = an; const { x, z } = schilder[p].userData; punkt(x, z, max(0, w.hoehe(x, z)), schilder[p].position); dreh(x, z, 0, schilder[p].quaternion); } } }

  /* ---------- Hecke rund um alles, was zum Zoo gehört ---------- */
  const heckeZ = new Set(), pfosten = new Map();
  const stelleHin = (key, typ, x, z, ry) => { let d = pfosten.get(key); if (!d) { d = neuDing(typ, x, z, ry, 1, 1, -2); d.i = dinge.length - 1; pfosten.set(key, d); } else { if (!d.an) { d.an = true; artVon(typ).n++; } if (d.k >= 0) zelle[d.k] = d.i; } d.soll = true; };
  function hecke() {
    heckeZ.clear(); kand = null; grV++; const off = w.stand.offen; for (const d of pfosten.values()) d.soll = false;
    for (const s of SEG) { const oa = off.has(s.a), ob = off.has(s.b); if (oa === ob) continue; const p = oa ? s.a : s.b, d = oa ? -.5 : .5; let x = s.x + s.nx*d, z = s.z + s.nz*d, ry = s.ry, L;
      if (s.eq) { const r = AEQ - 3.4, sa = sin(s.eq), ca = cos(s.eq); if (oa) { x = sa*r; z = ca*r; } else { x = SUED + sa*r; z = -ca*r; ry = -s.eq; } L = [ix(x, z)]; if (s.l > 3 && s.l < 7) continue; }
      else { if (s.nz && s.x > -11 && s.x < 11 && min(s.a, s.b) < 9 && abs(s.x) < (s.z === 106 ? 6.5 : 2.6)) continue; if (p > 8 && s.l > 3 && s.l < 7) continue; L = s.nx ? [ix(x, z - .5), ix(x, z + .5)] : [ix(x - .5, z), ix(x + .5, z)]; }
      if (L.some(k => k < 0 || fest[k] >= 0 || p > 8 && (H[k] < 0 || G[k] === WEG || G[k] === LAVA))) continue; for (const k of L) { heckeZ.add(k); if (zelle[k] >= 0 && dinge[zelle[k]].b === -1) w.faelle(k, true); } stelleHin(s.i + (oa ? 'a' : 'b'), 'hecke', x, z, ry); }
    // die ersten neun Grundstücke sind mit Böcken abgesteckt, solange sie nicht offen sind
    for (let p = 0; p < 9; p++) if (!off.has(p)) { const x0 = ZX + (p % 3)*ZP, z0 = ZZ + floor(p/3)*ZP; for (const [x, z] of [[1,1],[ZP-1,1],[1,ZP-1],[ZP-1,ZP-1]]) stelleHin('k' + p + x + '_' + z, 'bock', x0 + x, z0 + z, 0); }
    for (const d of pfosten.values()) if (d.an && !d.soll) { d.an = false; artVon(d.typ).n--; if (d.k >= 0 && zelle[d.k] === d.i) zelle[d.k] = -1; }
    parzSchilder(); w.neu = true;
  }
  /* Grenzlinien: weiß um den Zoo, gelb um alles, was als Nächstes dazukommen kann */
  let grV = 0, grKey = ''; const GRM = 14000, grenzen = new T3.InstancedMesh(new T3.BoxGeometry(1, 1, 1), new T3.MeshBasicMaterial(), GRM); grenzen.frustumCulled = false; grenzen.visible = false; grenzen.count = 0; w.wurzel.add(grenzen);
  w.zeigGrenzen = (an, land, d) => { grenzen.visible = an; if (!an) return; const st = round(Math.log2(max(40, d))*3), key = land + '_' + st + '_' + grV; if (key === grKey) return; grKey = key; const br = max(.3, Math.pow(2, st/3)/(land ? 190 : 270)), off = w.stand.offen, K = w.kandidaten(); let n = 0;
    for (const gelb of [1, 0]) for (const s of SEG) { const oa = off.has(s.a), ob = off.has(s.b), rand_ = oa !== ob; if (gelb ? !land || oa || ob || !K.has(s.a) && !K.has(s.b) : !rand_) continue; if (n >= GRM) break; const u = s.x > 500 ? s.x - SUED : s.x, r = hypot(u, s.z) || 1, e = (cos(s.ry)*u - sin(s.ry)*s.z)/r, sx = s.eq ? .64 : hypot(e, sqrt(max(0, 1 - e*e))*sin(r/R)*R/r), k = ix(s.x, s.z), h = k < 0 ? .75 : max(0, H[k]*HS);
      dreh(s.x, s.z, s.ry, qt); grenzen.setMatrixAt(n, mt.compose(punkt(s.x, s.z, h + br*.4, ps), qt, sk.set(2*sx + br*.5, br, br))); grenzen.setColorAt(n++, tc.setHex(gelb || land && (K.has(s.a) || K.has(s.b)) ? 0xffc21a : 0xffffff)); }
    grenzen.count = n; grenzen.instanceMatrix.needsUpdate = true; if (grenzen.instanceColor) grenzen.instanceColor.needsUpdate = true; };

  /* ---------- Formen ---------- */
  const rueck = []; w.merke = () => { rueck.push({ H: H.slice(), G: G.slice(), an: Uint8Array.from(dinge, d => d.an ? 1 : 0), n: dinge.length }); if (rueck.length > 8) rueck.shift(); };
  w.vergiss = () => { rueck.length = 0; }; w.kannZurueck = () => rueck.length > 0;
  w.zurueck = () => { const s = rueck.pop(); if (!s) return; for (let k = 0; k < GES; k++) if (H[k] !== s.H[k] || G[k] !== s.G[k]) { H[k] = s.H[k]; G[k] = s.G[k]; schmutz(k); } weggang = []; dinge.forEach((d, i) => { if (d.b >= 0 || d.b === -2) return; const an = i < s.n && !!s.an[i]; if (an !== d.an) { d.an = an; if (d.k >= 0) zelle[d.k] = an ? i : -1; w.neu = true; } }); w.geaendert(); };
  const frei = w.formbar = k => { if (k < 0 || fest[k] >= 0) return false; if (heckeZ.has(k)) return false; const [x, z] = w.mitte(k); return !wildAlt(PZ[k]) && bogen(x, z) < RAD[w.wuchs] + 21; };
  const natur = k => H[k] < 0 ? BI.meer : G0[k] === BI.meer || G0[k] === WEG ? (H[k] <= 1 ? BI.strand : BI[reg[k]] ?? BI.strand) : G0[k];
  const setzH = (k, h) => { h = clamp(h, -8, 50); if (h === 0) h = H[k] > 0 ? -1 : 1; if (h === H[k]) return; H[k] = h; if (h < 0) G[k] = BI.meer; else if (G[k] === BI.meer) G[k] = natur(k); schmutz(k); };
  w.kreis = (x, z, r) => { const L = []; for (let j = floor(z - r); j <= z + r; j++) for (let i = floor(x - r); i <= x + r; i++) if (hypot(i + .5 - x, j + .5 - z) <= r) { const k = ix(i + .5, j + .5); if (k >= 0) L.push(k); } return L; };
  let strich = null; w.strichStart = (art, x, z) => { const k = ix(x, z); strich = { art, h: H[k], loesch: G[k] === WEG, zeit: new Map() }; };
  w.forme = (x, z, r, jetzt) => { // ein Pinselabdruck
    if (!strich) return 0; let n = 0; const { art, h } = strich; for (const k of w.kreis(x, z, r)) { if (!frei(k)) continue; const [a, b] = w.mitte(k);
      if (art === 'eben') { if (H[k] !== h) { setzH(k, H[k] + Math.sign(h - H[k])); n++; } }
      else if (art === 'hoch' || art === 'tief') { const d = hypot(a - x, b - z)/r, t = strich.zeit.get(k) || 0; if (jetzt - t < 190 + d*260) continue; strich.zeit.set(k, jetzt); setzH(k, H[k] + (art === 'hoch' ? 1 : -1)); n++; }
      else if (art === 'roden') { if (w.faelle(k)) n++; }
      else if (art === 'weg') { if (H[k] > 0 && G[k] !== LAVA && (G[k] === WEG) === strich.loesch) { if (!strich.loesch) w.faelle(k); G[k] = strich.loesch ? natur(k) : WEG; schmutz(k); n++; } }
      else if (art === 'pflanzen') { const t = strich.zeit.get(k); if (t || H[k] < 1 || zelle[k] >= 0 || G[k] === WEG || G[k] === LAVA || G[k] === PLATZ) continue; strich.zeit.set(k, 1); if (hash(k, 3, dinge.length) < .17) { const L = PFLANZ[reg[k]] || PFLANZ.wald; neuDing(L[floor(Math.random()*L.length)], a, b, Math.random()*TAU, .8 + Math.random()*.45, .9 + Math.random()*.2); w.staub(a, b, 3, 0x9ddc74); n++; } } }
    if (n && /eben|hoch|tief|weg/.test(art)) w.staub(x, z, min(3, n), TONHEX(G[ix(x, z)])); return n; };
  w.strichEnde = () => { strich = null; w.geaendert(); }; const TONHEX = b => BODEN[BN[b] || 'erde'][2];

  /* ---------- Bauen ---------- */
  const masse = (art, rot) => { const K = B.KATALOG[art]; return rot % 2 ? [K.d, K.w] : [K.w, K.d]; };
  w.raster = (art, rot, x, z) => { const [a, b] = masse(art, rot); return [round(x - a/2) + a/2, round(z - b/2) + b/2]; };
  w.zellen = (art, rot, x, z) => { const [a, b] = masse(art, rot), L = []; for (let j = 0; j < b; j++) for (let i = 0; i < a; i++) L.push(ix(x - a/2 + i + .5, z - b/2 + j + .5)); return L; };
  w.pruefe = (art, rot, x, z, ohne = -1) => { // Passt es? Was fehlt am Boden?
    const L = w.zellen(art, rot, x, z), zoo = B.KATALOG[art].ort === 'zoo'; let grund = ''; const hs = [];
    for (const k of L) { if (k < 0) { grund = 'Hier ist die Karte zu Ende'; break; } const p = PZ[k]; if (fest[k] >= 0 && fest[k] !== ohne) { grund = fest[k] === 9999 ? 'Hier steht ein Wahrzeichen. Tipp es an, dann kannst du es verschieben oder einlagern' : 'Hier steht schon etwas'; break; } if (zoo ? !w.stand.offen.has(p) : wildAlt(p)) { grund = 'Hol dieses Grundstück erst in den Zoo, unter Bauen und Land'; break; } if (!zoo && p < 9) { grund = 'Das passt nicht in den alten Zoo, nimm ein anderes Grundstück'; break; } if (k >= NN !== L[0] >= NN) { grund = 'Hier läuft die Straße um den Planeten'; break; } if (heckeZ.has(k)) { grund = 'Hier steht die Hecke'; break; } if (G[k] === LAVA) { grund = 'Auf Lava baut keiner'; break; } hs.push(H[k]); }
    if (grund) return { ok: false, grund, L, h: 0, offen: 0 }; hs.sort((a, b) => a - b); const h = max(1, hs[hs.length >> 1]); let offen = 0; for (const k of L) if (H[k] !== h || w.ding(k)) offen++; return { ok: true, L, h, offen }; };
  w.kosten = null; // hier kann das spätere Geld-Teil einhaken
  let nr = 0; w.stecke = (art, rot, x, z, biom, h) => { const b = { id: nr++, art, rot, x, z, biom: biom || null, h, fertig: false, t: 0 }; w.bauten.push(b); for (const k of w.zellen(art, rot, x, z)) fest[k] = b.id; w.vergiss(); schnurgeruest(b); w.geaendert(); return b; };
  function schnurgeruest(b) { const [a, c] = masse(b.art, b.rot); for (const [u, v] of [[-1,-1],[1,-1],[-1,1],[1,1]]) neuDing('bock', b.x + u*(a/2 - .1), b.z + v*(c/2 - .1), u*v > 0 ? PI/4 : -PI/4, 1, 1, b.id); for (const v of [-1, 1]) { for (let i = 0; i < a; i++) neuDing('schnur', b.x - a/2 + i + .5, b.z + v*(c/2 - .1), 0, 1, 1, b.id); for (let i = 0; i < c; i++) neuDing('schnur', b.x + v*(a/2 - .1), b.z - c/2 + i + .5, PI/2, 1, 1, b.id); } }
  const raeume = b => { for (let i = dinge.length - 1; i >= 0; i--) if (dinge[i].b === b.id && dinge[i].an) { dinge[i].an = false; artVon(dinge[i].typ).n--; } if (b.netz) { w.wurzel.remove(b.netz); b.netz = null; } w.neu = true; };
  w.restBoden = b => { let n = 0; const L = w.zellen(b.art, b.rot, b.x, b.z); for (const k of L) if (H[k] !== b.h || w.ding(k)) n++; return [n, L.length]; };
  w.ebneBau = (b, x, z, r) => { let n = 0; const L = new Set(w.zellen(b.art, b.rot, b.x, b.z)); for (const k of w.kreis(x, z, r)) if (L.has(k)) { if (w.faelle(k)) n++; if (H[k] !== b.h) { const d = b.h - H[k]; setzH(k, H[k] + Math.sign(d)*(abs(d) > 4 ? 2 : 1)); n++; if (Math.random() < .25) { const [u, v] = w.mitte(k); w.staub(u, v, 1, TONHEX(G[k])); } } } return n; };
  function stelle(b, schnell) { // fertig bauen
    raeume(b); const K = B.KATALOG[b.art], [a, c] = masse(b.art, b.rot), ry = b.rot*PI/2; b.fertig = true; b.t = schnell ? 1 : 0;
    const L = w.zellen(b.art, b.rot, b.x, b.z); for (const k of L) { w.faelle(k, true); if (H[k] !== b.h) { H[k] = b.h; } if (K.gehege) G[k] = BI[b.biom]; else if (K.w > 2) G[k] = K.ort === 'zoo' ? PLATZ : BI.erde; schmutz(k); }
    if (!K.gehege) { const m = b.netz = new T3.Mesh(B.haus(b.art), bauStoff); m.castShadow = m.receiveShadow = true; const vor = { station: -.4, praxis: -.2, kueche: -.2, lager: -.2 }[b.art] || 0; const x = b.x + sin(ry)*vor, z = b.z + cos(ry)*vor; punkt(x, z, b.h*HS, m.position); dreh(x, z, ry, m.quaternion); w.wurzel.add(m); m.userData.bau = b; }
    else { const W = K.w, zaun = 'z_' + b.biom, setz = (lx, lz, r, t) => { const x = b.x + lx*cos(ry) + lz*sin(ry), z = b.z - lx*sin(ry) + lz*cos(ry); return neuDing(t, x, z, ry + r, 1, 1, b.id); }; const e = W/2 - .35;
      for (let i = 0; i < W/2; i++) { const l = -W/2 + 1 + i*2, mitte = i === floor(W/4); setz(l, e, 0, mitte ? 'tor' : zaun); setz(l, -e, PI, zaun); setz(e, l, PI/2, zaun); setz(-e, l, -PI/2, zaun); }
      for (const [t, u, v] of DEKO[b.biom]) { const q = setz(u*(W/2 - .6), v*(W/2 - .6), u*9, t); q.s = W > 10 ? 1 : .72; } if (W > 16) for (const [t, u, v] of DEKO[b.biom]) setz(v*.8*(W/2 - 1), -u*.75*(W/2 - 1), v*7, t).s = .9; b.rohr = dinge.filter(q => q.b === b.id && q.an); }
    if (schnell) b.rohr = null; w.neu = true;
  }
  w.fertig = b => { stelle(b); w.geaendert(); w.staub(b.x, b.z, 30, 0xe8d7b5, { br: B.KATALOG[b.art].w, v: 4 }); };
  w.abriss = b => { raeume(b); for (const k of w.zellen(b.art, b.rot, b.x, b.z)) { fest[k] = -1; if (G[k] !== BI.meer) { G[k] = G0[k] === PLATZ ? BI.zoo : natur(k); } schmutz(k); } w.bauten.splice(w.bauten.indexOf(b), 1); w.staub(b.x, b.z, 24, 0xc9b59a, { br: B.KATALOG[b.art].w, v: 4 }); w.vergiss(); w.geaendert(); };
  /* Umzug: alter Platz wird frei, am neuen Platz steht es sofort fertig und der Boden wird mit geebnet */
  w.verschiebe = (b, x, z, rot, biom, h) => { const ax = b.x, az = b.z; raeume(b); for (const k of w.zellen(b.art, b.rot, b.x, b.z)) { if (k < 0) continue; if (fest[k] === b.id) fest[k] = -1; if (G[k] !== BI.meer) { G[k] = G0[k] === PLATZ ? BI.zoo : natur(k); } schmutz(k); } w.staub(ax, az, 18, 0xc9b59a, { br: B.KATALOG[b.art].w, v: 3 });
    Object.assign(b, { x, z, rot, h, biom: biom || b.biom }); for (const k of w.zellen(b.art, rot, x, z)) fest[k] = b.id; stelle(b); w.staub(x, z, 30, 0xe8d7b5, { br: B.KATALOG[b.art].w, v: 4 }); w.vergiss(); if (w.beiUmzug) w.beiUmzug(b, ax, az); w.geaendert(); };
  w.lagerBau = []; w.lagereBau = b => { w.lagerBau.push([b.art, b.biom || null]); w.abriss(b); };
  w.bauAn = k => k < 0 || fest[k] < 0 || fest[k] === 9999 ? null : w.bauten.find(b => b.id === fest[k]) || null;
  w.oeffne = p => { if (w.stand.offen.has(p)) return; w.stand.offen.add(p); hecke(); const [x, z] = w.parzMitte(p); w.staub(x, z, 26, 0xffc93d, { br: 20, v: 3 }); w.vergiss(); w.geaendert(); };
  w.gehege = () => w.bauten.filter(b => b.fertig && B.KATALOG[b.art].gehege).map(b => { const [a, c] = masse(b.art, b.rot); return { id: b.id, biom: b.biom, art: b.art, x: b.x, z: b.z, w: a, d: c, rot: b.rot }; });
  w.begehbar = (x, z) => { const k = ix(x, z); return k >= 0 && H[k] > 0 && G[k] !== LAVA && fest[k] < 0 && (zelle[k] < 0 || B.KLEIN.test(dinge[zelle[k]].typ)); };

  /* ---------- Speichern ---------- */
  w.geaendert = () => { kand = null; grV++; if (w.beiAenderung) w.beiAenderung(); };
  const packe = L => { let s = '', v = 0; for (const k of L) { s += (k - v).toString(36) + ';'; v = k; } return s; };
  w.sichere = () => { let s = '', v = 0; const weg = [], neu = []; for (let k = 0; k < GES; k++) { if (rand[k]) continue; if (H[k] !== H0[k] || G[k] !== G0[k]) { s += (k - v).toString(36) + ',' + (H[k] + 20).toString(36) + ',' + G[k].toString(36) + ';'; v = k; } const d = natK[k]; if (d >= 0 && !dinge[d].an) weg.push(k); } for (const d of dinge) if (d.b === -1 && d.an && !d.nat) neu.push([d.typ, +d.x.toFixed(1), +d.z.toFixed(1), +d.ry.toFixed(1), +d.s.toFixed(2), +d.ton.toFixed(2)]);
    return { v: 2, wuchs: w.wuchs, boden: s, weg: packe(weg), neu, offen: [...w.stand.offen], bauten: w.bauten.map(b => [b.art, b.rot, b.x, b.z, b.biom, b.h, b.fertig ? 1 : 0]), lager: w.lagerBau.slice(), zeichen: w.zeichen.filter(m => m.userData.bewegt).map(m => { const u = m.userData; return [u.id, u.x, u.z, +u.ry.toFixed(3), u.lager ? 1 : 0]; }) }; };
  w.lade = d => { if (!d || d.v !== 1 && d.v !== 2) return false; const e = d.v === 1, um = v => e ? v % ALT + VERS + (floor(v/ALT) + VERS)*N : v; let v = 0; for (const t of d.boden.split(';')) { if (!t) continue; const [a, b, c] = t.split(',').map(q => parseInt(q, 36)); v += a; const k = um(v); if (k >= 0 && k < GES && BN[c]) { H[k] = b - 20; G[k] = c; } }
    const raus = i => { if (i >= 0 && dinge[i] && dinge[i].an) { dinge[i].an = false; if (zelle[dinge[i].k] === i) zelle[dinge[i].k] = -1; } }; if (e) for (const i of d.weg) raus(i); else { let k = 0; for (const t of d.weg.split(';')) if (t) raus(natK[k += parseInt(t, 36)]); }
    for (const q of d.neu) neuDing(...q); w.stand.offen = new Set([...START, ...d.offen.filter(p => p >= 0 && p < PARZ.length)]); for (const b of d.bauten) if (B.KATALOG[b[0]]) setzeBau(...b); w.lagerBau = (d.lager || []).filter(q => B.KATALOG[q[0]]);
    for (const [id, x, z, ry, lag] of d.zeichen || []) { const m = w.zeichen.find(m => m.userData.id === id); if (!m) continue; if (lag) { zLos(m); m.userData.lager = m.userData.bewegt = true; m.visible = false; } else zStell(m, x, z, ry); } return true; };
  const setzeBau = (art, rot, x, z, biom, h, fertig) => { const b = { id: nr++, art, rot, x, z, biom, h, fertig: false, t: 0 }; w.bauten.push(b); for (const k of w.zellen(art, rot, x, z)) if (k >= 0) fest[k] = b.id; if (fertig) stelle(b, true); else schnurgeruest(b); };
  const ANFANG = [['brunnen',0,0,92],['kiosk',1,-9,89],['kueche',3,8,90],['klein',1,-7,78,'bambus'],['klein',3,7,78,'eis'],['mittel',2,-24,76,'savanne'],['laterne',0,-2.5,71.5],['laterne',0,2.5,71.5],['laterne',0,-2.5,63.5],['laterne',0,2.5,63.5],['laterne',0,-5.5,97.5],['laterne',0,5.5,97.5],['bank',1,-5.5,94],['bank',3,5.5,94],['beet',0,-5,64],['beet',0,-8,64],['beet',0,5,64],['beet',0,8,64],['beet',0,5,71],['beet',0,8,71],['bank',0,-5,71.5],['bank',0,-8,71.5]];

  /* ---------- Aufbau in Schritten ---------- */
  const land = () => { w.wuchs = o.daten && o.daten.v === 2 ? clamp(o.daten.wuchs | 0, 0, MAXW) : 0; if (w.wuchs) landung(60, RAD[w.wuchs] + 40, w.wuchs); };
  w.schritte = [['Bäume pflanzen', () => { saat(); dinge.forEach((d, i) => { natK[d.k] = i; d.nat = true; }); }], ['Neues Land heben', land], ['Zoo aufbauen', () => { if (!(o.daten && w.lade(o.daten))) for (const [art, rot, x, z, biom] of ANFANG) setzeBau(art, rot, x, z, biom || null, 3, 1); hecke(); }], ['Baumformen schnitzen', () => { for (const t in arten) { B.teil(t, 'grob'); B.teil(t, 'fern'); } }], ['Blätter anmalen', () => { for (const t in arten) B.teil(t, 'fein'); }],
    ['Meer einlassen', () => { saum(); wasser(); wasserNeu = false; }], ...[0,1,2,3].map(i => ['Berge aufschütten', () => { for (let c = i; c < grob.length; c += 4) netzBau(grob[c]); }])];

  /* ---------- Jeden Frame ---------- */
  let zeit = 0, rauchT = 0;
  w.update = (dt, nah) => {
    zeit += dt; uni.uT.value = zeit; if (wasserNeu) { wasserNeu = false; saum(); wasser(); parzSchilder(); }
    umLauf(dt);
    if (weggang.length) { for (const f of weggang) f.t += dt/.7; weggang = weggang.filter(f => f.t < 1); w.neu = true; }
    for (const b of w.bauten) if (b.fertig && b.t < 1) { b.t = min(1, b.t + dt/1.1); const u = b.t, e = u < 1 ? 1 - Math.pow(1 - u, 3)*cos(u*9) : 1; if (b.netz) b.netz.scale.set(1, max(.02, e), 1); if (b.rohr) { b.rohr.forEach((q, i) => { const v = clamp(u*1.6 - i/b.rohr.length*.6); q.dh = (1 - v)*(1 - v)*-2.4; }); w.neu = true; if (u >= 1) b.rohr = null; } if (Math.random() < dt*26 && u < .8) w.staub(b.x + (Math.random() - .5)*B.KATALOG[b.art].w, b.z + (Math.random() - .5)*B.KATALOG[b.art].d, 2); }
    if ((rauchT -= dt) < 0) { rauchT = .22; wurf(VULKAN[0], VULKAN[1], 17, [0x8a7a80, 0x9d8d92, 0xff9a4a][floor(Math.random()*2.4)], { br: 5, v: 1.4, auf: 3.4, g: -.1, s: 1.1, l: 4.5 }); }
    if (tAn) { let leb = 0; for (let i = 0; i < TN; i++) { const p = teilchen[i]; if (p.l > 0) { leb = 1; p.l -= dt; p.vh += p.g*dt; p.x += p.vx*dt; p.z += p.vz*dt; p.h += p.vh*dt; dreh(p.x, p.z, p.l, qt); tm.setMatrixAt(i, mt.compose(punkt(p.x, p.z, p.h, ps), qt, sk.setScalar(p.l > 0 ? p.s*min(1, p.l/p.L*2.2) : .0001))); } else tm.setMatrixAt(i, mt.makeScale(0, 0, 0)); } tm.instanceMatrix.needsUpdate = true; tAn = leb; }
    for (let i = 0; i < 30; i++) { const a = hash(i, 1, 1)*TAU + zeit*.006*(1 + hash(i, 2, 1)), r = i < 16 ? 60 + hash(i, 3, 1)*150 : 70 + hash(i, 3, 1)*130, x = sin(a)*r + (i < 16 ? 0 : SUED), z = cos(a)*r, s = (.55 + hash(i, 4, 1)*.7)*(1 - nah); wolken.setMatrixAt(i, mt.compose(punkt(x, z, 34 + hash(i, 5, 1)*8, ps), dreh(x, z, a + 1, qt), sk.setScalar(max(.0001, s)))); } wolken.instanceMatrix.needsUpdate = true; wolken.visible = nah < .99;
    for (const m of w.zeichen) if (m.userData.t === 'schwebe') punkt(m.userData.x, m.userData.z, m.userData.h + sin(zeit*.6 + m.userData.ry)*.5, m.position);
    if (w.welle.value < 9000) for (const m of w.zeichen) m.visible = !m.userData.lager && m.userData.bo < w.welle.value - 4; else if (w.welleAlt) for (const m of w.zeichen) m.visible = !m.userData.lager; w.welleAlt = w.welle.value < 9000;
  };
  /* Vorschau-Gruppe zum Platzieren und für die Bildchen */
  w.gruppe = (art, biom, stoff_ = bauStoff) => { const G_ = new T3.Group(), K = B.KATALOG[art], add = (t, x, z, r, s = 1) => { const m = new T3.Mesh(B.teil(t, 'fein'), stoff_); m.position.set(x, 0, z); m.rotation.y = r; m.scale.setScalar(s); G_.add(m); }; if (!K.gehege) { G_.add(new T3.Mesh(B.haus(art), stoff_)); return G_; }
    const W = K.w, e = W/2 - .35; for (let i = 0; i < W/2; i++) { const l = -W/2 + 1 + i*2; add(i === floor(W/4) ? 'tor' : 'z_' + biom, l, e, 0); add('z_' + biom, l, -e, PI); add('z_' + biom, e, l, PI/2); add('z_' + biom, -e, l, -PI/2); } for (const [t, u, v] of DEKO[biom]) add(t, u*(W/2 - .6), v*(W/2 - .6), u*9, W > 10 ? 1 : .72); return G_; };
  return w;
}
g.Insel = { version: 3, R, BODEN, REGION, RING, START, RAD, MAXW, punkt, dreh, flach, baue };
})(window);
