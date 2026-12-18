/* Bauten – Voxel-Baukasten der Zooinsel: Pflanzen, Felsen, Wahrzeichen, Häuser, Zäune
   Braucht THREE (0.158) und ZooTiere. Alle Maße in Metern, Boden y = 0, Vorderseite zeigt nach +Z.

   Bauten.teil('baum', 'fein')      // Geometrie eines Pflanzen- oder Zaunteils, Stufe 'fein', 'grob' oder 'fern'
   Bauten.haus('station')            // Geometrie eines Gebäudes
   Bauten.KATALOG                    // alles, was man bauen kann: Name, Maße, Ort, Text
*/
(function (g) {
'use strict';
const T3 = g.THREE, { Netz, voxel, E, R, C, mix, hash } = g.ZooTiere.bau;
const { sin, cos, abs, min, max, floor, hypot, atan2 } = Math, TAU = Math.PI*2;
let vs = .25;

/* ---------- Werkzeug: alles in Metern ---------- */
const V = (n, prims, f, o = {}) => voxel(n, prims, typeof f === 'number' ? () => f : (x, y, z, h) => f(x*vs, y*vs, z*vs, h), 0, { k: 0, ton: .05, ...o, schnitt: o.schnitt && ((x, y, z) => o.schnitt(x*vs, y*vs, z*vs)) });
const M = (x0, y0, z0, x1, y1, z1) => R((x0+x1)/2/vs, (y0+y1)/2/vs, (z0+z1)/2/vs, abs(x1-x0)/2/vs, abs(y1-y0)/2/vs, abs(z1-z0)/2/vs, .01);
const S = (a, b, c, d, e, f, r, q = r) => C(a/vs, b/vs, c/vs, d/vs, e/vs, f/vs, r/vs, q/vs);
const K = (x, y, z, a, b, c, p) => E(x/vs, y/vs, z/vs, a/vs, b/vs, c/vs, p);
const P = (x0, y0, z0, x1, y1, z1, t) => ({ b: [x0/vs, y0/vs, z0/vs, x1/vs, y1/vs, z1/vs], d: (x, y, z) => t(x*vs, y*vs, z*vs) ? -1 : 1 });
const bild = (n, zeilen, pal, x, y, z, ps = .16) => zeilen.forEach((r, j) => [...r].forEach((c, i) => { if (pal[c] !== undefined) { const X = x + (i - r.length/2)*ps, Y = y + (zeilen.length/2 - j - 1)*ps; BILDER.push([X, Y, z, ps, pal[c]]); } }));
let BILDER = [];
function modell(fn, v = .25) {
  vs = v; BILDER = []; const n = new Netz(); fn(n); const q = n.geometrie(false); q.scale(vs, vs, vs);
  if (!BILDER.length) return q;
  // Pixelbilder als flache Würfel anhängen (eigenes, feineres Raster)
  const p = [...q.attributes.position.array], no = [...q.attributes.normal.array], c = [...q.attributes.color.array], ix = q.index ? [...q.index.array] : [...Array(p.length/3).keys()], col = new T3.Color();
  for (const [x, y, z, s, f] of BILDER) { const b = p.length/3; col.setHex(f); p.push(x,y,z, x+s,y,z, x+s,y+s,z, x,y+s,z); for (let i = 0; i < 4; i++) { no.push(0,0,1); c.push(col.r, col.g, col.b); } ix.push(b,b+1,b+2,b,b+2,b+3); }
  const r = new T3.BufferGeometry(); r.setAttribute('position', new T3.Float32BufferAttribute(p, 3)); r.setAttribute('normal', new T3.Float32BufferAttribute(no, 3)); r.setAttribute('color', new T3.Float32BufferAttribute(c, 3)); r.setIndex(ix); return r;
}
const band = (y, s = .5) => floor(y/s + 100) % 2;
const rinde = (x, y) => band(y, .5) ? 0xb57f4c : 0x9a6a3e;
const balken = 0x7a4d2b, latte = (x, y, z) => band(x + z, .5) ? 0xd9a866 : 0xc8934f;

/* ---------- Pflanzen und Felsen ---------- */
const krone = (a, b, c) => (x, y, z, h) => h > .9 ? c : h > .45 ? a : b;
const PFL = {
  baum: n => { V(n, [S(0,-.4,0,0,2.4,0,.38,.28)], rinde); V(n, [K(0,3.5,0,1.7,1.5,1.7), K(.8,2.9,.5,1.1,.85,1.1), K(-.9,3,-.3,1,.8,1)], krone(0x6fbf55, 0x5aa848, 0x9ddc74), { k: 1.5, flaum: .35 }); },
  eiche: n => { V(n, [S(0,-.4,0,0,2.6,0,.5,.36), S(0,2,0,1.2,3.4,.3,.24), S(0,2,0,-1.2,3.2,-.3,.24)], rinde); V(n, [K(0,4.5,0,2.2,1.6,2.1), K(1.5,3.7,.6,1.4,1,1.4), K(-1.5,3.6,-.4,1.5,1.1,1.5)], krone(0x579f49, 0x458a3f, 0x82c463), { k: 1.5, flaum: .4 }); },
  tanne: n => { V(n, [S(0,-.4,0,0,1,0,.28)], 0x7a5236); for (let i = 0; i < 4; i++) V(n, [S(0,.9+i*.9,0,0,1.8+i*.9,0,1.5-i*.33,.2)], krone(0x3f8f58, 0x357f4e, 0x6fba74)); },
  stamm: n => { V(n, [S(-1.1,.28,0,1.1,.28,0,.34)], (x, y, z, h) => abs(x) > 1.2 ? 0xe7c98a : y > .5 && h > .5 ? 0x6fb04e : 0x8a5c3a); },
  stumpf: n => V(n, [S(0,-.3,0,0,.35,0,.4)], (x, y) => y > .5 ? 0xe7c98a : 0x8a5c3a),
  busch: n => V(n, [K(0,.4,0,.95,.75,.85), K(.7,.25,.3,.6,.55,.6)], krone(0x5dac4c, 0x4f9a43, 0xa8dc7a), { k: 1.5, flaum: .4, schnitt: (x, y) => y > -.2 }),
  farn: n => { for (let b = 0; b < 6; b++) { const w = b*1.05; V(n, [S(0,0,0,cos(w)*.55,.75,sin(w)*.55,.16), S(cos(w)*.55,.75,sin(w)*.55,cos(w)*1.05,.45,sin(w)*1.05,.16,.1)], 0x58b35a, { ton: .14 }); } },
  fels: n => V(n, [K(0,0,0,1.1,.95,.9,2.8), K(.85,-.1,.35,.65,.6,.6,2.8)], (x, y) => y > .65 ? 0xc9c4bd : 0xa9a39b, { schnitt: (x, y) => y > -.25, ton: .08 }),
  bambus: n => { for (let j = 0; j < 5; j++) { const X = (hash(j,1,1) - .5)*1.5, Z = (hash(j,2,1) - .5)*1.4, h = 3 + hash(j,3,1)*2.2; V(n, [S(X,-.3,Z,X + .12,h,Z,.15)], (x, y) => floor(y/vs + .01) % 5 === 0 ? 0x4f9440 : 0x93d562); V(n, [K(X + .3,h,Z,.6,.22,.42), K(X - .35,h*.74,Z + .2,.5,.2,.32)], 0x62b04a, { flaum: .4 }); } },
  kirsche: n => { V(n, [S(0,-.3,0,0,2,0,.34), S(0,1.5,0,1,2.6,.2,.22), S(0,1.5,0,-1,2.6,-.2,.22)], 0x8a5a48); V(n, [K(1,3,.2,1.15,.85,1.1), K(-1,3,-.2,1.2,.9,1.1), K(0,3.6,0,1.25,.85,1.2)], krone(0xffa9c8, 0xff97bb, 0xffe3ee), { k: 1.6, flaum: .4 }); },
  urwald: n => { V(n, [S(0,-.4,0,.2,5,0,.5,.34), S(0,0,0,.9,-.2,.5,.26), S(0,0,0,-.8,-.2,-.6,.26)], 0x7a5a3a); V(n, [K(.2,6,0,2.6,1.1,2.4), K(1.3,5.2,.8,1.6,.8,1.5), K(-1.4,5,-.6,1.5,.8,1.4)], krone(0x3f9a50, 0x328646, 0x7bc65a), { k: 1, flaum: .45 }); V(n, [S(1.8,4.6,.8,1.8,2.6,.8,.1), S(-1.6,4.4,-.4,-1.6,2.2,-.4,.1)], 0x5fae48); },
  palme: n => { V(n, [S(0,-.3,0,.5,3.7,0,.32,.24)], (x, y) => band(y, .5) ? 0x9b6b3d : 0x7f5530); for (let b = 0; b < 7; b++) { const w = b/7*TAU, c = cos(w), s = sin(w); V(n, [S(.5,3.8,0,.5+c*1.2,4.2,s*1.2,.26), S(.5+c*1.2,4.2,s*1.2,.5+c*2.2,3,s*2.2,.26,.15)], b % 2 ? 0x55b04c : 0x459a44, { ton: .1 }); } V(n, [K(.9,3.5,.2,.25,.25,.25), K(.2,3.5,.3,.25,.25,.25)], 0x6b4a2a); },
  kaktus: n => { V(n, [S(0,-.3,0,0,2.6,0,.42), S(0,1.2,0,.95,1.2,0,.28), S(.95,1.2,0,.95,2,0,.28), S(0,.8,0,-.9,.8,0,.26), S(-.9,.8,0,-.9,1.5,0,.26)], (x, y, z, h) => h > .93 ? 0xfff2c4 : band(x + z, .25) ? 0x63ad5e : 0x4c8f4c); V(n, [K(0,3.1,0,.35,.22,.35)], 0xff6f9a); },
  rotfels: n => V(n, [S(0,-.4,0,0,1.9,0,1.15,.75), S(1.1,-.4,.4,1.1,.7,.4,.7,.5)], (x, y, z, h) => band(y, .75) ? 0xd08a56 : y > 2.2 ? 0xf0bd84 : 0xb56a40, { ton: .08 }),
  knochen: n => { V(n, [S(-1.8,.3,0,1.8,.4,0,.22)], 0xf4ead0); for (let i = 0; i < 4; i++) for (const s of [-1, 1]) V(n, [S(-1.2+i*.8,.4,0,-1.2+i*.8,1.2,s*.8,.16), S(-1.2+i*.8,1.2,s*.8,-1.2+i*.8,.1,s*1.1,.16)], 0xf4ead0); V(n, [K(2.3,.5,0,.6,.5,.5)], (x, y, z) => abs(abs(z) - .3) < .14 && x > 2.2 && y > .5 ? 0x6b4a35 : 0xfff6e0); },
  akazie: n => { V(n, [S(0,-.3,0,.25,2.2,0,.36,.28), S(.25,2.2,0,-.8,3.5,0,.25), S(.25,2.2,0,1.3,3.5,.2,.25)], 0x8a5c3a); V(n, [K(.2,3.9,0,2.7,.5,2.1), K(-.5,4.4,0,1.5,.4,1.3)], krone(0x93b243, 0x83a23a, 0xc3d66a), { flaum: .4 }); },
  halm: n => { for (let b = 0; b < 8; b++) V(n, [S((hash(b,1,6)-.5)*1.1,-.2,(hash(b,2,6)-.5)*1.1,(hash(b,3,6)-.5)*1.4,.6+hash(b,4,6)*.8,(hash(b,5,6)-.5)*1.4,.11)], b % 3 ? 0xd9b84e : 0xf0dc8a, { ton: .1 }); },
  schilf: n => { for (let b = 0; b < 7; b++) { const x = (hash(b,1,7)-.5)*1.2, z = (hash(b,2,7)-.5)*1.2, h = 1 + hash(b,4,7)*.8; V(n, [S(x,-.4,z,x+.1,h,z,.1)], 0x6fb04e); if (b % 2) V(n, [S(x+.1,h,z,x+.1,h+.35,z,.15)], 0x8a5c3a); } },
  schneetanne: n => { V(n, [S(0,-.4,0,0,1,0,.28)], 0x6d5244); for (let i = 0; i < 4; i++) V(n, [S(0,.8+i*.85,0,0,1.6+i*.85,0,1.35-i*.3,.18)], (x, y, z, h) => (y - .8) % .85 > .4 || h > .8 ? 0xffffff : 0x4f93a8); },
  eis: n => V(n, [S(0,-.4,0,.2,2.2,0,.7,.4), S(.9,-.4,.3,1.2,1.1,.4,.5,.3), S(-.8,-.4,-.2,-1.1,.9,-.3,.5,.3)], (x, y, z, h) => h > .9 ? 0xffffff : mix(0x7cc2f2, 0xe2f5ff, y/2.4)),
  kohlbaum: n => { V(n, [S(0,-.4,0,.2,2.6,0,.36,.24), S(.1,1.4,0,1.2,2.9,.2,.2,.13), S(.1,1.9,0,-1,3.3,-.2,.2,.13), S(.2,2.6,0,.5,3.8,.4,.18,.12)], (x, y, z, h) => h > .95 ? 0xff8a2e : 0x4a3a3c); },
  basalt: n => { for (const [x, z, h] of [[0,0,2.4],[.75,.2,1.6],[-.7,.3,1.2],[.2,-.75,1.8],[-.5,-.6,.8]]) V(n, [M(x-.38,-.4,z-.38,x+.38,h,z+.38)], (a, y, b, q) => y > h - .3 ? 0x8a7a80 : q > .95 ? 0xff7a2a : 0x57474c, { ton: .08 }); },
  zauberbaum: n => { V(n, [S(0,-.4,0,.2,1.6,.1,.36,.26), S(.2,1.6,.1,-.2,3,0,.26)], 0xfff0e4); V(n, [K(-.2,3.8,0,1.8,1.25,1.7), K(1,3.2,.5,1.05,.75,1), K(-1.3,3.1,-.4,1,.7,1)], krone(0xd9a0ff, 0xc58af5, 0xffd9fb), { k: 1.5, flaum: .35 }); },
  kristall: n => { V(n, [S(0,-.4,0,.25,2.1,.1,.5,.14), S(.7,-.4,.25,1.2,1.2,.5,.36,.1), S(-.6,-.4,-.1,-1,1,-.3,.34,.1)], (x, y) => mix(0x8fe0ff, 0xffffff, y/2.3)); },
  riesenpilz: n => { V(n, [S(0,-.3,0,0,1.7,0,.3)], 0xfff6ea); V(n, [K(0,1.7,0,1.25,.85,1.25,2.2)], (x, y, z, h) => h > .84 ? 0xffffff : 0xff6f9a, { schnitt: (x, y) => y > 1.5 }); },
  pilz: n => { for (const [x, z, h] of [[0,0,.5],[.4,.25,.35],[-.3,.35,.3]]) { V(n, [M(x-.1,0,z-.1,x+.1,h,z+.1)], 0xfff6ea); V(n, [M(x-.28,h,z-.28,x+.28,h+.18,z+.28), M(x-.16,h+.18,z-.16,x+.16,h+.3,z+.16)], (a, y, b, q) => q > .8 ? 0xffffff : 0xe2504a); } },
  blume: n => { for (const [x, z, i] of [[0,0,0],[.5,.25,1],[-.4,.4,2],[.15,-.5,3]]) { V(n, [M(x-.05,-.1,z-.05,x+.05,.4,z+.05)], 0x5dac4c); V(n, [M(x-.18,.4,z-.06,x+.18,.5,z+.06), M(x-.06,.4,z-.18,x+.06,.5,z+.18)], (a, y, b) => hypot(a - x, b - z) < .07 ? 0xffc93d : [0xffffff, 0xff9ec4, 0xffd84d, 0xb9a0ff][i]); } } };
const GROB = { bambus: .3, farn: .3, kaktus: .34, kohlbaum: .34, palme: .4, halm: .3, schilf: .3, kristall: .34, schneetanne: .4, tanne: .4, zauberbaum: .42 }, FERN = { bambus: .42, kaktus: .5, kohlbaum: .42, kristall: .5, riesenpilz: .6, schilf: .4, rotfels: .6 }, FEIN = { urwald: .32, eiche: .3, akazie: .3, blume: .12, pilz: .12, halm: .16, schilf: .16, farn: .18 }, KLEIN = /^(blume|pilz|halm|farn|schilf|stumpf)$/;

/* ---------- Zäune, 2 m breit, stehen auf der Kante z = 0 ---------- */
const ZAUN = {
  z_bambus: n => { for (let i = 0; i < 8; i++) { const h = 1.5 + hash(i + 9, 1, 2)*.4, x = -1 + i*.25; V(n, [M(x,-.5,-.12,x+.25,h,.12)], (a, y) => floor(y/.125) % 5 === 0 ? 0xa98b3e : i % 2 ? 0xdcc06a : 0xcfb05a); } V(n, [M(-1,.5,-.25,1,.65,.25), M(-1,1.2,-.25,1,1.35,.25)], 0x8a5c3a); },
  z_dschungel: n => { V(n, [M(-1,-.5,-.25,1,.75,.25)], (x, y) => (floor(y/.25)*3 + floor(x/.125) + 60) % 6 === 0 ? 0x7c8474 : 0xa3ab96); V(n, [M(-1,.75,-.12,-.75,1.9,.12), M(-1,1.1,-.1,1,1.25,.1), M(-1,1.6,-.1,1,1.75,.1)], rinde); V(n, [K(.3,.85,.1,.45,.3,.25)], 0x4fa65a, { ton: .14 }); },
  z_wueste: n => V(n, [M(-1,-.5,-.25,1,.9,.25), M(-1,.9,-.25,0,1.25,.25)], (x, y, z, h) => y > 1.1 || x > 0 && y > .75 ? 0xf6d6a0 : h > .9 ? 0xb9703f : 0xdca066),
  z_savanne: n => { V(n, [M(-1,-.5,-.2,-.7,1.8,.2)], (x, y) => y > 1.65 ? 0xd9ab72 : 0x93623a); V(n, [S(-1,.5,0,1,.5,0,.18), S(-1,1.2,0,1,1.2,0,.18)], (x, y, z, h) => h > .8 ? 0xc08a55 : 0xa97446); },
  z_eis: n => V(n, [M(-1,-.5,-.25,0,.9,.25), M(0,-.5,-.25,1,1.25,.25)], (x, y) => y > 1.1 || x < 0 && y > .75 ? 0xffffff : mix(0x86c8f3, 0xc6e9ff, y)),
  z_vulkan: n => { V(n, [M(-1,-.5,-.3,1,1.1,.3)], (x, y, z, h) => h > .94 ? 0xff7a2a : (floor(y/.25)*3 + floor(x/.125) + 60) % 7 === 0 ? 0x3f3236 : 0x67575c); V(n, [M(-1,1.1,-.15,-.75,2.4,.15), M(-1,1.6,-.1,1,1.75,.1), M(-1,2.1,-.1,1,2.25,.1)], 0x8a93a0); },
  z_zauber: n => { V(n, [M(-1,-.5,-.15,1,.25,.15)], 0xf3e2ff); for (let i = 0; i < 4; i++) V(n, [S(-.8+i*.5,0,0,-.8+i*.5,1.1+(i%2)*.35,0,.14)], i % 2 ? 0xc99bff : 0xffb3d9); V(n, [M(-1,.8,-.08,1,.95,.08)], 0xffe08a); },
  hecke: n => V(n, [M(-1.05,-.5,-.45,1.05,1.1,.45)], (x, y, z, h) => h > .93 ? 0xffffff : y > .9 ? 0x86cc58 : h > .5 ? 0x5dac4c : 0x4f9a43, { flaum: .3 }),
  tor: n => { V(n, [M(-1,-.5,-.2,-.75,2.1,.2), M(.75,-.5,-.2,1,2.1,.2), M(-1.2,2.1,-.25,1.2,2.4,.25)], balken); V(n, [M(-.75,.1,-.1,.75,.3,.1), M(-.75,1.3,-.1,.75,1.5,.1)], 0xd9a866); for (let i = 0; i < 5; i++) V(n, [M(-.7+i*.3,0,-.08,-.55+i*.3,1.7,.08)], 0xc8934f); },
  bock: n => { V(n, [M(-.6,0,-.07,-.48,1.15,.07), M(.48,0,-.07,.6,1.15,.07)], 0xd9a866); V(n, [M(-.75,.8,-.1,.75,1,.02)], 0xe7c98a); },
  schnur: n => V(n, [M(-.5,.84,-.07,.5,.98,.07)], 0xff4f3a, { ton: 0 }) };

/* ---------- Häuser ---------- */
function sattel(n, w, d, y0, hoch, f, ueb = .5) { // Satteldach, First entlang X
  const D = d/2 + ueb, linie = z => y0 + hoch*(1 - abs(z)/D) ; const W = w/2 + ueb;
  V(n, [P(-W, y0 - .5, -D, W, y0 + hoch + .6, D, (x, y, z) => { const l = linie(z); return y > l - .1 && y < l + .36 && abs(x) < W && abs(z) < D; })], f);
  V(n, [P(-W, y0 + hoch - .2, -.4, W, y0 + hoch + .7, .4, (x, y, z) => abs(z) < .3 && y < y0 + hoch + .55)], mix(f(0, 0, 0, .5), 0x000000, .18));
}
const ziegel = (a, b) => (x, y, z, h) => (floor(abs(z)/.5) % 2 ? floor(x/.5 + 100) % 2 : floor(x/.5 + 100.5) % 2) ? a : b;
function fachwerk(n, w, d, h, hoch, wand) { // Kanthölzer, Streben, Gefache
  V(n, [M(-w/2, 0, -d/2, w/2, h, d/2), P(-w/2, h - .01, -d/2, w/2, h + hoch, d/2, (x, y, z) => abs(x) > w/2 - .26 && y < h + hoch*(1 - abs(z)/(d/2 + .5)))], (x, y, z) => {
    if (y < .5) return (floor(y/.25) + floor((x + z)/.5 + 90)) % 3 ? 0xb7aea2 : 0x9d9488; // Sockel
    const stirn = abs(z) > d/2 - .26, u = stirn ? x : z, L = stirn ? w/2 : d/2; if (abs(u) > L - .26 || y < .75 || y > h - .26 && y < h + .01) return balken;
    const f = (u + L)/(stirn ? 2 : 1.5), q = f - floor(f); if (q < .13) return balken; if (f < 1 || f > L*2/(stirn ? 2 : 1.5) - 1) { const s = f < 1 ? q : 1 - q; if (abs(s - (y - .7)/(h - .8)) < .1) return balken; } return wand; });
}
const tuer = (n, x, z, f = 0x8a5c3a, b = .6) => V(n, [M(x - b, 0, z, x + b, 2.1, z + .2)], (a, y) => abs(a - x) > b - .2 || y > 1.9 ? balken : abs(a - x - .25) < .13 && abs(y - 1.1) < .13 ? 0xffd84d : f);
const fenster = (n, x, y, z) => { V(n, [M(x - .6, y, z, x + .6, y + 1.1, z + .2)], (a, b) => abs(a - x) > .4 || b < y + .2 || b > y + .9 ? 0xfff3df : abs(a - x) < .12 ? 0xfff3df : 0x9fdcf7); V(n, [M(x - .6, y - .25, z + .1, x + .6, y, z + .45)], (a, b, c, h) => h > .6 ? 0xff6f91 : 0x5dac4c); };
const PFOTE = ['.WW.WW.','.WW.WW.','W.....W','W.WWW.W','.WWWWW.','.WWWWW.','..W.W..'], KREUZ = ['..WWW..','..WWW..','WWWWWWW','WWWWWWW','WWWWWWW','..WWW..','..WWW..'], APFEL = ['...GG..','..G....','.RRRRR.','RWRRRRR','RRRRRRR','RRRRRRR','.RRRRR.'], EIS = ['..RRR..','.RRRRR.','RRWRRRR','YYYYYYY','.BBBBB.','..BBB..','...B...'];
const PAL = { W: 0xffffff, G: 0x5dac4c, R: 0xff5f7d, Y: 0xffe6a0, B: 0xd99a55 };
const tafel = (n, x, y, z, f, b) => { V(n, [M(x - .85, y - .85, z, x + .85, y + .85, z + .2)], (a, c) => max(abs(a - x), abs(c - y)) > .7 ? balken : f); bild(n, b, PAL, x, y, z + .27, .19); };

const HAUS = {
  station: n => { fachwerk(n, 7, 4, 3, 2.4, 0xfff0d6); sattel(n, 7, 4, 3, 2.4, ziegel(0xc9542a, 0xb9481f), .6);
    tuer(n, -1.6, 2, 0x2f8f74); fenster(n, 1.6, 1.1, 2); tafel(n, 0, 3.6, 3.3, 0x2f8f74, PFOTE);
    V(n, [M(-3.4,0,2.2,3.4,.25,3.2)], latte); for (const x of [-3.2, 3]) V(n, [M(x,0,2.9,x+.25,2.6,3.15)], balken); V(n, [M(-3.6,2.5,2.2,3.6,2.75,3.3)], 0xc9542a);
    V(n, [M(2.2,4.6,-1.2,2.9,6.2,-.5)], (x, y) => y > 5.9 ? 0x6b5a55 : 0xb7aea2); V(n, [M(2.2,.25,2.5,2.8,.75,2.9), M(2.3,.75,2.5,2.7,1.1,2.8)], 0xd99a55); },
  pflege: n => { for (const z of [-2.9, 2.7]) for (let i = 0; i < 4; i++) if (!(z > 0 && i === 1)) V(n, [M(-2.9+i*1.45,.5,z,-1.45+i*1.45,.7,z+.2), M(-2.9+i*1.45,1.1,z,-1.45+i*1.45,1.3,z+.2)], 0xd9a866); for (const x of [-2.9, 2.7]) V(n, [M(x,.5,-2.9,x+.2,.7,2.9), M(x,1.1,-2.9,x+.2,1.3,2.9)], 0xd9a866);
    for (let i = 0; i <= 4; i++) for (const s of [-1, 1]) { V(n, [M(-3+i*1.43,-.5,s*2.85-.12,-2.75+i*1.43,1.6,s*2.85+.12)], balken); V(n, [M(s*2.85-.12,-.5,-3+i*1.43,s*2.85+.12,1.6,-2.75+i*1.43)], balken); }
    V(n, [M(-2.6,0,-2.6,1.2,.2,-.2)], (x, y, z, h) => h > .5 ? 0xf4e2a0 : 0xe6cc78); for (const [x, z] of [[-2.6,-.4],[1,-.4],[-2.6,-2.6],[1,-2.6]]) V(n, [M(x,0,z,x+.25,2.4,z+.25)], balken);
    V(n, [P(-3,1.9,-3,1.6,3.4,.5, (x, y, z) => abs(y - 2.9 + (z + 3)*-.0 + (z + 2.8)*.2) < .2)], ziegel(0x6ea6ea, 0x5a94d8)); V(n, [M(1.4,0,1.2,2.5,.5,2)], (x, y, z) => y > .3 && abs(x - 1.95) < .4 && abs(z - 1.6) < .26 ? 0x6cc8f4 : 0x9d9488); V(n, [M(-2.4,.2,-2.4,-1.4,.9,-1.5)], 0xe6cc78); },
  praxis: n => { fachwerk(n, 5, 4, 2.75, 2.1, 0xffffff); sattel(n, 5, 4, 2.75, 2.1, ziegel(0x4fae9a, 0x429b88), .5); tuer(n, 1.2, 2, 0xe2604f); fenster(n, -1.3, 1.1, 2); tafel(n, 0, 3.55, 2.3, 0xe2504a, KREUZ); V(n, [M(-.15,2.6,2.1,.15,4.2,2.35)], balken);
    V(n, [M(-2.4,0,2.3,-.6,.75,2.9)], (x, y) => y > .6 ? 0xffffff : 0x9aa5b4); },
  lager: n => { V(n, [M(-2.3,0,-1.7,2.3,2.8,1.7)], (x, y, z) => y < .3 ? 0xb7aea2 : abs(x) > 2.05 && abs(z) > 1.45 ? 0xfff3df : band(x + z, .5) ? 0xc4493a : 0xb53f31); sattel(n, 4.6, 3.4, 2.8, 1.8, ziegel(0x6b5a55, 0x5e4e4a), .45);
    V(n, [P(-2.3,2.7,-1.7,2.3,4.6,1.7, (x, y, z) => abs(x) > 2.05 && y < 2.8 + 1.8*(1 - abs(z)/2.15))], 0xb53f31); V(n, [M(-1.1,0,1.7,1.1,2.2,1.9)], (x, y) => abs(x) > .9 || y > 2 || abs(abs(x)*1.1 - y*.5 + .05) < .12 ? 0xfff3df : 0x8f3226);
    V(n, [S(-2,.5,2.2,-1.3,.5,2.2,.5)], (x, y, z, h) => h > .5 ? 0xf0d27a : 0xdcb95c); V(n, [M(1.4,0,1.95,2.2,.7,2.5)], latte); V(n, [M(1.5,.7,2,2.1,.95,2.4)], (x, y, z, h) => h > .5 ? 0xe2504a : 0x7bc65a); },
  turm: n => { for (const a of [-1, 1]) for (const b of [-1, 1]) V(n, [S(a*1.25,-.5,b*1.25,a*.95,6,b*.95,.2)], balken); for (const s of [-1, 1]) { V(n, [S(-1.15,.6,s*1.15,1.05,3,s*1.05,.12), S(1.15,.6,s*1.15,-1.05,3,s*1.05,.12)], 0xa97446); V(n, [S(s*1.15,.6,-1.15,s*1.05,3,1.05,.12)], 0xa97446); }
    V(n, [M(-1.5,4,-1.5,1.5,4.3,1.5)], latte); for (const s of [-1, 1]) V(n, [M(-1.5,4.9,s*1.4-.1,1.5,5.1,s*1.4+.1), M(s*1.4-.1,4.9,-1.5,s*1.4+.1,5.1,1.5)], 0xd9a866); for (let i = 0; i < 8; i++) V(n, [M(-.5,.3+i*.5,1.25,.5,.45+i*.5,1.4)], 0xe7c98a); V(n, [M(-.6,0,1.2,-.4,4.3,1.45), M(.4,0,1.2,.6,4.3,1.45)], balken);
    for (let i = 0; i < 4; i++) V(n, [M(-1.9+i*.48,6+i*.35,-1.9+i*.48,1.9-i*.48,6.35+i*.35,1.9-i*.48)], i % 2 ? 0x2f8f74 : 0x3aa587); V(n, [M(-.08,7.4,-.08,.08,8.6,.08)], balken); V(n, [M(.08,8,-.05,1,8.6,.05)], 0xffc957); },
  kueche: n => { fachwerk(n, 5.4, 4, 2.75, 2.1, 0xffe9b8); sattel(n, 5.4, 4, 2.75, 2.1, ziegel(0x5dac4c, 0x4f9a43), .5); tuer(n, -1.5, 2, 0xc9542a); V(n, [M(-.2,1,2,2.3,2.2,2.2)], (x, y) => y > 2 || y < 1.2 || x < 0 || x > 2.1 ? balken : 0x4a3a44); V(n, [M(-.3,.8,2.2,2.4,1,2.8)], 0xf7ead0); tafel(n, 0, 3.55, 2.3, 0x2f8f74, APFEL); V(n, [M(-.15,2.6,2.1,.15,4.2,2.35)], balken); for (let i = 0; i < 3; i++) V(n, [M(.1+i*.75,1,2.3,.6+i*.75,1.35,2.65)], [0xe2504a, 0xffc93d, 0x7bc65a][i]); },
  kiosk: n => { V(n, [M(-1.7,0,-1.2,1.7,2.6,1)], (x, y, z) => z > .75 && y > 1 && y < 2.2 && abs(x) < 1.4 ? 0x4a3a44 : y < 1 ? 0xff8fb0 : 0xfff0e0); V(n, [M(-1.6,.9,1,1.6,1.1,1.5)], 0xf7ead0); for (let i = 0; i < 4; i++) V(n, [M(-2,2.5-i*.14,.9+i*.25,2,2.75-i*.14,1.15+i*.25)], x => floor(x/.5 + 100) % 2 ? 0xff8fb0 : 0xffffff); V(n, [M(-2,2.6,-1.4,2,2.85,1)], 0xff8fb0); tafel(n, 0, 3.6, .2, 0xfff0e0, EIS); },
  brunnen: n => { V(n, [S(0,-.3,0,0,.1,0,1.8)], (x, y, z) => hypot(x, z) < 1.4 && y > .1 ? 0x6cc8f4 : 0xd8cdbd, { schnitt: (x, y) => y < .6 }); V(n, [P(-1.9,.3,-1.9,1.9,.8,1.9, (x, y, z) => { const r = hypot(x, z); return r < 1.85 && r > 1.4; })], 0xe9dfcf); V(n, [S(0,0,0,0,1.7,0,.28)], 0xd8cdbd); V(n, [S(0,1.6,0,0,1.75,0,.8)], (x, y, z) => y > 1.8 && hypot(x, z) < .7 ? 0x8fdcff : 0xe9dfcf, { schnitt: (x, y) => y > 1.5 && y < 2.1 }); V(n, [K(0,2.4,0,.4,.5,.4)], 0xbff0ff); },
  bank: n => { V(n, [M(-.9,.45,-.25,.9,.6,.3), M(-.9,.8,-.35,.9,1.15,-.2)], latte); V(n, [M(-.8,0,-.25,-.65,.45,.25), M(.65,0,-.25,.8,.45,.25), M(-.8,.45,-.35,-.65,1.1,-.2), M(.65,.45,-.35,.8,1.1,-.2)], 0x3f5a63); },
  laterne: n => { V(n, [M(-.25,0,-.25,.25,.25,.25), M(-.08,.2,-.08,.08,2.6,.08)], 0x3f5a63); V(n, [M(-.25,2.6,-.25,.25,3.1,.25)], (x, y, z) => abs(x) > .13 && abs(z) > .13 ? 0x3f5a63 : 0xffe9a0, { ton: 0 }); V(n, [M(-.38,3.1,-.38,.38,3.25,.38), M(-.13,3.25,-.13,.13,3.4,.13)], 0x3f5a63); },
  beet: n => { V(n, [M(-.95,0,-.95,.95,.35,.95)], (x, y, z) => max(abs(x), abs(z)) > .75 ? 0xd98a66 : 0x6b4a35); for (let i = 0; i < 12; i++) { const x = -.6 + (i % 4)*.4, z = -.5 + floor(i/4)*.5, h = .6 + hash(i,2,2)*.35; V(n, [M(x-.05,.3,z-.05,x+.05,h,z+.05)], 0x5dac4c); V(n, [M(x-.15,h,z-.15,x+.15,h+.2,z+.15)], [0xff6f91, 0xffc93d, 0xffffff, 0xb08ae6][(i*7) % 4]); } },
  tribuene: n => { for (let r = 0; r < 3; r++) V(n, [M(-2.9,0,-1.4+r*-.0 + (2-r)*.9 - .4,2.9,.45+r*.55,(2-r)*.9 - .4 - .5 + .0)], (x, y) => y > .25 + r*.55 ? (floor((x+3)/1) + r) % 2 ? 0x5aa9e6 : 0xffffff : 0xb98a58); for (const s of [-1, 1]) V(n, [M(s*2.9-.12,0,-1.4,s*2.9+.12,2.4,1.4)], (x, y, z) => y < 1.1 + (1.4 - z)*.5 ? balken : 0xd9a866, { schnitt: (x, y, z) => y < 1.1 + (1.4 - z)*.5 }); } };

/* ---------- Wahrzeichen der Bereiche ---------- */
const ZEICHEN = {
  eingang: n => { for (const s of [-1, 1]) { V(n, [M(s*5-1,-.5,-1,s*5+1,5.4,1)], (x, y, z) => y > 5 ? 0xfff3df : y < .75 ? 0xa89d8e : (floor(y/.5) + floor((x + z + 80)/.75)) % 5 === 0 ? 0xe9b184 : 0xf0c296); for (let i = 0; i < 4; i++) V(n, [M(s*5-1.3+i*.33,5.4+i*.45,-1.3+i*.33,s*5+1.3-i*.33,5.85+i*.45,1.3-i*.33)], i % 2 ? 0xffffff : 0xe2604f); V(n, [M(s*5-.07,7,-.07,s*5+.07,8.8,.07)], 0x93623a); V(n, [M(s*5+.07,8.1,-.06,s*5+1.3,8.8,.06)], 0xffc957); }
    V(n, [M(-4,4.2,-.5,4,6.2,.5)], (x, y) => y > 5.9 || y < 4.5 ? 0xfff3df : 0x2f8f74); bild(n, ['YYYY..YYY...YYY.','...Y.Y...Y.Y...Y','..Y..Y...Y.Y...Y','.Y...Y...Y.Y...Y','Y....Y...Y.Y...Y','YYYY..YYY...YYY.'], { Y: 0xffe27a }, 0, 5.2, .56, .25);
    V(n, [K(0,6.8,0,.85,.8,.6), K(-.85,7.4,0,.45,.45,.3), K(.85,7.4,0,.45,.45,.3)], (x, y, z) => abs(abs(x) - .35) < .15 && abs(y - 6.95) < .2 && z > 0 ? 0x1b1720 : y < 6.5 && z > .2 ? 0xfff6ea : 0xc9542a); },
  torii: n => { for (const s of [-1, 1]) V(n, [S(s*2,-.5,0,s*1.8,4.2,0,.3)], (x, y) => y < .5 ? 0x3a3038 : 0xe2503a); V(n, [M(-2.4,3.2,-.2,2.4,3.6,.2)], 0xe2503a); V(n, [P(-3.2,4,-.5,3.2,5.2,.5, (x, y, z) => { const q = 4.1 + x*x*.05; return y > q && y < q + .6; })], (x, y) => y > 4.45 + x*x*.05 ? 0x3a3038 : 0xe2503a); V(n, [M(-.35,3.5,-.15,.35,4.2,.25)], 0xffd84d); },
  tempel: n => { const stein = (x, y, z, h) => h > .9 ? 0x6fa65e : floor(y/.25) % 4 === 3 ? 0x86907e : 0xa7ad98; for (let i = 0; i < 4; i++) V(n, [M(-5+i*1.1,i*1.1-.6,-5+i*1.1,5-i*1.1,1.1+i*1.1,5-i*1.1)], stein); V(n, [P(-1.1,-.5,0,1.1,4.6,6.4, (x, y, z) => y < (6.2 - z)*.95)], (x, y, z) => abs(x) > .85 ? 0xc9cbb4 : band(y, .25) ? 0xb9bfa8 : 0xa7ad98); V(n, [M(-1.4,4.4,-1.4,1.4,6.6,1.4)], (x, y, z, h) => z > 1.1 && abs(x) < .5 && y < 5.8 ? 0x3a3038 : stein(x, y, z, h)); V(n, [M(-1.8,6.6,-1.8,1.8,7,1.8), M(-1.1,7,-1.1,1.1,7.5,1.1)], 0xd9a441); V(n, [K(-3.6,2.4,3,1.2,.4,.5), K(3,3.4,-2,.8,.5,1.2), K(3.6,1.3,3.6,.9,.5,.9)], 0x4fa65a, { ton: .14, flaum: .4 }); },
  bogen: n => V(n, [P(-5,-1,-1.6,5,7,1.6, (x, y, z) => { const r = hypot(x*.85, y - .4), q = 1.4 - abs(y - 3)*.12 + hash(x*2, y*2, z*2)*.2; return r > 2.9 && r < 5 + (hash(x, y, 1) - .5)*.8 && abs(z) < q; })], (x, y, z, h) => [0xd08a56, 0xb56a40, 0xe0a068][floor(y/.75 + 9) % 3], { ton: .08 }),
  baobab: n => { V(n, [S(0,-.5,0,0,5,0,1.5,1.15)], (x, y, z, h) => h > .7 ? 0xb98a68 : 0xa5765a, { ton: .08 }); for (let i = 0; i < 6; i++) { const w = i/6*TAU, c = cos(w), s = sin(w); V(n, [S(0,4.6,0,c*2.6,6.6,s*2.6,.45,.2)], 0xa5765a); V(n, [K(c*2.9,7,s*2.9,1.3,.6,1.3)], krone(0x93b243, 0x83a23a, 0xc3d66a), { flaum: .4 }); } V(n, [K(0,7.4,0,1.6,.7,1.6)], krone(0x93b243, 0x83a23a, 0xc3d66a), { flaum: .4 }); },
  iglu: n => { V(n, [K(0,0,0,2.4,2.3,2.4,2)], (x, y, z) => (floor(y/.5)*2 + floor(atan2(x, z)*3 + 20)) % 4 === 0 || band(y, .5) && abs(y % .5) < .13 ? 0xbfe2f8 : 0xffffff, { schnitt: (x, y) => y > -.5 }); V(n, [P(-1.1,-.5,1.6,1.1,1.7,3.4, (x, y) => hypot(x, y) < 1.1)], (x, y, z) => hypot(x, y) < .75 ? 0x4a6a8a : 0xe6f4ff); },
  schwebe: n => { V(n, [S(0,-2.8,0,0,-.4,0,.3,2.6)], (x, y, z, h) => y > -.8 ? 0xb58ad0 : mix(0x8a6a9a, 0x6a4f7a, -y/4), { flaum: .5, schnitt: (x, y) => y < 0 }); V(n, [S(0,.1,0,0,.12,0,2.9)], krone(0xb8e28a, 0xa6d47a, 0xffffff), { schnitt: (x, y) => y > 0 && y < .5 }); V(n, [S(.4,0,.2,.2,2.2,0,.3)], 0xfff0e4); V(n, [K(.2,3,0,1.5,1.1,1.4)], krone(0x8fe8dc, 0x74d4ca, 0xffffff), { flaum: .35 }); V(n, [S(-1.5,0,.8,-1.4,1.3,.8,.3,.1)], 0xffc0e6); },
  regenbogen: n => V(n, [P(-12,-1,-.6,12,11,.6, (x, y) => { const r = hypot(x, y); return r > 7.9 && r < 11; })], (x, y) => [0xff6f7d, 0xffab4d, 0xffe25f, 0x7fd977, 0x6cc4ff, 0xb48cff][max(0, min(5, floor((11 - hypot(x, y))/.52)))], { ton: 0 }),
  bruecke: n => { V(n, [P(-5.5,-1,-1.9,5.5,1.6,1.9, (x, y, z) => { const q = .75 - x*x*.026; return y < q && y > q - .3; })], (x) => floor(x/.5 + 100) % 2 ? 0xd9a866 : 0xc8934f); for (const s of [-1, 1]) { V(n, [P(-5.5,0,s*1.75-.15,5.5,2.4,s*1.75+.15, (x, y) => { const q = 1.75 - x*x*.026; return y < q && y > q - .28; })], balken); for (let i = -2; i <= 2; i++) V(n, [M(i*2.2-.15,-1.6 - 0,s*1.75-.18,i*2.2+.15,1.9 - i*i*4.84*.026,s*1.75+.18)], balken); } },
  weltenbaum: n => { const st = (x, y, z, h) => h > .8 ? 0xc99a6a : band(y, 1) ? 0xb08054 : 0x9c6d45; V(n, [S(0,-1,0,0,15,0,2.4,1.5), S(0,-.5,0,5,-1,2,1.2,.4), S(0,-.5,0,-4.6,-1,2.6,1.2,.4), S(0,-.5,0,.5,-1,-5,1.2,.4), S(0,11,0,6,17,1,1,.5), S(0,12,0,-5.6,17.6,-2,1,.5), S(0,11,0,1,17,-5.6,1,.5)], st); const k = [0x8fe08a, 0xffc1e0, 0xffe27a, 0x9fd8ff, 0xd9a0ff]; [[0,20,0,6,4],[6.4,18,1,4.4,3],[-6,18.6,-2,4.6,3],[1,18,-6,4.4,3],[-1,17.4,5.6,4.2,2.8]].forEach(([x,y,z,a,b], i) => V(n, [K(x,y,z,a,b,a)], krone(k[i], mix(k[i], 0x2f7a45, .25), 0xffffff), { flaum: .5 })); V(n, [M(-.9,0,2,.9,2.6,2.7)], (x, y) => abs(x) > .6 || y > 2.3 ? balken : 0xffe9a0); },
  schild: n => { V(n, [M(-1.1,0,-.1,-.9,1.9,.1), M(.9,0,-.1,1.1,1.9,.1)], 0x93623a); V(n, [M(-1.4,.9,.1,1.4,2.2,.3)], (x, y) => y > 2 || y < 1.1 || abs(x) > 1.2 ? 0x2b2b33 : floor((x + y)/.5 + 50) % 2 ? 0xffc93d : 0x2b2b33); },
  wolke: n => V(n, [K(0,0,0,5,2,3), K(3.6,-.4,.8,3.2,1.5,2.3), K(-3.6,-.5,-.5,3,1.4,2.1)], 0xffffff, { ton: .02 }) };
const ZV = { weltenbaum: .5, tempel: .25, regenbogen: .34, wolke: 1, schwebe: .3, bogen: .4, baobab: .3 };

/* ---------- Katalog ---------- */
const KATALOG = {
  station: { name: 'Auffangstation', w: 8, d: 7, ort: 'wild', text: 'Hier kommen gefangene Tiere als Erstes an.' },
  pflege: { name: 'Pflegegehege', w: 7, d: 7, ort: 'wild', text: 'Ruheplatz mit Stroh und Wasser, bis ein Tier fit ist.' },
  praxis: { name: 'Tierarzt', w: 7, d: 6, ort: 'wild', text: 'Hier werden Neuzugänge durchgecheckt.' },
  lager: { name: 'Futterlager', w: 6, d: 6, ort: 'wild', text: 'Heu, Obst und Vorräte für draußen.' },
  turm: { name: 'Ausguck', w: 4, d: 4, ort: 'wild', text: 'Von oben siehst du später, wo Tiere unterwegs sind.' },
  klein: { name: 'Kleines Gehege', w: 8, d: 8, ort: 'zoo', gehege: 1, text: '8 × 8 m, für kleine Arten.' },
  mittel: { name: 'Mittleres Gehege', w: 14, d: 14, ort: 'zoo', gehege: 1, text: '14 × 14 m, für große Katzen und Raptoren.' },
  gross: { name: 'Großes Gehege', w: 20, d: 20, ort: 'zoo', gehege: 1, text: '20 × 20 m, für Elefant, Brachiosaurus und Drache.' },
  kueche: { name: 'Futterküche', w: 6, d: 6, ort: 'zoo', text: 'Hier wird später das Futter gemacht.' },
  kiosk: { name: 'Eisbude', w: 4, d: 4, ort: 'zoo', text: 'Für die Besucher, die noch kommen.' },
  tribuene: { name: 'Tribüne', w: 6, d: 3, ort: 'zoo', text: 'Plätze mit Blick ins Gehege.' },
  brunnen: { name: 'Brunnen', w: 4, d: 4, ort: 'zoo', text: 'Mittelpunkt für einen Platz.' },
  beet: { name: 'Blumenbeet', w: 2, d: 2, ort: 'zoo', text: 'Bringt Farbe an den Weg.' },
  bank: { name: 'Bank', w: 2, d: 1, ort: 'zoo', text: 'Zum Ausruhen.' },
  laterne: { name: 'Laterne', w: 1, d: 1, ort: 'zoo', text: 'Licht für den Abend.' } };

const lager = new Map(), hol = (k, f) => { let q = lager.get(k); if (!q) lager.set(k, q = f()); return q; };
g.Bauten = { KATALOG, KLEIN, arten: [...Object.keys(PFL), ...Object.keys(ZAUN)], modell, teile: { V, M, S, K, P },
  teil: (name, stufe) => hol(name + stufe, () => ZAUN[name] ? modell(ZAUN[name], name === 'schnur' || name === 'bock' ? .07 : stufe === 'fein' ? .125 : stufe === 'grob' ? .25 : .5) : modell(PFL[name], stufe === 'fein' ? FEIN[name] || .25 : stufe === 'grob' ? GROB[name] || .5 : FERN[name] || .8)),
  haus: name => hol('h' + name, () => modell(HAUS[name], /bank|laterne|beet/.test(name) ? .13 : name === 'kiosk' ? .2 : .25)),
  zeichen: name => hol('w' + name, () => modell(ZEICHEN[name], ZV[name] || .25)) };
})(window);
