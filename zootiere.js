/* ZooTiere – Voxel-Tierbaukasten für das Zoo-Spiel
   Braucht THREE (r150 oder neuer) als globale Variable. Blickrichtung der Tiere: +Z, Boden: y = 0.

   const tier = ZooTiere.erstelle('tiger', { stufe: 1, fell: 0 });   // auch weiblich: true, gr: 1.1 (Wuchs)
   scene.add(tier.gruppe);
   tier.spiele('laufen');            // weicher Übergang
   tier.setStufe(5);                 // 1..10
   tier.update(dt);                  // jeden Frame, dt in Sekunden
   tier.tempo                        // Welteinheiten/s, passend zur aktuellen Animation
*/
(function (g) {
'use strict';
const THREE = g.THREE, PI = Math.PI, TAU = PI * 2;
const sin = Math.sin, cos = Math.cos, abs = Math.abs, max = Math.max, min = Math.min, sqrt = Math.sqrt;
const clamp = (v, a = 0, b = 1) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
const glatt = (a, b, v) => { v = clamp((v - a) / (b - a)); return v * v * (3 - 2 * v); };

/* ---------- Zufall / Rauschen ---------- */
function hash(x, y, z) {
  let h = Math.imul(Math.floor(x) * 374761393 + Math.floor(y) * 668265263 + Math.floor(z) * 2147483647 | 0, 1274126177);
  h ^= h >>> 13; h = Math.imul(h, 1103515245); h ^= h >>> 16;
  return (h >>> 0) / 4294967296;
}
function rausch(x, y, z) {
  const xi = Math.floor(x), yi = Math.floor(y), zi = Math.floor(z), f = v => v * v * (3 - 2 * v);
  const u = f(x - xi), v = f(y - yi), w = f(z - zi);
  const e = (a, b, c) => hash(xi + a, yi + b, zi + c);
  return lerp(lerp(lerp(e(0,0,0), e(1,0,0), u), lerp(e(0,1,0), e(1,1,0), u), v),
              lerp(lerp(e(0,0,1), e(1,0,1), u), lerp(e(0,1,1), e(1,1,1), u), v), w);
}
function mix(a, b, t) {
  t = clamp(t);
  const r = lerp(a >> 16 & 255, b >> 16 & 255, t), gg = lerp(a >> 8 & 255, b >> 8 & 255, t), bb = lerp(a & 255, b & 255, t);
  return Math.round(r) << 16 | Math.round(gg) << 8 | Math.round(bb);
}
const farbCache = new Map(), tmpC = new THREE.Color();
function lin(hex) {
  let c = farbCache.get(hex);
  if (!c) { tmpC.setHex(hex); c = [tmpC.r, tmpC.g, tmpC.b]; farbCache.set(hex, c); }
  return c;
}

/* ---------- Formen (Abstandsfunktionen) ---------- */
const E = (cx, cy, cz, rx, ry, rz, p = 2.4) => {
  const m = min(rx, ry, rz);
  return { b: [cx - rx, cy - ry, cz - rz, cx + rx, cy + ry, cz + rz],
    d: (x, y, z) => (Math.pow(Math.pow(abs(x - cx) / rx, p) + Math.pow(abs(y - cy) / ry, p) + Math.pow(abs(z - cz) / rz, p), 1 / p) - 1) * m };
};
const R = (cx, cy, cz, hx, hy, hz, r) => {
  r = min(r, hx, hy, hz);
  return { b: [cx - hx, cy - hy, cz - hz, cx + hx, cy + hy, cz + hz],
    d: (x, y, z) => {
      const a = abs(x - cx) - hx + r, b = abs(y - cy) - hy + r, c = abs(z - cz) - hz + r;
      return Math.hypot(max(a, 0), max(b, 0), max(c, 0)) + min(max(a, b, c), 0) - r;
    } };
};
const C = (ax, ay, az, bx, by, bz, ra, rb = ra) => {
  const dx = bx - ax, dy = by - ay, dz = bz - az, l = dx * dx + dy * dy + dz * dz || 1, m = max(ra, rb);
  return { b: [min(ax, bx) - m, min(ay, by) - m, min(az, bz) - m, max(ax, bx) + m, max(ay, by) + m, max(az, bz) + m],
    d: (x, y, z) => {
      const h = clamp(((x - ax) * dx + (y - ay) * dy + (z - az) * dz) / l);
      return Math.hypot(x - ax - dx * h, y - ay - dy * h, z - az - dz * h) - lerp(ra, rb, h);
    } };
};
function feld(prims, k) {
  return (x, y, z) => {
    let d = prims[0].d(x, y, z);
    for (let i = 1; i < prims.length; i++) {
      const e = prims[i].d(x, y, z);
      if (k > 0) { const h = clamp(.5 + .5 * (e - d) / k); d = lerp(e, d, h) - k * h * (1 - h); } else d = min(d, e);
    }
    return d;
  };
}

/* ---------- Voxel -> Netz mit eingebackener Umgebungsverdeckung ---------- */
const SEITEN = [
  [[1,0,0],[0,1,0],[0,0,1]], [[-1,0,0],[0,0,1],[0,1,0]],
  [[0,1,0],[0,0,1],[1,0,0]], [[0,-1,0],[1,0,0],[0,0,1]],
  [[0,0,1],[1,0,0],[0,1,0]], [[0,0,-1],[0,1,0],[1,0,0]]];
const AO = [.56, .74, .89, 1];

class Netz {
  constructor() { this.p = []; this.n = []; this.c = []; this.s = []; this.i = []; }
  gitter(voll, farbe, nx, ny, nz, xf, knochen, ao = true) {
    const V = (x, y, z) => x >= 0 && y >= 0 && z >= 0 && x < nx && y < ny && z < nz && voll[x + nx * (y + ny * z)] ? 1 : 0;
    const v = new THREE.Vector3();
    for (let z = 0; z < nz; z++) for (let y = 0; y < ny; y++) for (let x = 0; x < nx; x++) {
      if (!V(x, y, z)) continue;
      const col = lin(farbe[x + nx * (y + ny * z)]);
      for (const [N, U, W] of SEITEN) {
        const X = x + N[0], Y = y + N[1], Z = z + N[2];
        if (V(X, Y, Z)) continue;
        const base = this.p.length / 3, a = [];
        v.set(N[0], N[1], N[2]).transformDirection(xf);
        const nn = [v.x, v.y, v.z];
        for (const [u, w] of [[0,0],[1,0],[1,1],[0,1]]) {
          const su = u * 2 - 1, sw = w * 2 - 1;
          let o = 3;
          if (ao) {
            const s1 = V(X + U[0]*su, Y + U[1]*su, Z + U[2]*su), s2 = V(X + W[0]*sw, Y + W[1]*sw, Z + W[2]*sw);
            o = s1 && s2 ? 0 : 3 - s1 - s2 - V(X + U[0]*su + W[0]*sw, Y + U[1]*su + W[1]*sw, Z + U[2]*su + W[2]*sw);
          }
          a.push(o);
          v.set(x + max(N[0], 0) + U[0]*u + W[0]*w, y + max(N[1], 0) + U[1]*u + W[1]*w, z + max(N[2], 0) + U[2]*u + W[2]*w).applyMatrix4(xf);
          this.p.push(v.x, v.y, v.z); this.n.push(nn[0], nn[1], nn[2]);
          const q = AO[o]; this.c.push(col[0]*q, col[1]*q, col[2]*q); this.s.push(knochen);
        }
        if (a[0] + a[2] >= a[1] + a[3]) this.i.push(base, base+1, base+2, base, base+2, base+3);
        else this.i.push(base+1, base+2, base+3, base+1, base+3, base);
      }
    }
  }
  geometrie(skin) {
    const q = new THREE.BufferGeometry(), n = this.p.length / 3;
    q.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3));
    if (skin) { // Tiere sparen Speicher: kurze Zahlen statt Float
      const si = new Uint8Array(n * 4), sw = new Uint8Array(n * 4), no = new Int8Array(n * 4), co = new Uint16Array(n * 3);
      for (let i = 0; i < n; i++) { si[i*4] = this.s[i]; sw[i*4] = 255; for (let j = 0; j < 3; j++) { no[i*4+j] = Math.round(this.n[i*3+j]*127); co[i*3+j] = Math.round(clamp(this.c[i*3+j])*65535); } }
      q.setAttribute('normal', new THREE.BufferAttribute(no, 4, true)); q.setAttribute('color', new THREE.BufferAttribute(co, 3, true));
      q.setAttribute('skinIndex', new THREE.BufferAttribute(si, 4));
      q.setAttribute('skinWeight', new THREE.BufferAttribute(sw, 4, true));
    } else { q.setAttribute('normal', new THREE.Float32BufferAttribute(this.n, 3)); q.setAttribute('color', new THREE.Float32BufferAttribute(this.c, 3)); }
    q.setIndex(n > 65535 ? new THREE.Uint32BufferAttribute(this.i, 1) : new THREE.Uint16BufferAttribute(this.i, 1));
    q.computeBoundingBox(); q.computeBoundingSphere();
    return q;
  }
}
const mat4 = new THREE.Matrix4();
/* Formenliste -> Voxel. o: {k: Verschmelzung, flaum: Fell-Unruhe, schnitt: Zusatzbedingung, ton: Farbrauschen} */
function voxel(netz, prims, farbe, knochen, o = {}) {
  const b = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9], fl = o.flaum || 0, pad = 1 + Math.ceil(fl) + Math.ceil(o.dick || 0);
  for (const p of prims) for (let i = 0; i < 3; i++) { b[i] = min(b[i], p.b[i]); b[i+3] = max(b[i+3], p.b[i+3]); }
  const x0 = Math.floor(b[0]) - pad, y0 = Math.floor(b[1]) - pad, z0 = Math.floor(b[2]) - pad;
  const nx = Math.ceil(b[3]) + pad - x0, ny = Math.ceil(b[4]) + pad - y0, nz = Math.ceil(b[5]) + pad - z0;
  const voll = new Uint8Array(nx*ny*nz), fa = new Uint32Array(nx*ny*nz), f = feld(prims, o.k === undefined ? 2 : o.k);
  const ton = o.ton === undefined ? .055 : o.ton, dick = o.dick || 0;
  for (let z = 0; z < nz; z++) for (let y = 0; y < ny; y++) for (let x = 0; x < nx; x++) {
    const X = x + x0 + .5, Y = y + y0 + .5, Z = z + z0 + .5;
    let d = f(X, Y, Z) - dick;
    if (d > 2 + fl) continue;
    const h = hash(x + x0, y + y0, z + z0);
    if (fl) d -= (h - .45) * fl * 2;
    if (d >= 0 || (o.schnitt && !o.schnitt(X, Y, Z))) continue;
    if (d < -3.2 && !o.schnitt) { voll[x + nx*(y + ny*z)] = 1; fa[x + nx*(y + ny*z)] = 0xffffff; continue; }
    const c = farbe(X, Y, Z, h);
    if (c < 0) continue;
    voll[x + nx*(y + ny*z)] = 1;
    fa[x + nx*(y + ny*z)] = ton ? (h < .5 ? mix(c, 0x000000, (.5 - h) * 2 * ton) : mix(c, 0xffffff, (h - .5) * 2 * ton)) : c;
  }
  netz.gitter(voll, fa, nx, ny, nz, mat4.makeTranslation(x0, y0, z0).clone(), knochen);
}
/* Pixelbild -> flaches Voxelteil (Augen, Nase, Futter ...) */
function pixelbild(netz, zeilen, pal, knochen, pos, o = {}) {
  const ny = zeilen.length, nx = max(...zeilen.map(z => z.length)), t = o.tiefe || 1, ps = o.ps || 1;
  const voll = new Uint8Array(nx*ny*t), fa = new Uint32Array(nx*ny*t);
  zeilen.forEach((z, r) => { for (let i = 0; i < z.length; i++) if (pal[z[i]] !== undefined)
    for (let q = 0; q < t; q++) { const j = i + nx*((ny-1-r) + ny*q); voll[j] = 1; fa[j] = pal[z[i]]; } });
  const m = new THREE.Matrix4().makeRotationFromEuler(new THREE.Euler(o.rx || 0, o.ry || 0, o.rz || 0, 'YXZ'));
  m.setPosition(pos[0], pos[1], pos[2]);
  m.multiply(new THREE.Matrix4().makeScale(ps, ps, o.dz || ps)).multiply(new THREE.Matrix4().makeTranslation(-nx/2, -ny/2, o.vorn ? 0 : -t));
  netz.gitter(voll, fa, nx, ny, t, m, knochen, !!o.ao);
}

/* ---------- Gesicht ---------- */
const AUGE = ['.KKK.','KWWKK','KWWKK','KKKwK','KIIIK','.KKK.'],
      ZU = ['K...K','KK.KK','.KKK.'], FROH = ['.KKK.','KK.KK','K...K'],
      WIMPER = ['......K.K','.......K.','........K']; // Weibchen, außen oben am Auge

class Bau {
  constructor() { this.netz = new Netz(); this.knochen = []; this.idx = {}; this.R = { kontakt: [] }; this.w = false; this.offen = null; }
  /* Das Schnitzen der Voxel dauert. Mit offen = [] sammelt der Bau die Schritte nur, siehe baumeister(). */
  spaeter(f) { this.offen ? this.offen.push(f) : f(); return this; }
  bone(name, eltern, pos) { this.idx[name] = this.knochen.length; this.knochen.push({ name, eltern: eltern ? this.idx[eltern] : -1, pos }); return this; }
  teil(knochen, prims, farbe, o) { const i = this.idx[knochen]; return this.spaeter(() => voxel(this.netz, prims, typeof farbe === 'number' ? () => farbe : farbe, i, o)); }
  bild(knochen, z, pal, pos, o) { const i = this.idx[knochen]; return this.spaeter(() => pixelbild(this.netz, z, pal, i, pos, o)); }
  kontakt(knochen, x, y, z) { const p = this.knochen[this.idx[knochen]].pos; this.R.kontakt.push([this.idx[knochen], x - p[0], y - p[1], z - p[2]]); return this; }
  /* Punkt auf der Oberfläche suchen */
  flaeche(prims, k, x, y, zc, ry, tiefer = -.15) {
    const f = feld(prims, k), dx = sin(ry), dz = cos(ry);
    for (let t = 26; t > -2; t -= .25) if (f(x + dx*t, y, zc + dz*t) < 0) return [x + dx*(t - tiefer), y, zc + dz*(t - tiefer)];
    return [x, y, zc];
  }
  augen(prims, k, o) {
    for (const n of ['augeA', 'augeZ', 'augeF']) this.bone(n, 'kopf', [0, o.y, o.zc]);
    const w = o.breite / 5, f = feld(prims, k);
    /* jedes Augenpixel legt sich einzeln auf die Kopfoberfläche */
    const haut = (kn, zeilen, pal, s, hoch, ab, tief) => {
      const ry = (o.ry || 0) * s, dx = sin(ry), dz = cos(ry), ny = zeilen.length, nx = zeilen[0].length;
      const eins = new Uint8Array([1]), m = new THREE.Matrix4();
      zeilen.forEach((z, r) => { for (let i = 0; i < nx; i++) {
        const c = pal[z[i]]; if (c === undefined) continue;
        const u = (i - (nx - 1)/2)*w, X = o.x*s + u*dz, Z = o.zc - u*dx, Y = o.y + hoch*w + ((ny - 1)/2 - r)*w;
        let t = 24; while (t > 0 && f(X + dx*t, Y, Z + dz*t) > 0) t -= .2;
        t = Math.round((t + .62 + ab)*2)/2;
        m.makeRotationY(ry); m.setPosition(X + dx*t, Y, Z + dz*t); m.multiply(new THREE.Matrix4().makeScale(w, w, tief)).multiply(new THREE.Matrix4().makeTranslation(-.5, -.5, -1));
        this.netz.gitter(eins, [c], 1, 1, 1, m.clone(), this.idx[kn], false);
      } });
    };
    for (const s of [-1, 1]) this.spaeter(() => {
      const pal = { K: o.dunkel || 0x1b1720, W: 0xffffff, w: 0xe8e4ff, I: o.iris || 0x6b4a35 }, z = { K: o.lid || 0x1b1720 };
      if (o.ring) haut('augeA', ['.RRRRR.','RRRRRRR','RRRRRRR','RRRRRRR','RRRRRRR','RRRRRRR','RRRRRRR','.RRRRR.'], { R: o.ring }, s, 0, -.15, 1.6);
      haut('augeA', AUGE, pal, s, 0, .2, 2);
      haut('augeZ', ZU, z, s, -1, .2, 2); haut('augeF', FROH, z, s, 0, .2, 2);
      if (this.w) haut('kopf', s < 0 ? WIMPER.map(q => [...q].reverse().join('')) : WIMPER, z, s, 2, .2, 1.6);
    });
    return this;
  }
  mund(prims, k, o) {
    this.bone('mundZ', 'kopf', [0, o.y, 0]).bone('mundA', 'kopf', [0, o.y, 0]);
    const p = this.flaeche(prims, k, 0, o.y, o.zc, 0), ps = o.ps, t = { ps, tiefe: 2 };
    const nase = ['NNNNN','NNNNN','.NNN.'], pal = { N: o.nase, K: o.linie || 0x3a2420, R: 0x8c2f3c, T: 0xff8fa3, Z: 0xffffff };
    const np = this.flaeche(prims, k, 0, o.y + ps*2, o.zc, 0);
    this.bild('kopf', nase, pal, [0, o.y + ps*2.4, np[2] + .35], { ps, tiefe: 3 });
    this.bild('mundZ', ['..K..','K.K.K','.K.K.'], pal, [0, o.y - ps*.6, p[2] + .12], t);
    this.bild('mundA', o.zahn ? ['.ZKKKZ.','KZRRRZK','KRRRRRK','KRTTTRK','.KTTTK.','..KKK..'] : ['.KKKKK.','KRRRRRK','KRTTTRK','.KTTTK.','..KKK..'], pal, [0, o.y - ps*2, p[2] + .25], t);
    return this;
  }
}
const proStufe = (arr, s) => arr[clamp(Math.round(s), 1, 10) - 1];
/* Körperbau wächst schnell, dann gemächlich */
const REIFE = [0, .1, .2, .32, .45, .58, .72, .87, 1, 1];
const NAPF = (B, z, w, inhalt) => {
  B.bone('napf', null, [0, 0, z]).bone('futter', null, [0, 0, z]);
  B.teil('napf', [E(0, 0, z, w, w*.62, w, 3)], (x, y, zz) => y > 1.2 && Math.hypot(x, zz - z) < w - 1.1 ? 0x58c4f0 : y > w*.28 ? 0xe9f1f5 : 0xe2604f, { schnitt: (x, y) => y > 0 && y < w*.5, ton: .03 });
  if (inhalt) inhalt('futter', z, w);
};
const apfel = (B, kn, x, y, z, r) => { B.teil(kn, [E(x, y, z, r, r*.95, r, 2.3)], (X, Y, Z, h) => h > .8 ? 0xf2705f : 0xdc3b3b, { ton: .04 }); B.bild(kn, ['.GG','KG.','K..'], { G: 0x66b84a, K: 0x5b3a24 }, [x + .4, y + r + .6, z], { ps: max(.5, r*.32), tiefe: 2 }); };

/* =====================================================================
   TIGER
   ===================================================================== */
function bauTiger(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t);
  const bl = L(13, 29), bw = L(5, 7.4), bh = L(4.7, 6.7), leg = L(4.6, 12), lr = L(2.2, 3.1);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(7.6, 10.3), hh = L(6.4, 8.7), hd = L(5.6, 7.8), hy = by + bh*.62 + hh*.72, hz = bl/2 + hd*.28;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb])
   .bone('kopf', 'rumpf', [0, by + bh*.55, bl/2 - 1.5]);
  const flaum = s <= 2 ? .55 : s === 3 ? .3 : 0, kraft = glatt(0, .5, t);
  const streif = (u, y, z, yo) => { // u: Seitenabstand, yo: 0 unten .. 1 oben
    const w = sin(z*(1.22 - .22*t) + rausch(u*.35 + 7, y*.3, z*.12)*3.4);
    return w > lerp(1.12, lerp(.62, .3, kraft), glatt(.12, .95, yo));
  };
  B.teil('rumpf', [R(0, by - .2, -bl*.2, bw*.92, bh*.95, bl*.31, bh*.85), R(0, by + .4, bl*.2, bw, bh*1.02, bl*.31, bh*.85)], (x, y, z, h) => {
    const yo = (y - by + bh) / (2*bh), bauch = .3 + (rausch(x*.4, 3, z*.4) - .5)*.18;
    if (yo > bauch && streif(abs(x), y, z, yo)) return F.streif;
    return yo < bauch ? F.hell : mix(F.seite, F.fell, yo*1.3 - .2);
  }, { k: 4, flaum });
  if (s >= 8) { // Brustkrause
    const q = s - 7;
    B.teil('rumpf', [E(0, by + bh*.1, bl/2 - .5, bw*.82, bh*.95, 3 + q*.5)], F.hell, { flaum: .7 + q*.15 });
  }
  // Kopf
  const K = [E(0, hy, hz, hw, hh, hd, 2.7), E(-hw*.58, hy - hh*.36, hz + hd*.1, hw*.5, hh*.55, hd*.75), E(hw*.58, hy - hh*.36, hz + hd*.1, hw*.5, hh*.55, hd*.75)];
  const mz = E(0, hy - hh*.4, hz + hd*.82, hw*.45, hh*.34, hd*.48, 2.3), KM = [...K, mz];
  B.teil('kopf', KM, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh, vorn = z > hz + hd*.15;
    if (vorn) {
      if (u < .46 && v < -.12) return F.hell;                                   // Schnauze
      if (Math.hypot((u - .42)/.2, (v - .52)/.17) < 1) return F.hell;             // Brauen
      if (u > .6 && v < -.12) return s > 2 && abs((v + .42)*7 % 1) < .34 && u > .78 ? F.streif : F.hell; // Backen
      if (v > .6 && (u < .07 || (s > 2 && (v*hh*.5 | 0) % 2 && u < .34))) return F.streif;
      if (s > 3 && v > .3 && v < .58 && u < .1) return F.streif;
    } else if (v > -.5 && sin(z*1.15 + u*2) > lerp(.75, .45, kraft)) return F.streif;
    return v < -.6 ? F.hell : F.fell;
  }, { k: 2.4, flaum: flaum*.6 });
  if (s >= 7 && !B.w) for (const q of [-1, 1]) { // Backenbart, nur beim Kater
    const w = s >= 9 ? 1.25 : s === 8 ? 1.1 : .95;
    B.teil('kopf', [E(q*hw*.84, hy - hh*.42, hz - hd*.1, hw*.3*w, hh*.5*w, 2.2)], (x, y, z, h) => abs(x) > hw*(1.0) && (y | 0) % 4 === 0 ? F.streif : F.hell, { flaum: .15 });
  }
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.66, ey = hy + hh*.86, er = L(2.7, 3.1);
    B.bone(n, 'kopf', [ex, ey - 1, hz - hd*.2]);
    B.teil(n, [E(ex, ey + er*.35, hz - hd*.2, er, er, 1.5)], (x, y, z) => z > hz - hd*.2 && Math.hypot(x - ex, y - ey - er*.2) < er*.62 ? 0xf3b9a8 : z < hz - hd*.2 ? (Math.hypot(x - ex, y - ey - er*.4) < er*.4 ? 0xffffff : F.streif) : F.fell, { k: 0 });
  }
  B.augen(KM, 2.4, { x: hw*.4, y: hy + hh*.08, zc: hz, ry: .1, breite: L(4.3, 4.8), iris: F.iris });
  B.mund(KM, 2.4, { y: hy - hh*.42, zc: hz, ps: L(.72, .85), nase: 0xf08a8a, zahn: s >= 5 });
  // Beine
  const sy = leg + bh*.25, kn = leg*.48;
  for (const [n, x, z, e] of [['VL',-1,zf,'rumpf'],['VR',1,zf,'rumpf'],['HL',-1,zb,'huefte'],['HR',1,zb,'huefte']]) {
    const X = x*(bw - lr*.72), fb = (a, y, zz) => {
      if (y < leg*.24) return F.hell;
      if (a*x < X*x - lr*.35) return F.hell;
      return s > 2 && sin(y*1.45 + zz*.3) > lerp(.9, .5, kraft) ? F.streif : F.fell;
    };
    B.bone(n, e, [X, sy, z]).bone(n + '2', n, [X, kn, z]);
    B.teil(n, [C(X, sy, z, X, kn, z, lr*1.18, lr*.95)], fb, { flaum: flaum*.5 });
    B.teil(n + '2', [C(X, kn, z, X, lr*.9, z, lr*.95, lr*.92), R(X, 1.4, z + .9, lr*1.05, 1.4, lr*1.35, 1.3)], (a, y, zz) => zz > z + lr*1.35 && y < 1 && abs((a - X)) % 1.9 > 1.1 ? mix(F.hell, 0x000000, .25) : fb(a, y, zz), { k: 1 });
    B.kontakt(n + '2', X, 0, z - 1).kontakt(n + '2', X, 0, z + lr);
  }
  // Schwanz
  const tl = L(8, 24), seg = 4, tr = L(1.5, 1.75); let e = 'huefte';
  for (let i = 0; i < seg; i++) {
    const z0 = -bl/2 + 1.2 - tl*i/seg, z1 = z0 - tl/seg, n = 'sw' + i, ty = by + bh*.35;
    B.bone(n, e, [0, ty, z0]); e = n;
    B.teil(n, [C(0, ty, z0, 0, ty, z1, tr, i === 3 ? tr*1.12 : tr)], (x, y, z) => i === 3 && z < z0 - tl/seg*.35 ? F.streif : sin(-z*1.5) > .35 && s > 1 ? F.streif : y < ty - .6 ? F.hell : F.fell, { k: 0 });
  }
  if (s === 10) { // Goldkragen mit Stein
    B.teil('rumpf', [E(0, by + bh*.12, bl/2, bw*1.12, bh*1.16, 5.6)], (x, y, z) => (Math.floor(x) + 40) % 3 === 0 ? 0xd6951f : 0xffcc3d, { schnitt: (x, y, z) => abs(z - bl/2 - 1.2 + (y - by)*.42) < 1.5 });
    B.bild('rumpf', ['.GGG.','GBCBG','GBBBG','GBBBG','.GGG.'], { G: 0xffcc3d, B: 0x2fa8e0, C: 0xd5f4ff }, [0, by - bh*.5, bl/2 + 6.6], { ps: 1.1, tiefe: 3, rx: .2 });
  }
  NAPF(B, bl/2 + hd + L(2, 3), L(4, 6), (kn2, z) => B.bild(kn2, ['..RRRR...','.RPPPRR..','RPPWPPRKK','RPPPPRRKK','.RRRRR...'], { R: 0xb8323e, P: 0xe86a6a, W: 0xfff4e8, K: 0xfff4e8 }, [0, L(1.6, 2.6), z], { ps: L(.8, 1.1), tiefe: 4, rx: -.9 }));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.35).kontakt('huefte', 0, by - bh*.75, -bl/2 + 1).kontakt('kopf', 0, hy - hh*1.0, hz);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: seg });
}

/* =====================================================================
   ELEFANT
   ===================================================================== */
function bauElefant(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t);
  const bl = L(15.5, 30), bw = L(6.2, 10.6), bh = L(6, 10), leg = L(5.6, 12), lr = L(2.8, 4.3);
  const by = leg + bh*.74, zb = -bl/2 + lr + .4, zf = bl/2 - lr - .2;
  const hw = L(7.4, 9.8), hh = L(7.2, 9.8), hd = L(6.2, 8.4), hy = by + bh*.5 + hh*.55, hz = bl/2 + hd*.42;
  const haut = (y, o = 0) => mix(F.dunkel, F.fell, clamp((y - 1)/(by + bh)*1.25 + .1 + o));
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb])
   .bone('kopf', 'rumpf', [0, by + bh*.45, bl/2 - 1]);
  const RP = [R(0, by, -bl*.16, bw*.96, bh*.96, bl*.34, bh*.9), E(0, by + .8, bl*.14, bw, bh*1.02, bl*.38, 2.6)];
  B.teil('rumpf', RP, (x, y, z) => {
    const f = rausch(x*.35, y*.5, z*.22);
    return s > 6 && f > .74 && (y | 0) % 2 ? mix(haut(y), F.dunkel, .35) : haut(y, (f - .5)*.2);
  }, { k: 4, ton: .04 });
  const K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy + hh*.42, hz + hd*.12, hw*.72, hh*.68, hd*.8), E(0, hy - hh*.32, hz + hd*.5, hw*.62, hh*.6, hd*.72)];
  B.teil('kopf', K, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh;
    if (z > hz + hd*.2 && Math.hypot((u - .74)/.2, (v + .42)/.17) < 1) return F.rosa;
    if (t > .5 && z > hz && v < .1 && u < .4 && rausch(x*.9, y*.9, 4) > .66) return F.rosa;
    return haut(y, .1);
  }, { k: 3, ton: .04 });
  // Ohren
  const ew = L(5.6, 10.6), eh = L(6.4, 11.2), ox = hw*.8, oy = hy + hh*.3, oz = hz - hd*.28;
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR';
    B.bone(n, 'kopf', [q*ox, oy, oz]);
    B.teil(n, [E(q*(ox + ew*.72), oy - eh*.1, oz, ew, eh*.82, 1.35, 2.2), E(q*(ox + ew*.45), oy - eh*.55, oz, ew*.6, eh*.62, 1.3)], (x, y, z) => {
      const d = Math.hypot((abs(x) - ox - ew*.66)/ew, (y - oy + eh*.18)/eh);
      return z > oz && d < .6 ? mix(F.rosa, F.fell, d*.9) : haut(y, .06);
    }, { k: 2, ton: .04 });
  }
  B.augen(K, 3, { x: hw*.56, y: hy + hh*.04, zc: hz, ry: .22, breite: L(4, 4.1), iris: 0x7a5a3c });
  // Rüssel
  const tl = L(8.5, 21), n = 5, r0 = L(2.9, 3.9), r1 = L(1.7, 2.1), tz = hz + hd*1.02, ty = hy - hh*.2; let e = 'kopf';
  for (let i = 0; i < n; i++) {
    const y0 = ty - tl*i/n, y1 = ty - tl*(i+1)/n, ra = lerp(r0, r1, i/n), rb = lerp(r0, r1, (i+1)/n), nm = 'ru' + i;
    B.bone(nm, e, [0, y0, tz]); e = nm;
    B.teil(nm, [C(0, y0, tz, 0, y1 + .3, tz, ra, rb)], (x, y, z) => i === n-1 && y < y1 - rb*.2 ? F.rosa : (Math.floor(y) % 3 === 0 && z > tz ? mix(haut(hy), F.dunkel, .4) : haut(hy, .08)), { ton: .04 });
  }
  B.R.ruessel = n; B.R.spitze = [B.idx['ru' + (n-1)], 0, -tl/n, 0];
  // Maul
  B.bone('kiefer', 'kopf', [0, hy - hh*.55, hz + hd*.3]);
  B.teil('kiefer', [E(0, hy - hh*.8, hz + hd*.55, hw*.34, hh*.22, hd*.5)], (x, y) => y > hy - hh*.74 ? 0xd9707c : haut(hy, .05), { ton: .03 });
  // Stoßzähne
  const zl = proStufe([0,0,0,1.6,3,4.6,6.4,8.6,11,12.5], s)*(B.w ? .42 : 1);
  if (zl) for (const q of [-1, 1]) {
    const x = q*hw*.46, y = hy - hh*.52, z = hz + hd*.95, r = L(.7, 1.45);
    B.teil('kopf', [C(x, y, z - 1, x + q*zl*.12, y - zl*.36, z + zl*.4, r*1.15, r), C(x + q*zl*.12, y - zl*.36, z + zl*.4, x + q*zl*.05, y - zl*.22, z + zl*.9, r, r*.6)], (a, b, c) => s === 10 && c > z + zl*.62 ? 0xffcc3d : 0xfdf3dc, { k: 1, ton: .02 });
  }
  if (s <= 6) // Babyschopf
    B.teil('kopf', [E(0, hy + hh*1.06, hz + hd*.1, hw*.34, lerp(2.6, 1, (s-1)/5), hd*.4)], (x, y, z, h) => h > .5 ? F.schopf : mix(F.schopf, 0, .18), { flaum: 1.1 });
  const sy = leg + bh*.2, kn = leg*.5;
  for (const [nm, x, z, el] of [['VL',-1,zf,'rumpf'],['VR',1,zf,'rumpf'],['HL',-1,zb,'huefte'],['HR',1,zb,'huefte']]) {
    const X = x*(bw - lr*.85);
    B.bone(nm, el, [X, sy, z]).bone(nm + '2', nm, [X, kn, z]);
    B.teil(nm, [C(X, sy, z, X, kn, z, lr*1.12, lr)], (a, y) => haut(y, -.02), { ton: .04 });
    B.teil(nm + '2', [R(X, kn*.5 + .2, z, lr*1.02, kn*.5 + 1.2, lr*1.02, lr*.8), R(X, 1, z + .2, lr*1.14, 1, lr*1.14, 1)], (a, y, zz) => y < 1.7 && zz > z + lr*.7 && ((a - X) + 30.2) % (lr*.72) > lr*.2 ? F.nagel : haut(y, -.02), { k: 1, ton: .04, schnitt: (a, y) => y > 0 });
    B.kontakt(nm + '2', X, 0, z - lr*.8).kontakt(nm + '2', X, 0, z + lr);
  }
  const sl = L(5, 12); e = 'huefte';
  for (let i = 0; i < 3; i++) {
    const y0 = by + bh*.4 - sl*i/3, nm = 'sw' + i; B.bone(nm, e, [0, y0, -bl/2 - .4]); e = nm;
    B.teil(nm, [C(0, y0, -bl/2 - .4, 0, y0 - sl/3, -bl/2 - .4, .95, i === 2 ? 1.5 : .85)], (x, y) => i === 2 && y < y0 - sl/3 + .8 ? 0x4a4150 : haut(hy), { k: 0, flaum: i === 2 ? .4 : 0 });
  }
  if (s === 10) { // Festdecke
    const h2 = bl*.27;
    B.teil('rumpf', RP, (x, y, z) => {
      const rand = h2 - abs(z + 1), u = y - (by - bh*.12);
      if (rand < 1.3 || u < 1.4) return 0xffcc3d;
      if (rand < 2.4 || u < 2.5) return 0x8d1f4b;
      return (Math.floor(z + 60) + Math.floor(abs(x) + y)) % 5 === 0 ? 0xffcc3d : 0xd6336c;
    }, { k: 4, dick: 1.1, schnitt: (x, y, z) => abs(z + 1) < h2 && y > by - bh*.12 && (y > by + bh*.04 || Math.floor(z + 60) % 3 !== 0), ton: .03 });
    B.bild('kopf', ['..GGG..','.GGGGG.','GGBCBGG','GGBBBGG','.GGBGG.','..GGG..','...G...'], { G: 0xffcc3d, B: 0xd6336c, C: 0xffd5e5 }, [0, hy + hh*.72, hz + hd*.98], { ps: 1, tiefe: 3, rx: -.55 });
  }
  NAPF(B, tz + L(3, 4), L(4.5, 7), (k2, z) => { apfel(B, k2, 0, L(1.8, 2.4), z, L(1.7, 2.3)); });
  B.bone('hand', 'ru' + (n-1), [0, ty - tl, tz]); apfel(B, 'hand', 0, ty - tl - L(1.4, 2), tz, L(1.5, 2.1));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('huefte', 0, by - bh*.8, -bl/2 + 1).kontakt('kopf', 0, hy - hh*1.02, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, tl, kopfH: hy + hh, schwanz: 3 });
}

/* =====================================================================
   ROTER PANDA
   ===================================================================== */
function bauRotpanda(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), grau = proStufe([.8,.6,.35,.12,0,0,0,0,0,0], s);
  const rot = mix(F.fell, F.baby, grau), tief = mix(F.dunkel, mix(F.baby, 0x4a3a38, .5), grau*.9), bein = mix(F.bein, F.baby, grau*.7);
  const bl = L(11.5, 21), bw = L(5, 7), bh = L(4.6, 6.3), leg = L(3.8, 6.8), lr = L(2, 2.7);
  const by = leg + bh*.74, zb = -bl/2 + lr + .5, zf = bl/2 - lr - .3;
  const hw = L(7.8, 10), hh = L(6.2, 7.7), hd = L(5.4, 6.8), hy = by + bh*.55 + hh*.66, hz = bl/2 + hd*.3;
  const flaum = s <= 3 ? .7 : .35;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb])
   .bone('kopf', 'rumpf', [0, by + bh*.5, bl/2 - 1.4]);
  B.teil('rumpf', [R(0, by, -bl*.18, bw, bh, bl*.32, bh*.9), R(0, by + .2, bl*.18, bw*.95, bh*.96, bl*.32, bh*.9)], (x, y, z) => {
    const v = (y - by)/bh + (rausch(x*.5, 2, z*.5) - .5)*.35;
    return v < -.34 ? bein : v < -.1 ? tief : rot;
  }, { k: 4, flaum });
  const K = [E(0, hy, hz, hw, hh, hd, 2.6), E(-hw*.62, hy - hh*.3, hz, hw*.48, hh*.6, hd*.8), E(hw*.62, hy - hh*.3, hz, hw*.48, hh*.6, hd*.8)];
  const KM = [...K, E(0, hy - hh*.4, hz + hd*.85, hw*.34, hh*.34, hd*.42, 2.3)], masken = 1 - grau*.55;
  B.teil('kopf', KM, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh, W = mix(rot, F.weiss, masken);
    if (z > hz + hd*.1) {
      if (u < .36 && v < -.12 && v > -.85) return W;
      if (Math.hypot((u - .47)/.21, (v - .5)/.19) < 1) return W;
      if (Math.hypot((u - .86)/.27, (v + .2)/.34) < 1) return W;
      if (u > .36 && u < .64 && v < -.05) return mix(rot, F.traene, masken);
      if (v < -.7) return tief;
    }
    return v < -.72 ? tief : rot;
  }, { k: 2.4, flaum: flaum*.35 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.72, ey = hy + hh*.78, er = L(2.7, 3.7), ez = hz - hd*.1;
    B.bone(n, 'kopf', [ex, ey - 1, ez]);
    B.teil(n, [E(ex + q*er*.15, ey + er*.4, ez, er, er*1.15, 1.6, 1.9)], (x, y, z) => {
      const d = Math.hypot(x - ex - q*er*.15, (y - ey - er*.25)/1.1)/er;
      return z > ez ? (d < .5 ? mix(tief, 0x2a1512, .5) : F.weiss) : rot;
    }, { k: 0, flaum: .25 });
  }
  B.augen(KM, 2.4, { x: hw*.4, y: hy + hh*.02, zc: hz, ry: .08, breite: L(4.2, 4.7), iris: 0x7a4a2c });
  B.mund(KM, 2.4, { y: hy - hh*.46, zc: hz, ps: L(.66, .78), nase: 0x2a1a1c });
  const sy = leg + bh*.3, kn = leg*.5;
  for (const [n, x, z, e] of [['VL',-1,zf,'rumpf'],['VR',1,zf,'rumpf'],['HL',-1,zb,'huefte'],['HR',1,zb,'huefte']]) {
    const X = x*(bw - lr*.8);
    B.bone(n, e, [X, sy, z]).bone(n + '2', n, [X, kn, z]);
    B.teil(n, [C(X, sy, z, X, kn, z, lr*1.2, lr)], bein, { flaum: .2 });
    B.teil(n + '2', [C(X, kn, z, X, lr*.9, z, lr, lr), R(X, 1.3, z + .8, lr*1.1, 1.3, lr*1.35, 1.2)], (a, y, zz) => zz > z + lr*1.3 && y < 1 && abs(a - X) % 1.8 > .9 ? 0xe9d8c8 : bein, { k: 1 });
    B.kontakt(n + '2', X, 0, z - 1).kontakt(n + '2', X, 0, z + lr);
  }
  const tl = L(8, 25), seg = 5, tr = L(1.9, 4.1); let e = 'huefte';
  const ringe = proStufe([0,0,.3,.55,.8,1,1,1,1,1], s), dick = s >= 9 ? 1.12 : 1;
  for (let i = 0; i < seg; i++) {
    const z0 = -bl/2 + 2 - tl*i/seg, z1 = z0 - tl/seg, n = 'sw' + i, ty = by + bh*.2, p = [.75,.95,1.08,1.08,.95,.6];
    B.bone(n, e, [0, ty, z0]); e = n;
    B.teil(n, [C(0, ty, z0, 0, ty, z1, tr*p[i]*dick, tr*p[i+1]*dick)], (x, y, z) => {
      const w = (-z + 40)/(tl/seg*.95);
      return i === seg-1 && z < z0 - tl/seg*.5 ? mix(rot, tief, .8) : (Math.floor(w*2) % 2 ? mix(rot, F.ring, ringe) : rot);
    }, { k: 0, flaum: .45 });
  }
  if (s === 10) { // Blütenkranz
    const n = 12;
    for (let i = 0; i < n; i++) {
      const a = i/n*TAU, r = hw*.74, x = cos(a)*r, z = hz + sin(a)*hd*.82, y = hy + hh*.86 + abs(sin(a))*.5, c = [0xff8fb4, 0xffffff, 0xffd25e][i % 3];
      B.teil('kopf', [E(x, y, z, 1.8, 1.5, 1.8, 2)], (X, Y, Z) => Math.hypot(X - x, Z - z) < .9 && Y > y + .4 ? (c === 0xffd25e ? 0xe88a2c : 0xffd25e) : c, { ton: .02 });
      const b = a + PI/n; B.teil('kopf', [E(cos(b)*r, y - .5, hz + sin(b)*hd*.82, 1.5, 1, 1.5, 2)], 0x5fae4c, { ton: .08 });
    }
  }
  NAPF(B, bl/2 + hd + 2.5, L(3.6, 5), (k2, z) => B.teil(k2, [C(-3, .9, z, 3, .9, z, .9)], 0x7fc252));
  // Bambus zwischen den Pfoten
  const bx = L(6.5, 9), hby = hy - hh*.86, hbz = hz + hd*1.25;
  B.bone('hand', 'kopf', [0, hby, hbz]);
  B.teil('hand', [C(-bx, hby - 1, hbz, bx, hby + 1, hbz, 1)], (x) => Math.floor(x + 40) % 4 === 0 ? 0x4e8f36 : 0x86cc58, { ton: .03 });
  B.bild('hand', ['GG..GG','.GGGG.','GGDGG.','.G..GG'], { G: 0x6cbb48, D: 0x4e8f36 }, [bx + 1.5, hby + 2.4, hbz + .6], { ps: 1.1, tiefe: 1 });
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('huefte', 0, by - bh*.8, -bl/2 + 1).kontakt('kopf', 0, hy - hh*.95, hz);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: seg, buschig: 1 });
}

/* =====================================================================
   ERDMÄNNCHEN
   ===================================================================== */
function bauErdmaennchen(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), leg = L(2.8, 5), H = L(9.5, 21), r = L(4.3, 4.8);
  const y0 = leg*.8, by = y0 + H/2, hw = L(6.7, 7.7), hh = L(5.9, 6.7), hd = L(5.4, 6.1), hy = y0 + H + hh*.55, hz = 1.2;
  const blass = proStufe([.45,.35,.22,.1,0,0,0,0,0,0], s), fell = mix(F.fell, F.bauch, blass), flaum = s <= 3 ? .45 : 0;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + .6, 0]).bone('rumpf', 'huefte', [0, leg + 1, 0]).bone('kopf', 'rumpf', [0, y0 + H - .6, .4]);
  const baender = proStufe([0,0,.25,.45,.6,.75,.9,1,1,1], s);
  B.teil('rumpf', [E(0, y0 + H*.3, 0, r*1.1, H*.36, r*1.02, 2.5), C(0, y0 + H*.35, 0, 0, y0 + H - 1, .2, r*.92, r*.72), E(0, y0 + H*.78, .2, r*.98, H*.16, r*.8)], (x, y, z) => {
    if (z > 1.4 && abs(x) < r*.72) return F.bauch;
    if (z < .6 && y < y0 + H*.8 && Math.floor(y + x*.0) % 4 === 0 && rausch(x*.7, y, z) > .25) return mix(fell, F.band, baender);
    return z > .2 ? mix(fell, F.bauch, .35) : fell;
  }, { k: 3, flaum });
  const K = [E(0, hy, hz, hw, hh, hd, 2.5), E(-hw*.5, hy - hh*.3, hz + .6, hw*.5, hh*.52, hd*.8), E(hw*.5, hy - hh*.3, hz + .6, hw*.5, hh*.52, hd*.8)];
  const sl = L(1, 2.6), KM = [...K, C(0, hy - hh*.3, hz + hd*.55, 0, hy - hh*.36, hz + hd + sl, hw*.46, hw*.25)];
  B.teil('kopf', KM, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh;
    if (z > hz && Math.hypot((u - .48)/.33, (v - .06)/.42) < 1) return F.maske;
    if (z > hz + hd + sl*.35) return mix(fell, F.maske, .35);
    if (v < -.15 && z > hz - 1) return F.bauch;
    return mix(fell, F.bauch, v > .2 ? 0 : .25);
  }, { k: 2, flaum: flaum*.5 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.95, ey = hy + hh*.12, ez = hz - hd*.25;
    B.bone(n, 'kopf', [ex, ey, ez]);
    B.teil(n, [E(ex, ey, ez, 1.3, L(1.8, 2.1), L(1.6, 1.9))], F.ohr, { k: 0 });
  }
  B.augen(KM, 2, { x: hw*.48, y: hy + hh*.08, zc: hz, ry: .15, breite: L(3.7, 4.2), iris: 0xa0703a, dunkel: 0x120d10, lid: 0x2a1a16 });
  // Nase + Mund an der Schnauzenspitze
  B.bone('mundZ', 'kopf', [0, hy, 0]).bone('mundA', 'kopf', [0, hy, 0]);
  const nz = hz + hd + sl + hw*.2;
  B.teil('kopf', [E(0, hy - hh*.27, nz, 1.5, 1.15, 1.2)], 0x2d1f1d, { ton: 0 });
  B.bild('mundA', ['KKKKK','KRTRK','.KTK.'], { K: 0x3a2420, R: 0x8c2f3c, T: 0xff8fa3 }, [0, hy - hh*.36 - hw*.2, hz + hd + sl*.6], { ps: .8, tiefe: 2, rx: .6 });
  // Arme
  const al = L(5, 9.5), ar = L(1.35, 1.55), ay = y0 + H*.82;
  for (const x of [-1, 1]) {
    const n = x < 0 ? 'VL' : 'VR', X = x*(r*.86), Z = 1.4;
    B.bone(n, 'rumpf', [X, ay, Z]).bone(n + '2', n, [X, ay - al*.5, Z]);
    B.teil(n, [C(X, ay, Z, X, ay - al*.5, Z, ar*1.15, ar)], mix(fell, F.bauch, .15));
    B.teil(n + '2', [C(X, ay - al*.5, Z, X, ay - al + ar, Z, ar, ar)], (a, y) => y < ay - al + 1.3 ? F.maske : mix(fell, F.bauch, .25));
    B.kontakt(n + '2', X, ay - al, Z);
    const N = x < 0 ? 'HL' : 'HR', lx = x*(r*.62), lr = L(1.7, 1.9);
    B.bone(N, 'huefte', [lx, leg + .4, 0]).bone(N + '2', N, [lx, leg*.5, 0]);
    B.teil(N, [C(lx, leg + .6, 0, lx, leg*.5, 0, lr*1.15, lr)], mix(fell, F.bauch, .1));
    B.teil(N + '2', [C(lx, leg*.5, 0, lx, lr*.8, 0, lr, lr*.85), R(lx, .95, 1.5, lr*.95, .95, 2.7, .9)], (a, y, z) => z > 3.2 ? F.maske : mix(fell, F.bauch, .25), { k: 1 });
    B.kontakt(N + '2', lx, 0, -1).kontakt(N + '2', lx, 0, 3.6);
  }
  const tl = L(8, 19), seg = 4; let e = 'huefte';
  for (let i = 0; i < seg; i++) {
    const z0 = -r*.7 - tl*i/seg, z1 = z0 - tl/seg, n = 'sw' + i, ty = y0 + 1.8;
    B.bone(n, e, [0, ty, z0]); e = n;
    B.teil(n, [C(0, ty, z0, 0, ty, z1, lerp(1.5, .95, i/seg), lerp(1.5, .95, (i+1)/seg))], i === 3 ? F.maske : fell, { k: 0 });
  }
  if (s === 10) { // Späher: Halstuch + Fernglas
    B.teil('rumpf', [E(0, y0 + H*.9, .3, r*1.16, 1.9, r*1.1, 2.6)], (x, y, z, h) => (Math.floor(x + 30) % 3 === 0 && Math.floor(y) % 3 === 0) ? 0xfff2d8 : 0xe23f4e, { ton: .03 });
    B.teil('rumpf', [E(r*.55, y0 + H*.8, r*1.05, 1.5, 2.6, .9)], 0xe23f4e, { ton: .03 });
    const fy = y0 + H*.6, fz = r*1.35;
    B.teil('rumpf', [C(-1.7, fy, fz - .5, -1.7, fy, fz + 2, 1.45, 1.6), C(1.7, fy, fz - .5, 1.7, fy, fz + 2, 1.45, 1.6), R(0, fy, fz + .4, 1.2, .8, 1, .4)], (x, y, z) => z > fz + 2.4 ? 0x8fe0ff : z > fz + 1.4 ? 0xffcc3d : 0x3b4252, { k: 0, ton: .02 });
  }
  NAPF(B, hd + sl + L(8, 12), L(3.4, 4));
  B.bone('hand', 'rumpf', [0, ay, r + 2]);
  B.bild('hand', ['K.K.K.','BBBBBK','BWBBBB','K.K.K.'], { K: 0x5b3a1c, B: 0xd98a2b, W: 0xffe0a0 }, [0, ay - al*.12, r + al*.72], { ps: L(.8, 1), tiefe: 3 });
  B.kontakt('rumpf', 0, y0 + H*.3, r).kontakt('rumpf', 0, y0 + H*.75, r*.9).kontakt('rumpf', 0, y0 - .5, -r*.6).kontakt('huefte', 0, y0 - .2, -r*.4).kontakt('kopf', 0, hy - hh, hz).kontakt('rumpf', 0, y0 + H*.3, -r);
  Object.assign(B.R, { art: 'steh', H, r, leg, al, hh, hy, hz, hd, hw, y0, schwanz: seg, kopfH: hy + hh });
}

/* =====================================================================
   PINGUIN (Kaiserpinguin)
   ===================================================================== */
function bauPinguin(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), leg = L(2, 3.2), H = L(13, 25), r = L(6.2, 7.6);
  const y0 = leg*.6, kr = L(5.7, 6), hy = y0 + H + kr*.35, hz = .7, rest = proStufe([1,1,1,1,.66,.4,.14,0,0,0], s);
  const gold = proStufe([0,0,0,0,0,0,.25,.65,1,1], s), flaum = s <= 4 ? .5 : 0;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg, 0]).bone('rumpf', 'huefte', [0, leg + .5, 0]).bone('kopf', 'rumpf', [0, y0 + H - kr*.3, .2]);
  const daune = (x, y, z) => rest >= 1 || (rest > 0 && rausch(x*.28 + 3, y*.22, z*.28 + 9) < rest);
  const BP = [E(0, y0 + H*.36, 0, r*1.08, H*.42, r*1.04, 2.2), E(0, y0 + H*.66, .1, r*.92, H*.42, r*.9, 2.2)];
  B.teil('rumpf', BP, (x, y, z, h) => {
    const v = (y - y0)/H, bauch = z > r*.12 && abs(x) < r*(.86 - abs(v - .4)*.35);
    if (daune(x, y, z)) return bauch && z > r*.4 ? mix(F.daune, 0xffffff, .42) : F.daune;
    if (bauch) return v > .74 ? mix(F.bauch, F.gold, gold*glatt(.74, .98, v)) : F.bauch;
    if (z > -r*.1 && z <= r*.2 && v > .68) return mix(F.rueck, F.gold, gold*.0);
    return mix(F.rueck, F.glanz, h > .72 ? .6 : .1);
  }, { k: 3, flaum });
  if (rest > 0 && rest < 1) // abstehende Flaumreste
    B.teil('rumpf', BP, (x, y, z) => daune(x, y, z) ? F.daune : -1, { k: 3, dick: .8, flaum: .5 });
  B.teil('huefte', [E(0, y0 + 2, -r*.95, 2.2, 1.6, 2.4)], rest > .5 ? F.daune : F.rueck);
  const K = [E(0, hy, hz, kr*1.06, kr, kr*1.0, 2.4)];
  B.teil('kopf', K, (x, y, z, h) => {
    const u = abs(x)/kr, v = (y - hy)/kr;
    if (rest > .3) { // Kükengesicht
      const m = Math.hypot((u - .42)/.56, (v + .04)/.6) < 1 && z > hz - kr*.3;
      return m ? 0xffffff : v < -.62 ? mix(F.daune, 0xffffff, .2) : F.kappe;
    }
    if (u > .56 && v < .3 && v > -.75 && z < hz + kr*.5 && z > hz - kr*.55) return mix(0xf3f0e6, F.gold, gold);
    if (v < -.72 && z > hz) return mix(F.kappe, F.gold, gold*.8);
    return mix(F.kappe, F.glanz, h > .8 ? .35 : 0);
  }, { k: 0, flaum: flaum*.35 });
  B.augen(K, 0, { x: kr*.52, y: hy + kr*.06, zc: hz, ry: .2, breite: L(3.6, 3.5), iris: 0x5a6a8a, ring: rest > .3 ? 0 : 0xf4f1ff, lid: rest > .3 ? 0x1b1720 : 0xf4f1ff });
  // Schnabel
  const bl = L(1.8, 5), bz = hz + kr*.86, sy = hy - kr*.2;
  B.teil('kopf', [C(0, sy, bz, 0, sy - bl*.12, bz + bl, L(1.5, 1.35), .75)], 0x2b2833, { ton: .03 });
  B.bone('kiefer', 'kopf', [0, sy - .8, bz - .5]);
  B.teil('kiefer', [C(0, sy - 1.2, bz, 0, sy - 1.2 - bl*.1, bz + bl*.8, 1.05, .65)], (x, y, z) => z > bz && abs(x) < 3 ? mix(0x3a3540, F.schnabel, s >= 7 ? 1 : .15) : 0x2b2833, { ton: .03 });
  if (s <= 4) for (const q of [-1, 1]) B.bild('kopf', ['PP','PP'], { P: 0xffb3b8 }, B.flaeche(K, 0, q*kr*.62, hy - kr*.34, hz, q*.6), { ry: q*.6, ps: .9, tiefe: 2 });
  // Flossen
  const wl = L(6, 14.5), wy = y0 + H*.78;
  for (const x of [-1, 1]) {
    const n = x < 0 ? 'VL' : 'VR', X = x*(r*.9);
    B.bone(n, 'rumpf', [X, wy, 0]);
    B.teil(n, [C(X, wy - .6, 0, X + x*.8, wy - wl, -.3, 1.2, .9), E(X + x*.4, wy - wl*.5, -.1, 1.15, wl*.54, L(2.4, 3.1), 2.4)], (a, y, z) => daune(a, y, z) ? F.daune : (a*x < X*x + .2 ? F.bauch : F.rueck), { k: 1.5 });
    B.kontakt(n, X, wy - wl, 0);
    const N = x < 0 ? 'HL' : 'HR', lx = x*r*.46;
    B.bone(N, 'huefte', [lx, leg, .4]);
    B.teil(N, [C(lx, leg + .4, .2, lx, 1, .2, 1.5), R(lx, .85, 2, L(2, 2.5), .85, L(3, 3.8), .8)], (a, y, z) => z > L(4, 4.8) && Math.floor((a - lx + 20)*1) % 2 ? mix(F.fuss, 0, .45) : F.fuss, { k: 1 });
    B.kontakt(N, lx, 0, -1.2).kontakt(N, lx, 0, L(4.6, 5.6));
  }
  if (s === 1) { // frisch geschlüpft
    const sch = (x, y, z, h) => h > .9 ? 0xcfdcd8 : 0xf6f7ee;
    B.bone('schale', 'kopf', [0, hy, hz]);
    B.teil('schale', [E(0, hy + kr*.1, hz, kr*1.16, kr*1.14, kr*1.1, 2.3)], sch, { dick: .8, ton: .02, schnitt: (x, y, z) => y > hy + kr*.62 + (Math.floor(Math.atan2(x, z - hz)*3.2 + 20) % 2 ? 1.5 : 0) });
    B.teil('rumpf', [E(0, y0 + H*.36, 0, r*1.18, H*.45, r*1.12, 2.4)], (x, y, z, h) => Math.hypot(x/(r*1.04), z/(r*.98)) < .86 ? -1 : sch(x, y, z, h), { ton: .02, schnitt: (x, y, z) => y > leg*.8 && y < y0 + H*.33 + (Math.floor(Math.atan2(x, z)*3.2 + 20) % 2 ? 1.8 : 0) });
  }
  if (s === 10) { // Kaiserkrone
    const cy = hy + kr*.92, cr = kr*.62;
    B.teil('kopf', [E(0, cy, hz, cr + .9, 5, cr + .9, 2)], (x, y, z) => {
      const d = Math.hypot(x, z - hz), a = Math.atan2(x, z - hz), zack = abs(((a/TAU*6 + 6.5) % 1) - .5);
      if (d > cr + .3 || d < cr - 1.1 || y < cy - 1.2 || y > cy + 1.2 + (zack < .28 ? 2.6 : 0)) return -1;
      return zack < .14 && y > cy - .5 && y < cy + .9 ? 0xe2405a : y < cy - .3 ? 0xe0a11f : 0xffcc3d;
    }, { ton: .02, schnitt: () => true });
  }
  NAPF(B, r + L(7, 11), L(3.6, 4.6));
  B.bone('hand', 'wurzel', [0, hy + 8, bz + bl]);
  B.bild('hand', ['S..SSS..','SSSSSSKS','SSWWWWSS','S..WWW..'], { S: 0x5fa8d8, W: 0xdff2ff, K: 0x1b1720 }, [0, hy + 8, bz + bl*.8], { ps: L(.75, 1), tiefe: 3, ry: PI/2 });
  B.kontakt('rumpf', 0, y0 + H*.34, r).kontakt('rumpf', 0, y0 + H*.7, r*.86).kontakt('rumpf', 0, y0 - .3, 0).kontakt('kopf', 0, hy - kr, hz + 1).kontakt('kopf', 0, hy, hz + kr);
  Object.assign(B.R, { art: 'vogel', H, r, leg, wl, hh: kr, hy, hz, hd: kr, hw: kr, y0, bz, bl, schwanz: 0, kopfH: hy + kr });
}

/* =====================================================================
   DATEN: Arten, Felle, Stufen, Spielwerte
   ===================================================================== */
const STUFEN = ['Neugeboren','Winzling','Tapser','Entdecker','Wildfang','Halbstark','Jungtier','Ausgewachsen','Prachttier','Legende'];
const GROESSE = [.34, .42, .5, .58, .67, .76, .85, .93, 1, 1.08];
/* Minuten bis zur nächsten Stufe – Vorschlag für ein Langzeitspiel (zusammen rund 8 Tage) */
const WACHSZEIT = [3, 15, 60, 240, 480, 960, 1440, 2880, 5760, 0];
const ANIM = {
  stehen: 'Stehen', laufen: 'Laufen', rennen: 'Rennen', springen: 'Springen', fressen: 'Fressen',
  trinken: 'Trinken', sitzen: 'Sitzen', schlafen: 'Schlafen', freuen: 'Freuen', spezial: 'Spezial' };
const ARTEN = {
  rotpanda: { name: 'Roter Panda', bau: bauRotpanda, hoehe: 1.5, biom: 'bambus', futter: 'Bambus', spezial: 'Männchen', besucher: 12, kosten: 900, frisst: 6, farbe: 0xc9542a,
    felle: [
      { name: 'Feuerrot', selten: 'Normal', fell: 0xc9542a, dunkel: 0x7e2c18, bein: 0x38201f, weiss: 0xfff6ea, traene: 0x9a3b1c, ring: 0xf0b878, baby: 0xb9a08c },
      { name: 'Honig', selten: 'Selten', fell: 0xe39a3c, dunkel: 0xa65f1f, bein: 0x5c3820, weiss: 0xfffaf0, traene: 0xbb6c22, ring: 0xffe2a6, baby: 0xd0b996 },
      { name: 'Mitternacht', selten: 'Episch', fell: 0x5a4a86, dunkel: 0x382c5c, bein: 0x221a38, weiss: 0xf1ecff, traene: 0x3f3268, ring: 0xb7a6ea, baby: 0x9b93b4 }],
    stufen: ['Grauer Flauschball mit stummeligem Schwanz','Fell bekommt einen Rotstich','Gesichtsmaske und erste Schwanzringe','Fast ganz rot, deutlich längere Beine','Kräftige Ringe am Schwanz','Schwanz wird richtig lang','Schlanker Kletterkörper','Volle Größe, dunkle Beine','Extra buschiger Schwanz','Blütenkranz auf dem Kopf'] },
  tiger: { name: 'Tiger', bau: bauTiger, hoehe: 2.2, biom: 'dschungel', futter: 'Fleisch', spezial: 'Anschleichen', besucher: 20, kosten: 2500, frisst: 18, farbe: 0xf0872a,
    felle: [
      { name: 'Orange', selten: 'Normal', fell: 0xf08a2c, seite: 0xf6a44e, hell: 0xfff3e0, streif: 0x2a1d22, iris: 0xe0a52e },
      { name: 'Schneetiger', selten: 'Selten', fell: 0xf3f1ee, seite: 0xffffff, hell: 0xffffff, streif: 0x4a4650, iris: 0x58b6e8 },
      { name: 'Goldtiger', selten: 'Episch', fell: 0xf2b84b, seite: 0xf8d488, hell: 0xfffaee, streif: 0xb5642a, iris: 0x6fc07a }],
    stufen: ['Plüschig, blasse Streifen, riesiger Kopf','Streifen werden dunkler','Stirnzeichnung erscheint','Beine strecken sich','Erste Eckzähne','Lange Pfoten, schlaksig','Backenbart wächst','Brustfell und volle Muskeln','Dichte Krause, breiter Kopf','Goldkragen mit blauem Stein'] },
  erdmaennchen: { name: 'Erdmännchen', bau: bauErdmaennchen, hoehe: 1.45, biom: 'wueste', futter: 'Käfer', spezial: 'Wache halten', besucher: 9, kosten: 400, frisst: 3, farbe: 0xdcae70,
    felle: [
      { name: 'Sand', selten: 'Normal', fell: 0xdcae70, bauch: 0xf7e3bd, band: 0x9a6a3c, maske: 0x8a5c3c, ohr: 0x3a2824 },
      { name: 'Rostrot', selten: 'Selten', fell: 0xd07a48, bauch: 0xf9dcc0, band: 0x8c3f24, maske: 0x8a4630, ohr: 0x351c1a },
      { name: 'Silber', selten: 'Episch', fell: 0xb4bcc9, bauch: 0xf2f5f8, band: 0x6d7a90, maske: 0x67738c, ohr: 0x292f40 }],
    stufen: ['Rundes Bäuchlein, kurze Ärmchen','Steht schon wackelig','Rückenstreifen deuten sich an','Schnauze wird spitzer','Streckt sich nach oben','Streifen klar sichtbar','Lange Arme zum Graben','Schlanke Wächterfigur','Volle Größe, kräftige Zeichnung','Rotes Halstuch und Fernglas'] },
  elefant: { name: 'Elefant', bau: bauElefant, hoehe: 3.3, biom: 'savanne', futter: 'Äpfel', spezial: 'Wasserdusche', besucher: 30, kosten: 6000, frisst: 60, farbe: 0x93a0b8,
    felle: [
      { name: 'Blaugrau', selten: 'Normal', fell: 0xa3afc6, dunkel: 0x6d7892, rosa: 0xeeb0b4, nagel: 0xf1e6d6, schopf: 0x8a5a42 },
      { name: 'Savannenstaub', selten: 'Selten', fell: 0xc79a78, dunkel: 0x8a5c47, rosa: 0xf2b8a2, nagel: 0xf7ead6, schopf: 0x6a3a2a },
      { name: 'Weißer Elefant', selten: 'Episch', fell: 0xf4ecee, dunkel: 0xc3b3c2, rosa: 0xffb9c6, nagel: 0xfffaf0, schopf: 0xe7bd80 }],
    stufen: ['Wuschelschopf und Stummelrüssel','Rüssel wird beweglich','Ohren wachsen mit','Winzige Stoßzähne blitzen hervor','Kräftigere Beine','Schopf wird dünner','Große Segelohren','Lange Stoßzähne, Hautfalten','Mächtige gebogene Stoßzähne','Festdecke, Stirnschmuck, goldene Zahnspitzen'] },
  pinguin: { name: 'Pinguin', bau: bauPinguin, hoehe: 1.65, biom: 'eis', futter: 'Fisch', spezial: 'Bauchrutschen', besucher: 11, kosten: 700, frisst: 5, farbe: 0x34405e,
    felle: [
      { name: 'Kaiser', selten: 'Normal', rueck: 0x2c3650, glanz: 0x4d5f86, bauch: 0xfdfaf2, gold: 0xffb52e, kappe: 0x1f2436, daune: 0xa9b2c2, schnabel: 0xff8f5a, fuss: 0x3d3f50 },
      { name: 'Karamell', selten: 'Selten', rueck: 0xa9764c, glanz: 0xc99a6c, bauch: 0xfffaf0, gold: 0xffce6a, kappe: 0x7c5132, daune: 0xd8c2a6, schnabel: 0xffa07a, fuss: 0x7a5540 },
      { name: 'Polarblau', selten: 'Episch', rueck: 0x2f86d6, glanz: 0x74c4ff, bauch: 0xffffff, gold: 0x8ff0e0, kappe: 0x1d5aa6, daune: 0xb4d8f2, schnabel: 0xff9ec4, fuss: 0xff9a5c }],
    stufen: ['Frisch geschlüpft, Eierschale noch auf','Graues Flaumküken','Rundum flauschig','Dicker Flauschball','Mauser: Flaum fällt in Flecken aus','Nur noch halb flauschig','Glattes Gefieder, erstes Gelb','Frack sitzt, Hals färbt sich','Leuchtend goldener Hals','Kaiserkrone'] },
};

/* =====================================================================
   DINOS: T-Rex, Triceratops, Brachiosaurus, Stegosaurus, Raptor
   ===================================================================== */
/* Reife: 0 = Baby (süß), 1 = ausgewachsen (gefährlich) */
const boese = s => [0,0,0,.1,.2,.4,.7,.9,1,1][s-1];
const rauer = (F, s) => { const b = boese(s), d = c => mix(c, 0x1a1210, b*.22); return Object.assign({}, F, { haut: d(F.haut), muster: d(F.muster), bauch: mix(F.bauch, F.haut, b*.3), horn: mix(F.horn, 0xd9c29a, b*.4), kamm: d(F.kamm) }); };
/* Augen: Babys große Kulleraugen, Erwachsene schmaler Raubtierblick mit Brauenwulst */
const dinoAugen = (B, K, k, o, s, F) => {
  const b = boese(s);
  if (b < .5) return B.augen(K, k, Object.assign({}, o, { breite: o.breite*(1 - b*.55) }));
  for (const n of ['augeA', 'augeZ', 'augeF']) B.bone(n, 'kopf', [0, o.y, o.zc]);
  const f = feld(K, k);
  for (const q of [-1, 1]) {
    const ry = (o.ry + .25)*q, dx = sin(ry), dz = cos(ry), X = o.x*q, m = new THREE.Matrix4();
    const punkt = (kn, u, v, farbe, vor = 0) => {
      const px = X + u*q*dz, pz = o.zc - u*q*dx, py = o.y + v; let t = 24; while (t > 0 && f(px + dx*t, py, pz + dz*t) > 0) t -= .2;
      m.makeRotationY(ry); m.setPosition(px + dx*(t + .45 + vor), py, pz + dz*(t + .45 + vor)); m.multiply(new THREE.Matrix4().makeScale(.62, .62, 1.4)).multiply(new THREE.Matrix4().makeTranslation(-.5, -.5, -1));
      B.netz.gitter(new Uint8Array([1]), [farbe], 1, 1, 1, m.clone(), B.idx[kn], false);
    };
    B.spaeter(() => { for (let i = -3; i <= 3; i++) {
      const u = i*.6, oben = i < 0 ? 1 : 0; // innen tiefer = grimmiger Blick
      for (let j = -2; j <= 1 + oben; j++) { const v = j*.6, rand = abs(i) === 3 || j === -2 || j === 1 + oben; punkt('augeA', u, v, rand ? 0x1a0f10 : i === 0 ? 0x0c0808 : F.iris, i === 0 ? .06 : 0); }
      punkt('augeZ', u, -.3, 0x1a0f10); punkt('augeF', u, -.3 + (abs(i) < 2 ? .5 : 0), 0x1a0f10);
    }
    punkt('augeA', -.6, .6, 0xfff6d0, .15); if (B.w) for (const [u, v] of [[2.4, 1.5], [3, 2.1], [2.7, .6], [3.3, .9]]) punkt('kopf', u, v, 0x1a0f10, .1); });
    const a = [X - q*dz*2.4, o.y + .9, o.zc + q*q*dx*q*2.4], e = [X + q*dz*2.4, o.y + 2.5, o.zc - dx*q*q*2.4];
    let t = 24; while (t > 0 && f(X + dx*t, o.y + 1.6, o.zc + dz*t) > 0) t -= .2;
    B.teil('kopf', [C(a[0] + dx*t, a[1], o.zc + dz*t, e[0] + dx*(t - .8), e[1], o.zc + dz*(t - .8) - 1.2, .95, .7)], mix(F.muster, 0x1a0f10, .35), { k: 0, ton: .03 });
  }
  return B;
};
/* kleine Nasenlöcher direkt auf der Schnauze */
const nasen = (B, K, k, x, y, zc, F) => { for (const q of [-1, 1]) { const p = B.flaeche(K, k, q*x, y, zc, 0, 0); B.teil('kopf', [E(q*x, y, p[2] + .1, .75, .6, .7, 2)], mix(F.haut, 0x120c0c, .7), { k: 0, ton: 0 }); } };
const dinoBeine = (B, F, haut, o) => { // o: {paare: [[name,x,z,eltern,dicke,hoehe]]}
  for (const [n, X, z, el, lr, sy] of o) {
    const kn = sy*.48;
    B.bone(n, el, [X, sy, z]).bone(n + '2', n, [X, kn, z]);
    B.teil(n, [C(X, sy, z, X, kn, z, lr*1.25, lr*.95)], haut, { ton: .05 });
    B.teil(n + '2', [C(X, kn, z, X, lr*.9, z, lr*.95, lr*.85), R(X, 1.2, z + lr*.45, lr*1.08, 1.2, lr*1.3, 1)], (a, y, zz) => zz > z + lr*1.15 && y < 1.6 && (Math.floor(a - X + 40) % 2) === 0 ? F.kralle : haut(a, y, zz), { k: 1, ton: .05, schnitt: (a, y) => y > 0 });
    B.kontakt(n + '2', X, 0, z - lr*.6).kontakt(n + '2', X, 0, z + lr*1.4);
  }
};
const dinoSchwanz = (B, seg, z0, len, y, r0, fall, haut) => {
  let e = 'huefte';
  for (let i = 0; i < seg; i++) {
    const a = z0 - len*i/seg, b = a - len/seg, ya = y - fall*i/seg, yb = y - fall*(i+1)/seg, n = 'sw' + i;
    B.bone(n, e, [0, ya, a]); e = n;
    B.teil(n, [C(0, ya, a, 0, yb, b, lerp(r0, .8, i/seg), lerp(r0, .8, (i+1)/seg))], haut, { k: 0, ton: .05 });
  }
};
const musterHaut = (F, mitte, spann, streifen) => (x, y, z) => {
  const v = (y - mitte)/spann + (rausch(x*.45, y*.45, z*.45) - .5)*.3;
  if (v < -.42) return F.bauch;
  if (v > .05 && streifen && sin(z*streifen + rausch(x*.3, 2, z*.2)*3) > .62) return F.muster;
  return v > .6 ? mix(F.haut, F.muster, .3) : F.haut;
};
const zacke = (B, kn, x, y, z, h, br, farbe, neig = 0) => B.teil(kn, [C(x, y, z, x, y + h, z - neig, br, .35)], farbe, { k: 0, ton: .03 });
const unterkiefer = (B, F, y, z0, z1, br, zahn) => {
  B.bone('kiefer', 'kopf', [0, y, z0]);
  B.teil('kiefer', [C(0, y - 1, z0, 0, y - 1, z1, br, br*.62)], (x, yy, z) => yy > y - .9 && abs(x) < br*.45 && z < z1 - 1.5 ? 0x8c2f3c : yy > y - 1 ? mix(F.haut, 0x1a1210, .45) : F.bauch, { ton: .03, schnitt: (x, yy) => yy < y });
  if (zahn) for (const q of [-1, 1]) for (let z = z0 + br; z < z1; z += 2.2) B.teil('kiefer', [C(q*br*.5, y - .5, z, q*br*.5, y + .9, z, .65, .3)], 0xfffaf0, { k: 0, ton: 0 });
};

/* --- Zweibeiner: T-Rex und Raptor --- */
function theropode(B, s, F, rex, spino) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s); F = rauer(F, s);
  const bl = rex ? L(11, 20) : L(9, 18), bw = rex ? L(4.6, 6.6) : L(3.4, 4.6), bh = rex ? L(4.6, 6.8) : L(3.6, 4.9);
  const leg = rex ? L(6, 13) : L(5, 11.5), lr = rex ? L(2.2, 3.3) : L(1.4, 2);
  const by = leg + bh*.6, hw = rex ? L(6, 7.6) : L(4.8, 5), hh = rex ? L(5.4, 6.4) : L(4.4, 4.5), hd = rex ? L(5.4, 6.6) : L(4.6, 5);
  const hals = rex ? L(.5, 2) : L(1.5, 5), hy = by + bh*.55 + hh*.6 + hals, hz = bl/2 + hd*.35 + hals*.35, sl = spino ? L(4, 14.5) : rex ? L(3, 10) : L(3, 10.5);
  const haut = musterHaut(F, by, bh, rex ? (s > 2 ? .9 : 0) : 1.2);
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg, -1]).bone('rumpf', 'huefte', [0, by, -1]).bone('kopf', 'rumpf', [0, by + bh*.4, bl/2 - 1]);
  B.teil('rumpf', [E(0, by, -bl*.1, bw, bh, bl*.36, 2.3), E(0, by + bh*.15, bl*.22, bw*.88, bh*.92, bl*.3, 2.3)], haut, { k: 4, ton: .05, flaum: !rex && s <= 3 ? .5 : 0 });
  B.teil('kopf', [C(0, by + bh*.35, bl/2 - 2, 0, hy - hh*.3, hz - hd*.3, bw*.62, hw*.55)], musterHaut(F, hy - hh*.6, hh, 0), { ton: .05 });
  const sy = hy - hh*.35, vorn = hz + hd*.4 + sl, kw = hw*(1 - bo*.2), sw = hw*(spino ? .42 : rex ? .56 : .4);
  const K = [E(0, hy + hh*.05, hz, kw, hh*(.95 - bo*.1), hd*.85, 2.4), E(0, sy + hh*.24, hz + hd*.35 + sl*.45, sw, hh*(rex ? .38 : .3), sl*.55 + 1.6, 2.8), E(0, sy + hh*.2, vorn - .6, sw*.82, hh*(rex ? .3 : .24), 2.2, 2.4)];
  B.teil('kopf', K, (x, y, z, h) => {
    if (y < sy + .7) return mix(F.haut, 0x1a1210, .45);
    if (bo > .5 && y > hy + hh*.3 && h > .72) return mix(F.haut, F.muster, .8);
    if (abs(x) < 1.1 && y > sy + hh*.4) return mix(F.haut, F.muster, .5);
    return y < sy + hh*.25 ? mix(F.haut, F.bauch, .5) : F.haut;
  }, { k: 2.5, ton: .05, schnitt: (x, y, z) => !(z > hz + hd*.3 && y < sy) });
  for (const q of [-1, 1]) { let i = 0; for (let z = hz + hd*.6; z < vorn; z += 1.8, i++) { const lang = bo*(i % 3 === 1 ? 1.8 : .7) + .6; B.teil('kopf', [C(q*sw*.86, sy + .2, z, q*sw*.92, sy - lang, z + .2, .55 + bo*.2, .22)], 0xfff6e2, { k: 0, ton: 0 }); } }
  unterkiefer(B, F, sy - .5, hz + hd*.1, vorn - 1.2, sw*.78, false);
  nasen(B, K, 2.5, sw*.45, sy + hh*.36, hz, F);
  dinoAugen(B, K, 2.5, { x: kw*.6, y: hy + hh*.2, zc: hz, ry: .34, breite: L(3.6, 3.7), iris: bo > .5 ? 0xffb21e : F.iris }, s, F);
  if (s >= 4) for (const q of [-1, 1]) zacke(B, 'kopf', q*hw*.62, hy + hh*.75, hz + hd*.05, L(1, 2.4), 1.2, F.muster, 1);
  const bhaut = (x, y, z) => y < leg*.45 ? mix(F.haut, 0x1a1210, .18) : F.haut;
  for (const q of [-1, 1]) B.teil('huefte', [E(q*bw*.8, leg + bh*.2, -1.5, lr*1.1, bh*.62, lr*1.7)], haut, { ton: .05 });
  dinoBeine(B, F, bhaut, [['HL', -(bw*.82), -1, 'huefte', lr, leg + bh*.3], ['HR', bw*.82, -1, 'huefte', lr, leg + bh*.3]]);
  const al = rex ? L(3, 5.2) : L(4, 7.5), ar = rex ? 1.2 : 1.15, ay = by - bh*.15, az = bl*.32;
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'VL' : 'VR', X = q*bw*.95;
    B.bone(n, 'rumpf', [X, ay, az]).bone(n + '2', n, [X, ay - al*.5, az + 1]);
    B.teil(n, [C(X, ay, az, X, ay - al*.5, az + 1, ar*1.2, ar)], F.haut);
    B.teil(n + '2', [C(X, ay - al*.5, az + 1, X, ay - al*.6, az + 1 + al*.55, ar, ar*.8)], (a, y, z) => z > az + al*.5 ? F.kralle : F.haut);
    if (!rex && s >= 5) B.teil(n + '2', [E(X + q*.7, ay - al*.65, az + 1, .7, al*.34, al*.42)], F.feder, { flaum: .4 });
  }
  dinoSchwanz(B, 4, -bl*.38, rex ? L(10, 23) : L(10, 25), by + bh*.1, bw*.72, rex ? bh*.4 : 0, haut);
  if (rex && !spino && !B.w && s >= 6) for (let i = 0; i < 7; i++) { const z = bl*.28 - i*bl*.12; zacke(B, 'rumpf', 0, by + bh*.85, z, s >= 9 ? 3.2 : 1.8, 1, F.muster, 1); }
  if (!rex) {
    if (s >= 3) for (let i = 0; i < 3; i++) zacke(B, 'kopf', 0, hy + hh*.7, hz - i*2, L(2, 4.5) - i*.4, 1, F.feder, 2.4);
    if (s >= 7) B.teil('sw3', [E(0, by + bh*.1, -bl*.38 - L(10, 25)*.9, 2.6, .9, 3.6)], F.feder, { flaum: .5 });
    const k = L(.8, 2.2); for (const n of ['HL2', 'HR2']) { const p = B.knochen[B.idx[n]].pos; B.teil(n, [C(p[0] - Math.sign(p[0])*lr*.7, 1.2, p[2] + lr*.8, p[0] - Math.sign(p[0])*lr*.7, 1.6 + k, p[2] + lr*1.5, .8, .3)], F.kralle, { k: 0 }); }
  }
  if (s === 1) for (const q of [-1, 1]) B.teil('kopf', [E(q*hw*.3, hy + hh*.95, hz, hw*.42, 1.6, hd*.5)], (x, y, z, h) => h > .85 ? 0xd9d4c4 : 0xf8f4e6, { flaum: .5, ton: .02 });
  const segel = proStufe([1.6,2.4,3.4,4.6,6,7.6,9.2,10.8,12,12.6], s)*(B.w ? .76 : 1);
  if (spino) { // Rückensegel mit Strahlen
    const z0 = -bl*.62, z1 = bl*.4, ub = by + bh*.5;
    B.teil('rumpf', [R(0, ub + (segel + bh)/2, (z0 + z1)/2, 1, (segel + bh)/2 + 1, (z1 - z0)/2 + 1, .3)], (x, y, z) => { const u = clamp((z - z0)/(z1 - z0)), o = ub + bh*.45 + segel*Math.pow(sin(u*PI), .6); if (y > o || z < z0 || z > z1) return -1; return s === 10 && y > o - 1.5 ? 0xffcc3d : Math.floor(z - z0) % 4 === 0 ? mix(F.haut, F.muster, .7) : mix(F.haut, F.kamm, clamp((y - ub - bh*.4)/segel*1.5)); }, { ton: .05, schnitt: () => true });
  }
  if (s === 10 && !spino) { // Krone
    const cy = hy + hh*.95 + 1.2;
    B.teil('kopf', [E(0, cy, hz - 1, hw*.48, 3.6, hw*.48, 2)], (x, y, z) => { const d = Math.hypot(x, z - hz + 1), a = Math.atan2(x, z - hz + 1); if (d > hw*.46 || d < hw*.46 - 1.3 || y < cy - 1.4 || y > cy + .6 + (abs(((a/TAU*6 + 6.5) % 1) - .5) < .28 ? 2.4 : 0)) return -1; return y < cy - .4 ? 0xe0a11f : 0xffcc3d; }, { ton: .02, schnitt: () => true });
  }
  const fisch = (kn, x, y, z) => B.teil(kn, [E(x - .6, y, z, L(2.4, 4), L(1.1, 1.7), 1), E(x + L(3, 5), y, z, L(1, 1.4), L(1.3, 2), .7)], (a, b) => b > y ? 0x5f9ad8 : 0xe4f2fb, { k: 1.2, ton: .04 });
  NAPF(B, vorn + L(1.5, 2.5), L(4, 5.5), (k2, z) => spino ? fisch(k2, 0, 2.6, z) : B.teil(k2, [E(0, 2.2, z, 2.8, 1.8, 2.2), C(1.5, 2.6, z, 4.5, 3.6, z, .7)], (x, y) => x > 2.4 ? 0xfff4e8 : y > 2.8 ? 0xe86a6a : 0xb8323e, { k: 0 }));
  if (spino) { B.bone('hand', 'kopf', [0, sy, vorn - 2]); fisch('hand', 0, sy - .6, vorn - 2.4); }
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('kopf', 0, sy - 2.4, hz + hd*.3).kontakt('kopf', 0, sy - 2.4, vorn - 1);
  Object.assign(B.R, { art: 'zwei', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, sl, schwanz: 4, kopfH: spino ? max(hy + hh, by + bh*.95 + segel) : hy + hh, rex, spino });
}
const bauTrex = (B, s, F) => theropode(B, s, F, true), bauRaptor = (B, s, F) => theropode(B, s, F, false);

/* --- Vierbeiner-Dinos --- */
function dinoVier(B, s, F, o) {
  const { bl, bw, bh, leg, lr, buckel, streif } = o, by = leg + bh*.72, zb = -bl/2 + lr + .4, zf = bl/2 - lr - .2;
  const haut = musterHaut(F, by, bh, streif);
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]);
  B.teil('rumpf', [E(0, by, -bl*.14, bw, bh, bl*.38, 2.4), E(0, by + bh*buckel, -bl*.08, bw*.85, bh*.9, bl*.3, 2.2), E(0, by - bh*.04, bl*.2, bw*.92, bh*.92, bl*.32, 2.4)], haut, { k: 4, ton: .05 });
  dinoBeine(B, F, haut, [['VL', -(bw - lr*.7), zf, 'rumpf', lr*(o.vorn || 1), by - bh*.2], ['VR', bw - lr*.7, zf, 'rumpf', lr*(o.vorn || 1), by - bh*.2], ['HL', -(bw - lr*.7), zb, 'huefte', lr*1.08, by], ['HR', bw - lr*.7, zb, 'huefte', lr*1.08, by]]);
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3);
  return { by, zb, zf, haut };
}
function bauTriceratops(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s); F = rauer(F, s);
  const bl = L(14, 27), bw = L(6, 9.2), bh = L(5, 7.8), leg = L(4.2, 9), lr = L(2.3, 3.5);
  const { by, zb, zf, haut } = dinoVier(B, s, F, { bl, bw, bh, leg, lr, buckel: .18, streif: .7 });
  const hw = L(6.4, 7.6), hh = L(5.6, 6.8), hd = L(5.4, 6.4), hy = by + bh*.2 + hh*.4, hz = bl/2 + hd*.55;
  B.bone('kopf', 'rumpf', [0, by + bh*.2, bl/2 - 1]);
  const sw = proStufe([1.15,1.2,1.25,1.3,1.38,1.45,1.52,1.6,1.68,1.75], s)*(B.w ? .9 : 1), sz = hz - hd*.7, sy = hy + hh*.45;
  B.teil('kopf', [E(0, sy, sz, hw*sw, hh*sw*.92, 1.5, 2.2)], (x, y, z) => { const d = Math.hypot(x/(hw*sw), (y - sy)/(hh*sw*.92)); return d > .8 ? F.kamm : d > .55 ? F.muster : F.haut; }, { ton: .05 });
  if (s >= 4) for (let i = 0; i < 9; i++) { const a = -1.75 + i*.4375, x = sin(a)*hw*sw*.94, y = sy + cos(a)*hh*sw*.86, l = .8 + bo*2.6; B.teil('kopf', [C(x, y, sz, x + sin(a)*l, y + cos(a)*l, sz - .3, 1.1, .3)], F.horn, { k: 0, ton: .02 }); }
  const K = [E(0, hy, hz, hw*(1 - bo*.12), hh, hd, 2.4), E(0, hy - hh*.3, hz + hd*.7, hw*.46, hh*.5, hd*.6, 2.2), C(0, hy - hh*.35, hz + hd, 0, hy - hh*.72, hz + hd*1.5, hw*.27, .5)];
  B.teil('kopf', K, (x, y, z) => z > hz + hd*1.12 ? mix(F.haut, 0x2a1c14, .25 + bo*.35) : y < hy - hh*.55 ? mix(F.haut, F.bauch, .5) : F.haut, { k: 1.5, ton: .05 });
  unterkiefer(B, F, hy - hh*.66, hz, hz + hd*.95, hw*.3, false);
  nasen(B, K, 1.5, hw*.24, hy - hh*.18, hz, F);
  dinoAugen(B, K, 1.5, { x: hw*.54, y: hy + hh*.16, zc: hz, ry: .34, breite: L(3.7, 3.9), iris: bo > .5 ? 0xff9a1e : F.iris }, s, F);
  const hl = proStufe([.8,1.3,2.2,3.4,4.8,6.4,8.4,10.6,12.6,13.6], s)*(B.w ? .62 : 1), gold = s === 10;
  const hornF = (x, y, z) => gold && z > hz + hd*.55 + hl*.45 ? 0xffcc3d : F.horn;
  for (const q of [-1, 1]) B.teil('kopf', [C(q*hw*.46, hy + hh*.6, hz + hd*.45, q*hw*.7, hy + hh*.6 + hl*.45, hz + hd*.45 + hl*.95, L(1, 1.8), .25)], hornF, { k: 0, ton: .02 });
  B.teil('kopf', [C(0, hy - hh*.05, hz + hd*1.05, 0, hy - hh*.05 + hl*.5, hz + hd*1.05 + hl*.3, L(1.1, 1.6), .35)], hornF, { k: 0, ton: .02 });
  dinoSchwanz(B, 3, -bl/2 + 1.5, L(8, 17), by, bh*.55, bh*.8, haut);
  if (s === 10) B.bild('kopf', ['..R..','.RYR.','RYWYR','.RYR.','..R..'], { R: 0xe2405a, Y: 0xffcc3d, W: 0xffffff }, [0, sy + hh*.7, sz + 1.6], { ps: 1.2, tiefe: 2 });
  NAPF(B, hz + hd*1.6 + L(2, 3), L(4.5, 6), (k2, z) => B.teil(k2, [E(0, 2.4, z, 3, 2.2, 3)], (x, y, zz, h) => h > .5 ? 0x6cbb48 : 0x4e8f36, { flaum: .9 }));
  B.kontakt('kopf', 0, hy - hh*.9 - 1.5, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: sy + hh*sw*.8, schwanz: 3 });
}
function bauBrachio(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s); F = rauer(F, s);
  const bl = L(12, 23), bw = L(5.2, 8), bh = L(4.8, 7.4), leg = L(5, 12.5), lr = L(2.2, 3.4);
  const { by, zb, zf, haut } = dinoVier(B, s, F, { bl, bw, bh, leg, lr, buckel: .1, streif: 0, vorn: 1.08 });
  const hw = L(5.4, 5.6), hh = L(4.6, 4.6), hd = L(4.4, 4.8), n = 4;
  const nl = proStufe([6,8,10,12.5,15,17.5,20,23,26,29], s), y0 = by + bh*.3, z0 = bl/2 - 2.5, dy = nl*.9, dz = nl*.42, r0 = bw*.6, r1 = L(1.9, 2.3);
  let e = 'rumpf';
  for (let i = 0; i < n; i++) {
    const a = i/n, b = (i+1)/n, nm = 'hals' + i;
    B.bone(nm, e, [0, y0 + dy*a, z0 + dz*a]); e = nm;
    B.teil(nm, [C(0, y0 + dy*a, z0 + dz*a, 0, y0 + dy*b, z0 + dz*b, lerp(r0, r1, a), lerp(r0, r1, b))], (x, y, z) => z - (z0 + dz*(y - y0)/dy) > .8 ? F.bauch : F.haut, { ton: .05 });
  }
  const hy = y0 + dy + hh*.45, hz = z0 + dz + hd*.4;
  B.bone('kopf', e, [0, y0 + dy, z0 + dz]);
  const K = [E(0, hy, hz, hw*(1 - bo*.1), hh*(1 - bo*.12), hd, 2.4), E(0, hy - hh*.3, hz + hd*(.7 + bo*.25), hw*.55, hh*.4, hd*(.6 + bo*.2), 2.3), E(0, hy + hh*.6, hz + hd*.1, hw*.36, hh*.45, hd*.45)];
  B.teil('kopf', K, (x, y) => y < hy - hh*.55 ? mix(F.haut, F.bauch, .6) : F.haut, { k: 2, ton: .05 });
  unterkiefer(B, F, hy - hh*.6, hz, hz + hd*(1 + bo*.25), hw*.34, false);
  if (bo > .5) for (const q of [-1, 1]) for (let z = hz + hd*.8; z < hz + hd*1.45; z += 1.7) B.teil('kopf', [C(q*hw*.42, hy - hh*.52, z, q*hw*.46, hy - hh*.92, z, .55, .22)], 0xfff6e2, { k: 0, ton: 0 });
  nasen(B, K, 2, hw*.24, hy - hh*.08, hz, F);
  dinoAugen(B, K, 2, { x: hw*.54, y: hy + hh*.14, zc: hz, ry: .3, breite: L(3.4, 3.5), iris: bo > .5 ? 0xffb21e : F.iris }, s, F);
  if (s >= 6) for (let i = 0; i < n; i++) zacke(B, 'hals' + i, 0, y0 + dy*(i + .4)/n + lerp(r0, r1, i/n)*.3, z0 + dz*(i + .4)/n - lerp(r0, r1, i/n)*.9, 1.4 + bo*2, .9 + bo*.3, mix(F.muster, F.horn, bo*.5), 1.2);
  dinoSchwanz(B, 4, -bl/2 + 1.5, L(10, 24), by + bh*.1, bh*.6, bh*.9, haut);
  if (bo > .5) { for (let i = 0; i < 5; i++) zacke(B, 'rumpf', 0, by + bh*.85, bl*.2 - i*bl*.14, 1 + bo*2, 1.2, mix(F.muster, F.horn, .5), 1.2); for (const q of [-1, 1]) B.teil('sw3', [C(0, by + bh*.1 - bh*.7, -bl/2 + 1.5 - L(10, 24)*.9, q*4, by + bh*.1 - bh*.5, -bl/2 + 1.5 - L(10, 24)*1.02, 1.1, .3)], F.horn, { k: 0, ton: .02 }); }
  if (s === 10) for (let i = 0; i < 10; i++) { const a = i/10*TAU, c = [0xff8fb4, 0xffffff, 0xffd25e][i % 3]; B.teil('hals3', [E(cos(a)*(r1 + .8), y0 + dy*.86 + sin(a)*.6, z0 + dz*.86 + sin(a)*(r1 + .8), 1.4, 1.2, 1.4, 2)], c, { ton: .03 }); }
  NAPF(B, z0 + dz + L(6, 9), L(4.5, 6), (k2, z) => B.teil(k2, [E(0, 2.4, z, 3, 2.2, 3)], (x, y, zz, h) => h > .5 ? 0x6cbb48 : 0x4e8f36, { flaum: .9 }));
  B.bone('hand', 'kopf', [0, hy, hz + hd*1.3]);
  B.teil('hand', [E(0, hy - hh*.6, hz + hd*1.35, 2.6, 1.3, 1.6)], (x, y, z, h) => h > .5 ? 0x6cbb48 : 0x4e8f36, { flaum: .8 });
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 4, hals: n });
}
function bauStego(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s); F = rauer(F, s);
  const bl = L(14, 27), bw = L(5, 7.4), bh = L(5, 7.6), leg = L(4, 9), lr = L(2.1, 3.1);
  const { by, zb, zf, haut } = dinoVier(B, s, F, { bl, bw, bh, leg, lr, buckel: .34, streif: .8, vorn: .85 });
  const hw = L(5.4, 5.8), hh = L(4.8, 5), hd = L(4.6, 5.4), hy = by - bh*.2 + hh*.3, hz = bl/2 + hd*.75;
  B.bone('kopf', 'rumpf', [0, by - bh*.2, bl/2 - 1]);
  B.teil('kopf', [C(0, by - bh*.1, bl/2 - 2, 0, hy, hz - hd*.4, bw*.5, hw*.55)], F.haut);
  const K = [E(0, hy, hz, hw*(1 - bo*.14), hh*(1 - bo*.1), hd, 2.4), E(0, hy - hh*.3, hz + hd*.7, hw*.42, hh*.4, hd*.65, 2.2), C(0, hy - hh*.35, hz + hd*1.05, 0, hy - hh*.68, hz + hd*1.4, hw*.23, .5)];
  B.teil('kopf', K, (x, y, z) => z > hz + hd*1.12 ? mix(F.haut, 0x2a1c14, .25 + bo*.35) : y < hy - hh*.55 ? mix(F.haut, F.bauch, .5) : F.haut, { k: 1.5, ton: .05 });
  unterkiefer(B, F, hy - hh*.62, hz, hz + hd*.95, hw*.28, false);
  nasen(B, K, 1.5, hw*.22, hy - hh*.14, hz, F);
  dinoAugen(B, K, 1.5, { x: hw*.52, y: hy + hh*.17, zc: hz, ry: .34, breite: L(3.4, 3.5), iris: bo > .5 ? 0xff9a1e : F.iris }, s, F);
  const ph = proStufe([1.4,2.2,3,3.8,4.8,5.8,7.2,8.8,10,11], s)*(B.w ? .78 : 1), gold = s === 10;
  const platte = (kn, y, z, h) => B.teil(kn, [E(0, y + h*.4, z, 1.1, h*.75, h*.55, lerp(1.7, 1.15, bo))], (x, yy, zz) => Math.hypot((yy - y - h*.4)/(h*.75), (zz - z)/(h*.55)) > .68 ? (gold ? 0xffcc3d : F.horn) : F.kamm, { ton: .04 });
  [-.34, -.19, -.03, .13, .28, .4].forEach((q, i) => platte('rumpf', by + bh*(.98 + [-.02, .26, .34, .2, -.04, -.3][i]*1), bl*q, ph*[.75, .95, 1.1, 1, .8, .55][i]));
  const tl = L(10, 22);
  dinoSchwanz(B, 4, -bl/2 + 1.5, tl, by, bh*.62, bh*.7, haut);
  for (let i = 0; i < 2; i++) platte('sw' + i, by - bh*.7*(i + .5)/4 + lerp(bh*.62, .8, (i + .5)/4)*.7, -bl/2 + 1.5 - tl*(i + .5)/4, ph*(.62 - i*.18));
  const sl = L(1.2, 8.5);
  for (const i of [0, 1]) for (const q of [-1, 1]) { const z = -bl/2 + 1.5 - tl*(.82 + i*.14), y = by - bh*.7*(.82 + i*.14); B.teil('sw3', [C(q*.6, y, z, q*(1 + sl*.8), y + sl*.6, z - sl*.3, L(.8, 1.1), .3)], gold ? 0xffcc3d : F.horn, { k: 0, ton: .02 }); }
  NAPF(B, hz + hd*1.3 + L(2, 3), L(4, 5.5), (k2, z) => B.teil(k2, [E(0, 2.4, z, 3, 2.2, 3)], (x, y, zz, h) => h > .5 ? 0x6cbb48 : 0x4e8f36, { flaum: .9 }));
  B.kontakt('kopf', 0, hy - hh*.8 - 1.5, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: by + bh*1.34 + ph*.9, schwanz: 4 });
}

/* --- Bewegungen der Zweibeiner --- */
const ZB = {
  arme(P, T, a = .12) { P.r('VL', sin(T*2)*a, 0, 0); P.r('VR', sin(T*2 + 1)*a, 0, 0); },
  stehen(P, T, c, R) { atmen(P, T, R, 1.2); const g = sin(T*.5 + c.seed); P.r('kopf', sin(T*1.1)*.04, glatt(.3, .7, abs(g))*Math.sign(g)*.45, sin(T*.7)*.05); ZB.arme(P, T); schwanz(P, T, R, { tempo: 1.5, weite: .13 }); },
  gang(P, T, c, R, f, A, neig) {
    const p = TAU*T*f;
    for (const [n, o] of [['HL',0],['HR',PI]]) { P.r(n, sin(p + o)*A); P.r(n + '2', max(0, -cos(p + o))*A*1.4); }
    P.r('huefte', 0, sin(p)*.07, sin(p)*.05); P.r('rumpf', neig + sin(p*2)*.04); P.r('kopf', -neig + sin(p*2 + .7)*.06, -sin(p)*.07); ZB.arme(P, T*4, .25);
    schwanz(P, T, R, { tempo: f*TAU*.5, weite: .2, heben: -neig*.4 }); c.tempo = 4*A*R.leg*f*.8; if (c.takt(f*2)) c.ereignis('staub', 'huefte', 2);
  },
  laufen(P, T, c, R) { ZB.gang(P, T, c, R, lerp(1.8, R.rex ? .9 : 1.5, c.t), .5, 0); },
  rennen(P, T, c, R) { ZB.gang(P, T, c, R, lerp(2.8, R.rex ? 1.6 : 2.6, c.t), .85, .16); P.luft = abs(sin(TAU*T*lerp(2.8, R.rex ? 1.6 : 2.6, c.t)))*R.leg*.12; P.mund = 1; },
  springen(P, T, c, R) {
    const u = (T % 1.4)/1.4, duck = puls(u, 0, .2, .24, .32), fl = clamp((u - .28)/.4), st = fl > 0 && fl < 1 ? sin(fl*PI) : 0, land = puls(u, .66, .7, .74, .92), b = duck + land*.8;
    P.luft = 4*fl*(1 - fl)*R.leg*(R.rex ? .6 : 1.4); for (const n of ['HL','HR']) { P.r(n, -b*.8 + st*.5); P.r(n + '2', b*1.5 + st*.3); }
    P.r('rumpf', b*.15 - st*.2); P.r('kopf', -b*.15); ZB.arme(P, T*8, .4*st); schwanz(P, T, R, { tempo: 3, weite: .1, heben: st*.2 }); P.mund = st > .3 ? 1 : 0; P.auge = st > .3 ? 2 : 0; if (c.einmal(u > .68, 'l')) c.ereignis('staub', 'huefte', 6);
  },
  buecken(P, R, w) { P.r('rumpf', .42*w); P.r('kopf', .28*w); P.mv('kopf', 0, -R.hh*.55*w, 0); for (const n of ['HL','HR']) { P.r(n, -.35*w); P.r(n + '2', .7*w); } },
  fressen(P, T, c, R) { ZB.buecken(P, R, 1); const k = abs(sin(T*6)); P.r('kopf', k*.1, sin(T*2.3)*.12); P.mund = k > .45 ? 1 : 0; P.zeige.futter = 1; P.zeige.napf = 1; schwanz(P, T, R, { tempo: 1.8, weite: .25, heben: .2 }); if (c.takt(4)) c.ereignis('kruemel', 'kiefer', 1, 0xe86a6a); },
  trinken(P, T, c, R) { ZB.buecken(P, R, 1); const k = sin(T*11); P.r('kopf', k*.05); P.mund = k > 0 ? 1 : 0; P.zeige.napf = 1; schwanz(P, T, R, { tempo: 1.4, weite: .18, heben: .2 }); if (c.takt(6)) c.ereignis('wasser', 'kiefer', 1); },
  sitzen(P, T, c, R) { atmen(P, T, R, 1.5); for (const n of ['HL','HR']) { P.r(n, -1.15); P.r(n + '2', 1.9); } P.r('rumpf', -.18); P.r('kopf', .15, sin(T*.6)*.35, sin(T*.8)*.08); ZB.arme(P, T*.6); schwanz(P, T, R, { tempo: 1.4, weite: .25, heben: .14 }); },
  schlafen(P, T, c, R) { const b = sin(T*1.25); for (const n of ['HL','HR']) { P.r(n, -1.35); P.r(n + '2', 2.3); } P.r('rumpf', .06); P.s('rumpf', 1 + b*.018, 1 + b*.04, 1); P.r('kopf', .4 + b*.02, .3, .12); P.mv('kopf', 0, -R.hh*.6, 0); for (let i = 0; i < R.schwanz; i++) P.r('sw' + i, i ? 0 : -.1, .42); P.auge = 1; if (c.takt(.8)) c.ereignis('zzz', 'kopf', 1); },
  freuen(P, T, c, R) { const p = T*(9 - 2*c.t), h = abs(sin(p*.5)); P.luft = h*R.leg*.3; P.r('huefte', 0, sin(p*.5)*.12, sin(p*.5)*.08); P.r('kopf', -.2 + sin(p)*.1, 0, sin(p*.5)*.22); ZB.arme(P, T*6, .6); schwanz(P, T, R, { tempo: 14, weite: .35 }); P.auge = 2; P.mund = 1; if (c.takt(2.2)) c.ereignis('herz', 'kopf', 1); },
  spezial(P, T, c, R) {
    if (R.spino) { // Fischfang: lauern, zuschnappen, hochreißen
      const u = (T % 3.8)/3.8, lau = puls(u, .02, .18, .32, .38), st = puls(u, .33, .38, .46, .56), hoch = puls(u, .48, .58, .84, .96);
      ZB.buecken(P, R, lau*.6 + st); P.r('rumpf', -hoch*.2); P.r('kopf', -hoch*.4, hoch*sin(T*16)*.14); P.mund = (u > .3 && u < .4) || (u > .72 && u < .82) ? 2 : 0;
      P.zeige.hand = u > .4 && u < .78 ? 1 : 0; ZB.arme(P, T*3, .25); schwanz(P, T, R, { tempo: 3, weite: .16, heben: st*.2 }); if (c.einmal(u > .38, 'schnapp')) c.ereignis('wasser', 'kiefer', 14); P.auge = u > .8 && u < .95 ? 2 : 0; return;
    }
    if (R.rex) { // Brüllen
      const u = (T % 3.6)/3.6, hol = puls(u, .02, .2, .24, .32), ruf = puls(u, .28, .36, .8, .94), z = ruf*sin(T*34);
      P.r('rumpf', hol*.2 - ruf*.22); P.r('kopf', hol*.3 - ruf*.45, z*.06); P.mund = ruf > .3 ? 2 : 0; ZB.arme(P, T*7, .5*ruf); schwanz(P, T, R, { tempo: 5, weite: .12 + ruf*.2, heben: ruf*.15 }); P.auge = ruf > .5 ? 2 : 0; if (ruf > .8 && c.takt(5)) { c.ereignis('ruf', 'kopf', 2); c.ereignis('staub', 'huefte', 2); } return;
    }
    const u = (T % 2.4)/2.4, duck = puls(u, .02, .2, .32, .4), fl = clamp((u - .36)/.32), st = fl > 0 && fl < 1 ? sin(fl*PI) : 0, land = puls(u, .66, .7, .76, .92), b = duck + land*.7; // Sprungangriff
    P.luft = 4*fl*(1 - fl)*R.leg*1.3; for (const n of ['HL','HR']) { P.r(n, -b*.8 - st*1.1); P.r(n + '2', b*1.6 + st*.3); }
    P.r('rumpf', b*.2 - st*.35); P.r('kopf', st*.2); P.r('VL', -st*1.5, 0, -st*.5); P.r('VR', -st*1.5, 0, st*.5); P.mund = st > .2 ? 1 : 0; schwanz(P, T, R, { tempo: 4, weite: .1, heben: st*.3 }); if (c.einmal(u > .68, 's')) c.ereignis('staub', 'huefte', 8);
  },
};
/* Feinschliff je Dino: Kiefer, langer Hals, eigene Spezialaktion */
function dinoExtra(art, name, P, T, c, R) {
  const offen = P.mund === 2 ? .7 : P.mund ? .32 : (art === 'trex' || art === 'raptor') && c.t > .8 && name !== 'schlafen' ? .16 + max(0, sin(T*1.6))*.05 : 0; if (offen) P.r('kiefer', offen);
  if (art === 'brachio' || art === 'giraffe') {
    const tief = name === 'trinken' ? 1 : name === 'fressen' ? 1 - puls((T % 5)/5, .35, .5, .85, .98) : name === 'schlafen' ? .9 : 0;
    const hoch = name === 'spezial' && art === 'brachio' ? puls((T % 5)/5, .05, .25, .8, .96) : name === 'fressen' ? 1 - tief : 0;
    const w = sin(T*.9)*.04;
    for (let i = 0; i < 4; i++) P.r('hals' + i, [.95, .55, .3, .15][i]*tief - [.12, .08, .04, 0][i]*hoch + (name === 'laufen' || name === 'rennen' ? sin(T*5 - i*.6)*.04 : w), name === 'schlafen' ? .22 : sin(T*.5 + c.seed - i*.4)*.05);
    if (tief) P.r('kopf', -1.25*tief);
    if (name === 'fressen' || name === 'trinken') { P.zeige.hand = name === 'fressen' && hoch > .5 ? 1 : 0; P.zeige.futter = name === 'fressen' ? 1 : 0; P.zeige.napf = 1; }
    if (name === 'spezial' && art === 'brachio') { P.zeige.hand = hoch > .7 ? 1 : 0; P.zeige.napf = 0; P.r('kiefer', hoch*abs(sin(T*7))*.3); }
  }
  if (art === 'ankylo' && name === 'spezial') { const u = (T % 2.2)/2.2, h = puls(u, .05, .3, .42, .5), z = puls(u, .44, .52, .66, .9); for (let i = 0; i < 4; i++) P.r('sw' + i, i ? 0 : -.1*h, h*.4 - z*.5); P.r('huefte', 0, h*.18 - z*.22); P.r('kopf', 0, h*.3 - z*.2); if (c.einmal(u > .52, 'keule')) c.ereignis('staub', 'sw3', 14); }
  if (art === 'stego' && name === 'spezial') for (let i = 0; i < 4; i++) P.r('sw' + i, i ? 0 : -.12, sin(T*5 - i*.55)*.42);
  if (art === 'triceratops' && name === 'spezial') { const u = (T % 2.4)/2.4, a = puls(u, .02, .2, .42, .5), z = puls(u, .46, .54, .7, .9); P.r('kopf', a*.42 - z*.45); P.r('rumpf', a*.08 - z*.06); }
}
const dinoSpezial = (art, P, T, c, R) => { // Grundhaltung für Vierbeiner-Spezial
  atmen(P, T, R); schwanz(P, T, R, { tempo: 2, weite: .12 });
  if (art === 'triceratops') { const u = (T % 2.4)/2.4; if (c.einmal(u > .55, 'stoss')) c.ereignis('staub', 'kopf', 10); }
  if (art === 'stego' && c.takt(3)) c.ereignis('staub', 'huefte', 3);
  if (art === 'brachio' && (T % 5) > 1.5 && (T % 5) < 3.8 && c.takt(5)) c.ereignis('kruemel', 'kopf', 2, 0x6cbb48);
};
const dinoFell = (name, selten, fell, bauch, muster, kamm, iris, o = {}) => Object.assign({ name, selten, fell, haut: fell, bauch, muster, kamm, iris, horn: 0xfdf3dc, kralle: 0x4a3f3a, schnabel: 0x8a6a4a, feder: kamm }, o);
Object.assign(ARTEN, {
  trex: { name: 'T-Rex', bau: bauTrex, hoehe: 3, biom: 'vulkan', futter: 'Fleisch', spezial: 'Brüllen', besucher: 45, kosten: 12000, frisst: 70,
    felle: [dinoFell('Waldgrün', 'Normal', 0x5f9a4a, 0xf1dfa8, 0x35603a, 0xd9742f, 0xe0a52e), dinoFell('Lavarot', 'Selten', 0xc2503a, 0xffd9a0, 0x6e2a28, 0xffa42e, 0xf2c94c), dinoFell('Nachtblau', 'Episch', 0x3d4f8f, 0xcfd8ff, 0x232a55, 0x6fe0e8, 0x7ff0c8)],
    stufen: ['Eierschale auf dem Kopf, winzige Zähne','Tapst auf wackeligen Beinen','Erste Streifen','Kleine Augenhörner','Schnauze wird länger','Rückenzacken wachsen','Kräftige Hinterbeine','Mächtiger Kiefer','Große Zacken, voller Körper','Goldene Königskrone'] },
  triceratops: { name: 'Triceratops', bau: bauTriceratops, hoehe: 2.4, biom: 'savanne', futter: 'Farn', spezial: 'Hornstoß', besucher: 32, kosten: 7000, frisst: 45,
    felle: [dinoFell('Moosoliv', 'Normal', 0x93a85a, 0xead9a8, 0x5f7a3c, 0xe0893e, 0x9a6b3a), dinoFell('Korallen', 'Selten', 0xe28a6a, 0xffe6c8, 0xa84a48, 0xffc04a, 0x6fc07a), dinoFell('Amethyst', 'Episch', 0x8b72c4, 0xe9dcff, 0x553f8c, 0xff8fc4, 0x58d6e8)],
    stufen: ['Runder Winzling mit Hornknubbeln','Nackenschild wird sichtbar','Hörner spitzen heraus','Stämmige Beine','Zacken am Schild','Hörner biegen nach vorn','Großer Schild','Lange Stirnhörner','Riesiger Schild, mächtige Hörner','Goldene Hornspitzen und Schildjuwel'] },
  brachio: { name: 'Brachiosaurus', bau: bauBrachio, hoehe: 4.4, biom: 'dschungel', futter: 'Blätter', spezial: 'Baumkrone', besucher: 40, kosten: 10000, frisst: 80,
    felle: [dinoFell('Lagune', 'Normal', 0x5fa8a0, 0xe4f0d0, 0x2f6f72, 0x2f6f72, 0x8a5a3c), dinoFell('Sandstein', 'Selten', 0xd9a066, 0xfbe9c8, 0x9c6438, 0x9c6438, 0x4fa8d8), dinoFell('Sternenhimmel', 'Episch', 0x4a4a9a, 0xc9c4f4, 0xffe27a, 0xffe27a, 0x7fd8ff)],
    stufen: ['Kurzer Hals, große Augen','Hals streckt sich','Kann schon Büsche erreichen','Beine werden länger','Hals wächst weiter','Zacken am Hals','Schwanz wird lang','Überragt den Zaun','Turmhoher Hals','Blumenkette um den Hals'] },
  stego: { name: 'Stegosaurus', bau: bauStego, hoehe: 2.6, biom: 'bambus', futter: 'Farn', spezial: 'Schwanzschlag', besucher: 28, kosten: 5500, frisst: 35,
    felle: [dinoFell('Sonnengelb', 'Normal', 0xc9a43e, 0xf7e7b4, 0x8a6a2a, 0xd9542f, 0x6b4a35), dinoFell('Jade', 'Selten', 0x4faa78, 0xdcf2cc, 0x2a6e50, 0xffb23e, 0xe0a52e), dinoFell('Rosenquarz', 'Episch', 0xd989b0, 0xffe6f0, 0x8f4a78, 0x8a5cd0, 0x58c4e8)],
    stufen: ['Winzige Rückenhöcker','Platten sprießen','Platten werden bunt','Kräftigere Beine','Schwanzstacheln wachsen','Buckel wird rund','Große Platten','Lange Stacheln','Riesige Rückenplatten','Goldene Plattenränder und Stacheln'] },
  raptor: { name: 'Raptor', bau: bauRaptor, hoehe: 1.8, biom: 'wueste', futter: 'Fleisch', spezial: 'Sprungangriff', besucher: 18, kosten: 2000, frisst: 12,
    felle: [dinoFell('Wüstenbraun', 'Normal', 0xb9783f, 0xf6e0bc, 0x5c3a28, 0xd23f3a, 0xf2c94c), dinoFell('Dschungel', 'Selten', 0x3f9a6e, 0xe2f2c0, 0x1f4f46, 0x2fb8e0, 0xffa42e), dinoFell('Geisterweiß', 'Episch', 0xeef0f6, 0xffffff, 0x8f9ac0, 0x8a6cf0, 0xe2405a)],
    stufen: ['Flaumiges Küken mit Eierschale','Flitzt schon herum','Federschopf sprießt','Kleine Augenhörner','Armfedern wachsen','Sichelkralle wird groß','Schwanzfächer','Schlanker Jäger','Prächtiges Gefieder','Goldene Krone'] },
});

/* =====================================================================
   FABELWESEN: Drache, Einhorn, Greif, Phönix, Neunschwanz-Fuchs
   ===================================================================== */
const FABEL = ['drache', 'einhorn', 'greif', 'phoenix', 'kitsune'];
const krone = (B, kn, cx, cy, cz, rad, stein = 0xe2405a) => B.teil(kn, [E(cx, cy, cz, rad + .9, 5, rad + .9, 2)], (x, y, z) => {
  const d = Math.hypot(x - cx, z - cz), a = Math.atan2(x - cx, z - cz), zack = abs(((a/TAU*6 + 6.5) % 1) - .5);
  if (d > rad + .3 || d < rad - 1.1 || y < cy - 1.2 || y > cy + 1.2 + (zack < .28 ? 2.6 : 0)) return -1;
  return zack < .14 && y > cy - .5 && y < cy + .9 ? stein : y < cy - .3 ? 0xe0a11f : 0xffcc3d;
}, { ton: .02, schnitt: () => true });
/* vier Beine; fuss(n, x, y, z, X, Z, r) darf eine Farbe für Pfote/Huf/Kralle liefern */
function fabelBeine(B, farbe, X, zf, zb, sy, leg, lr, o = {}) {
  const kn = leg*.5;
  for (const [n, x, z, e, d] of [['VL',-1,zf,'rumpf',o.vorn || 1],['VR',1,zf,'rumpf',o.vorn || 1],['HL',-1,zb,'huefte',1.08],['HR',1,zb,'huefte',1.08]]) {
    const XX = x*X, r = lr*d, fb = (a, y, zz, h) => { const f = o.fuss && o.fuss(n, a, y, zz, XX, z, r); return f === undefined || f === null ? (typeof farbe === 'number' ? farbe : farbe(a, y, zz, h)) : f; };
    B.bone(n, e, [XX, sy, z]).bone(n + '2', n, [XX, kn, z]);
    B.teil(n, [C(XX, sy, z, XX, kn, z, r*1.2, r*.95)], fb, { flaum: o.flaum || 0 });
    const fuss = o.huf ? R(XX, 1.2, z + .2, r*1.12, 1.2, r*1.15, .5) : R(XX, 1.3, z + .8, r*1.05, 1.3, r*1.35, 1.2);
    B.teil(n + '2', [C(XX, kn, z, XX, r*.9 + .8, z, r*.95, r*(o.huf ? .8 : .88)), fuss], fb, { k: 1, schnitt: (a, y) => y > 0, flaum: (o.flaum || 0)*.5 });
    B.kontakt(n + '2', XX, 0, z - 1).kontakt(n + '2', XX, 0, z + r);
  }
}
/* Flügel liegen beim Bauen flach ausgebreitet zur Seite; die Pose klappt sie */
function fluegel(B, sx, sy, sz, span, tiefe, o) {
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'fluL' : 'fluR', X = q*sx, tip = [q*(sx + span), sy + span*.08, sz - tiefe*.25];
    B.bone(n, 'rumpf', [X, sy, sz]);
    const hinten = u => o.feder ? sz - tiefe*(.95 - .25*u) - ((u*7) % 1)*tiefe*.18 : sz - tiefe*(.9 - .3*u) + abs(sin(u*PI*3))*tiefe*.28;
    B.teil(n, [E(q*(sx + span*.5), sy, sz - tiefe*.45, span*.55, 1.1, tiefe*.6, 2.2)], (x, y, z, h) => {
      const u = clamp((abs(x) - sx)/span), v = (sz + 1 - z)/tiefe;
      if (o.feder) return u > .62 || v > .62 ? o.spitze : v < .28 ? o.deck : (Math.floor(abs(x)*.9) % 2 ? o.farbe : mix(o.farbe, o.spitze, .25));
      return abs(sin(u*PI*3 - .2)) < .1 + (1 - u)*.05 && v > .1 ? o.ader : o.farbe;
    }, { k: 0, ton: .04, schnitt: (x, y, z) => { const u = (abs(x) - sx)/span; return u > -.05 && z < sz + 1.2 && z > hinten(clamp(u)); } });
    B.teil(n, [C(X, sy, sz, tip[0]*.55, sy + span*.12, sz + tiefe*.05, o.dick || 1.3, 1.1), C(tip[0]*.55, sy + span*.12, sz + tiefe*.05, tip[0], tip[1], tip[2], 1.1, .6)], o.feder ? o.deck : o.ader, { k: 1, ton: .03 });
    if (!o.feder) B.teil(n, [C(tip[0]*.55, sy + span*.12, sz + tiefe*.05, tip[0]*.6, sy + span*.18, sz + 2, .7, .3)], o.kralle || 0xfdf3dc, { k: 0 });
  }
  B.R.fluegel = 1;
}

/* --- Drache --- */
function bauDrache(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s)*.7;
  const bl = L(12, 26), bw = L(5, 7.2), bh = L(4.8, 6.8), leg = L(3.6, 9.5), lr = L(2, 3);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(6.6, 6.6), hh = L(5.8, 5.6), hd = L(5.4, 6.4), hals = L(1.5, 6);
  const hy = by + bh*.55 + hh*.45 + hals*.75, hz = bl/2 + hd*.25 + hals*.55;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]).bone('kopf', 'rumpf', [0, by + bh*.3, bl/2 - 1.5]);
  const haut = (x, y, z, h) => {
    if (y < by - bh*.3 && abs(x) < bw*.62) return Math.floor(z*.55 + 40) % 2 ? F.bauch : mix(F.bauch, F.muster, .22);
    return h > .82 ? mix(F.haut, F.muster, .55) : y > by + bh*.55 ? mix(F.haut, F.muster, .25) : F.haut;
  };
  B.teil('rumpf', [E(0, by, -bl*.12, bw, bh, bl*.36, 2.4), E(0, by + bh*.1, bl*.2, bw*.92, bh*.95, bl*.3, 2.4)], haut, { k: 4, ton: .05 });
  B.teil('kopf', [C(0, by + bh*.3, bl/2 - 2, 0, hy - hh*.35, hz - hd*.4, bw*.62, L(3.4, 2.9))], (x, y, z, h) => z - (bl/2 - 2) > 0 && y < hy - hh*.3 - (z - hz)*.2 - 1.2 ? F.bauch : haut(x, y + 99, z, h), { k: 2, ton: .05 });
  const sl = L(1.5, 6), sy = hy - hh*.32, vorn = hz + hd*.55 + sl;
  const K = [E(0, hy, hz, hw*(1 - bo*.15), hh*(1 - bo*.08), hd*.9, 2.5), E(0, sy + hh*.25, hz + hd*.4 + sl*.4, hw*.5, hh*.4, sl*.55 + 2, 2.6), E(0, sy + hh*.22, vorn - .4, hw*.42, hh*.32, 2, 2.4)];
  B.teil('kopf', K, (x, y, z, h) => y < sy + .6 ? mix(F.haut, 0x1a1210, .4) : y < sy + hh*.2 && z > hz ? F.bauch : h > .85 ? mix(F.haut, F.muster, .5) : F.haut, { k: 2.4, ton: .05, schnitt: (x, y, z) => !(z > hz + hd*.35 && y < sy) });
  if (bo > .2) for (const q of [-1, 1]) for (let z = hz + hd*.6, i = 0; z < vorn - .5; z += 2, i++) B.teil('kopf', [C(q*hw*.36, sy + .2, z, q*hw*.38, sy - .5 - bo*(i % 2 ? 1.6 : .8), z, .5, .22)], 0xfff6e2, { k: 0, ton: 0 });
  unterkiefer(B, F, sy - .5, hz + hd*.1, vorn - 1, hw*.36, false);
  nasen(B, K, 2.4, hw*.2, sy + hh*.42, hz, F);
  dinoAugen(B, K, 2.4, { x: hw*.56, y: hy + hh*.12, zc: hz, ry: .32, breite: L(4.4, 3.6), iris: F.iris }, s, F);
  const hl = proStufe([1, 1.6, 2.4, 3.4, 4.4, 5.4, 6.4, 7.4, 8.4, 9.2], s)*(B.w ? .6 : 1);
  for (const q of [-1, 1]) {
    B.teil('kopf', [C(q*hw*.42, hy + hh*.6, hz - hd*.35, q*hw*.56, hy + hh*.6 + hl*.5, hz - hd*.35 - hl*.55, L(1.4, 1.6), .5), C(q*hw*.56, hy + hh*.6 + hl*.5, hz - hd*.35 - hl*.55, q*hw*.6, hy + hh*.6 + hl*.55, hz - hd*.35 - hl*1.1, .5, .25)], (x, y, z) => s === 10 && y > hy + hh*.6 + hl*.35 ? 0xffcc3d : F.horn, { k: .6, ton: .03 });
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.88, ey = hy + hh*.15;
    B.bone(n, 'kopf', [ex, ey, hz - hd*.4]);
    B.teil(n, [C(ex, ey, hz - hd*.4, ex + q*L(2.2, 3.4), ey + L(.8, 1.2), hz - hd*.4 - L(2, 3.6), L(1.3, 1.5), .3)], F.kamm, { k: 0 });
  }
  const zz = proStufe([0, 0, 4, 5, 6, 7, 8, 8, 9, 9], s);
  for (let i = 0; i < zz; i++) { const z = bl*.32 - i*bl*.11; zacke(B, 'rumpf', 0, by + bh*(.9 - abs(i - zz*.4)*.02), z, L(1.2, 2.6) + (i % 2)*.4, L(.9, 1.1), F.kamm, .9); }
  const tl = L(9, 24), ty = by + bh*.15, tf = bh*.25;
  dinoSchwanz(B, 4, -bl/2 + 1.5, tl, ty, bw*.6, tf, haut);
  const ez = -bl/2 + 1.5 - tl, ey = ty - tf;
  B.teil('sw3', [E(0, ey + .2, ez - 1, L(2, 3.4), .9, L(2.4, 3.8), 1.6)], F.kamm, { k: 0, ton: .04 });
  for (let i = 0; i < 3 && s >= 4; i++) zacke(B, 'sw' + i, 0, ty - tf*(i + .5)/4 + bw*.6*lerp(1, .3, i/4)*.6, -bl/2 + 1.5 - tl*(i + .5)/4, L(.8, 1.8), .8, F.kamm, .8);
  fabelBeine(B, haut, bw - lr*.72, zf, zb, leg + bh*.25, leg, lr, { fuss: (n, a, y, zz, X, Z, r) => zz > Z + r*1.2 && y < 1.5 && Math.floor(a - X + 40) % 2 === 0 ? F.kralle : y < 2.5 ? mix(F.haut, F.muster, .3) : null });
  fluegel(B, bw*.55, by + bh*.8, bl*.16, L(5, 18), L(5, 12.5), { farbe: F.flug, ader: F.muster, kralle: F.horn });
  if (s === 1) B.teil('rumpf', [E(0, by + bh*.55, -bl*.1, bw*1.06, bh*.75, bl*.34, 2.3)], (x, y, z, h) => h > .9 ? 0xe6d8c0 : 0xfbf4e2, { dick: .6, ton: .02, schnitt: (x, y, z) => y > by + bh*.55 + (Math.floor(z*.8 + 40) % 2 ? .9 : 0) });
  if (s === 10) krone(B, 'kopf', 0, hy + hh*.95, hz + .5, hw*.4);
  NAPF(B, vorn + L(2, 3), L(4, 5.6), (k2, z) => B.teil(k2, [E(0, 2.2, z, 2.8, 1.8, 2.2), C(1.5, 2.6, z, 4.5, 3.6, z, .7)], (x, y) => x > 2.4 ? 0xfff4e8 : y > 2.8 ? 0xe86a6a : 0xb8323e, { k: 0 }));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('kopf', 0, sy - 2, vorn - 1);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 4, spitze: [B.idx.kopf, 0, sy - .3 - (by + bh*.3), vorn + .5 - (bl/2 - 1.5)] });
}

/* --- Einhorn --- */
function bauEinhorn(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t);
  const bl = L(11, 22), bw = L(4.2, 5.6), bh = L(4.4, 6), leg = L(7, 15.5), lr = L(1.7, 2.1);
  const by = leg + bh*.7, zb = -bl/2 + lr + .8, zf = bl/2 - lr - .6, flaum = s <= 2 ? .5 : 0;
  const nb = [0, by + bh*.35, bl/2 - 2], nh = L(4, 10), nz = L(1, 3.5);
  const hw = L(5.4, 4.6), hh = L(5.2, 4.6), hd = L(4.8, 4.6), hy = nb[1] + nh + hh*.35, hz = nb[2] + nz + hd*.2;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]).bone('kopf', 'rumpf', nb);
  const fell = (x, y, z, h) => F.sterne && h > .965 ? 0xfff6c4 : y < by - bh*.55 ? mix(F.fell, F.bauch, .5) : F.fell;
  B.teil('rumpf', [E(0, by, -bl*.12, bw, bh, bl*.34, 2.4), E(0, by + bh*.05, bl*.18, bw*.95, bh*.98, bl*.32, 2.4)], fell, { k: 4, ton: .04, flaum });
  B.teil('kopf', [C(nb[0], nb[1], nb[2], 0, hy - hh*.3, hz - hd*.4, bw*.68, L(2.8, 2.6))], fell, { k: 2, ton: .04, flaum });
  const sn = L(.7, 1.25)*hd, K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy - hh*.5, hz + hd*.55 + sn*.5, hw*.62, hh*.5, sn*.8 + 1, 2.4)];
  B.teil('kopf', K, (x, y, z, h) => z > hz + hd*.5 + sn*.7 ? F.maul : fell(x, y, z, h), { k: 2.5, ton: .04, flaum: flaum*.6 });
  B.augen(K, 2.5, { x: hw*.5, y: hy + hh*.12, zc: hz, ry: .42, breite: L(4.6, 3.8), iris: F.iris, ring: 0xffffff });
  B.mund(K, 2.5, { y: hy - hh*.62, zc: hz, ps: L(.66, .7), nase: F.nase });
  if (s <= 4) for (const q of [-1, 1]) B.bild('kopf', ['PP','PP'], { P: 0xffb3c6 }, B.flaeche(K, 2.5, q*hw*.62, hy - hh*.3, hz, q*.7), { ry: q*.7, ps: .85, tiefe: 2 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.55, ey = hy + hh*.75, eh = L(2.6, 3.6);
    B.bone(n, 'kopf', [ex, ey, hz - hd*.3]);
    B.teil(n, [C(ex, ey - .5, hz - hd*.3, ex + q*.8, ey + eh, hz - hd*.4, 1.6, .35)], (x, y, z) => z > hz - hd*.3 + .3 && y < ey + eh*.7 ? 0xffc8d8 : F.fell, { k: 0 });
  }
  const hl = proStufe([.9, 1.6, 2.6, 3.6, 4.6, 5.6, 6.6, 7.6, 8.6, 9.6], s), h0 = [0, hy + hh*.8, hz + hd*.35], h1 = [0, h0[1] + hl*.85, h0[2] + hl*.5];
  B.teil('kopf', [C(...h0, ...h1, L(1.4, 1.7), .65)], (x, y, z) => sin(Math.atan2(x, z - h0[2])*1 + (y - h0[1])*1.9) > 0 ? F.horn : F.horn2, { k: 0, ton: .02 });
  /* Mähne: Regenbogenstränge den Hals hinunter */
  const M = F.maehne, ml = s <= 2 ? 3 : 7;
  for (let i = 0; i < ml; i++) {
    const a = i/(ml - 1 || 1), nl = Math.hypot(nh, nz), off = lerp(L(2.4, 2.4), bw*.62, a) + .4, y = lerp(hy + hh*.55, nb[1] + bh*.25, a) + nz/nl*off, z = lerp(hz - hd*.55, nb[2] - .5, a) - nh/nl*off;
    B.teil('kopf', [E(0, y, z, L(1.8, 2.4), L(2, 3), L(2, 2.8)), C(0, y, z, q2(i)*L(1.6, 2.8), y - L(2, 6.5), z - L(2.4, 3.8), L(1.6, 2.1), .7)], M[i % M.length], { k: 1, flaum: .45, ton: .04 });
  }
  function q2(i) { return i % 2 ? 1 : -1; }
  B.teil('kopf', [C(0, hy + hh*.75, hz - hd*.1, 0, hy + hh*.4, hz + hd*.7, L(1.4, 1.6), .7)], M[0], { k: 0, flaum: .3 });
  /* Schweif */
  const tl = L(5, 15); let e = 'huefte';
  for (let i = 0; i < 3; i++) {
    const n = 'sw' + i, z0 = -bl/2 + 1 - i*tl*.25, y0 = by + bh*.45 - i*tl*.3, z1 = z0 - tl*.25, y1 = y0 - tl*.3;
    B.bone(n, e, [0, y0, z0]); e = n;
    B.teil(n, [C(0, y0, z0, 0, y1, z1, L(1.4, 1.9) + i*.4, L(1.6, 2.2) + i*.5)], (x, y, z) => M[Math.floor((x + 9)*.55) % M.length], { k: 0, flaum: .5, ton: .04 });
  }
  fabelBeine(B, fell, bw - lr*.85, zf, zb, leg + bh*.3, leg, lr, { huf: 1, flaum, fuss: (n, a, y) => y < 2.4 ? (s >= 9 ? 0xffcc3d : F.huf) : y < 3.4 ? F.fessel : null });
  if (s === 10) for (let i = 0; i < 9; i++) { const a = -PI*.5 + i/8*PI, c = [0xff8fb4, 0xffffff, 0xffd25e][i % 3]; B.teil('kopf', [E(sin(a)*hw*.85, hy + hh*.62 + cos(a)*.4, hz - hd*.15 + cos(a)*hd*.55, 1.2, 1.1, 1.2, 2)], c, { ton: .03 }); }
  NAPF(B, hz + hd + sn + L(2.5, 3.5), L(4, 5.2), (k2, z) => { apfel(B, k2, -1.2, 2.4, z, 1.6); apfel(B, k2, 1.4, 2.2, z + .8, 1.5); });
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('kopf', 0, hy - hh*1.2, hz + hd).kontakt('kopf', 0, hy + hh, hz);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 3, spitze: [B.idx.kopf, 0, h1[1] - nb[1], h1[2] - nb[2]] });
}

/* --- Greif --- */
function bauGreif(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 2 ? .55 : 0;
  const bl = L(12, 26), bw = L(5, 7), bh = L(4.6, 6.6), leg = L(4, 10.5), lr = L(2, 2.9);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(6.6, 6.2), hh = L(6, 5.6), hd = L(5.6, 5.8), hy = by + bh*.75 + hh*.55, hz = bl/2 + hd*.3;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]).bone('kopf', 'rumpf', [0, by + bh*.55, bl/2 - 1.5]);
  const front = bl*.12, koerper = (x, y, z, h) => z > front + (y - by)*.25 ? (y < by - bh*.3 ? mix(F.kopf, F.feder, .3) : F.kopf) : y < by - bh*.45 ? F.bauch : F.fell;
  B.teil('rumpf', [E(0, by, -bl*.14, bw, bh, bl*.36, 2.4), E(0, by + bh*.12, bl*.2, bw*1.02, bh*1.04, bl*.3, 2.4)], koerper, { k: 4, ton: .05, flaum: flaum || (s >= 4 ? .3 : 0) });
  if (s >= 4) B.teil('rumpf', [E(0, by + bh*.2, bl/2 - .5, bw*.86, bh*.9, 3.2)], (x, y, z, h) => h > .7 ? mix(F.kopf, F.feder, .25) : F.kopf, { flaum: .7 });
  B.teil('kopf', [C(0, by + bh*.5, bl/2 - 1.5, 0, hy - hh*.4, hz - hd*.3, bw*.7, hw*.6)], F.kopf, { k: 2, flaum: .4 });
  const K = [E(0, hy, hz, hw, hh, hd, 2.5)];
  B.teil('kopf', K, (x, y, z, h) => z < hz - hd*.4 && h > .7 ? mix(F.kopf, F.feder, .3) : F.kopf, { k: 0, ton: .04, flaum: flaum*.6 + .1 });
  const bk = L(2.2, 5.2), sy = hy - hh*.08;
  B.teil('kopf', [C(0, sy + .4, hz + hd*.6, 0, sy - .2, hz + hd*.6 + bk*.85, L(1.9, 2.1), 1.1), C(0, sy - .2, hz + hd*.6 + bk*.85, 0, sy - bk*.55 - .6, hz + hd*.6 + bk*1.05, 1.1, .45)], (x, y, z) => z > hz + hd*.6 + bk*.75 ? mix(F.schnabel, 0x3a2a1a, .35) : F.schnabel, { k: 1, ton: .03 });
  B.bone('kiefer', 'kopf', [0, sy - 1, hz + hd*.55]);
  B.teil('kiefer', [C(0, sy - 1.4, hz + hd*.55, 0, sy - 1.8, hz + hd*.6 + bk*.55, L(1.4, 1.5), .6)], mix(F.schnabel, 0xffffff, .2), { k: 0, ton: .03 });
  dinoAugen(B, K, 0, { x: hw*.56, y: hy + hh*.2, zc: hz, ry: .4, breite: L(4.4, 3.6), iris: F.iris }, s, Object.assign({}, F, { muster: F.feder }));
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.55, ey = hy + hh*.8;
    B.bone(n, 'kopf', [ex, ey, hz - hd*.3]);
    B.teil(n, [C(ex, ey - .5, hz - hd*.3, ex + q*1.4, ey + L(1.8, 3.4), hz - hd*.3 - L(1.4, 2.6), 1.3, .3)], mix(F.kopf, F.feder, .35), { k: 0, flaum: .3 });
  }
  const tl = L(8, 20); let e = 'huefte';
  for (let i = 0; i < 4; i++) {
    const n = 'sw' + i, z0 = -bl/2 + 1.2 - tl*i/4, ty = by + bh*.3 - i*.6;
    B.bone(n, e, [0, ty, z0]); e = n;
    B.teil(n, [C(0, ty, z0, 0, ty - .6, z0 - tl/4, L(1.2, 1.4))], F.fell, { k: 0 });
    if (i === 3) B.teil(n, [E(0, ty - .6, z0 - tl/4 - .5, L(1.8, 2.6), L(1.8, 2.6), L(2.2, 3.2))], F.feder, { flaum: .5 });
  }
  fabelBeine(B, koerper, bw - lr*.72, zf, zb, leg + bh*.25, leg, lr, { flaum, fuss: (n, a, y, zz, X, Z, r) => n[0] === 'V' ? (y < leg*.55 ? (zz > Z + r*1.25 && y < 1.4 && Math.floor(a - X + 40) % 2 === 0 ? 0x3a2a2a : F.schnabel) : F.kopf) : null });
  fluegel(B, bw*.6, by + bh*.85, bl*.2, L(5, 19), L(5, 12), { feder: 1, farbe: F.flug, deck: F.kopf, spitze: F.feder });
  if (s === 10) { krone(B, 'kopf', 0, hy + hh*.95, hz, hw*.42); B.teil('rumpf', [E(0, by + bh*.2, bl/2 + 1, bw*1.06, bh*1.1, 4)], (x, y) => (Math.floor(x + 40)) % 3 === 0 ? 0xd6951f : 0xffcc3d, { schnitt: (x, y, z) => abs(z - bl/2 - 2 + (y - by)*.4) < 1.3 }); }
  NAPF(B, hz + hd + bk + L(2, 3), L(4, 5.4), (k2, z) => B.bild(k2, ['..RRRR...','.RPPPRR..','RPPWPPRKK','RPPPPRRKK','.RRRRR...'], { R: 0xb8323e, P: 0xe86a6a, W: 0xfff4e8, K: 0xfff4e8 }, [0, L(1.6, 2.4), z], { ps: L(.8, 1), tiefe: 4, rx: -.9 }));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.35).kontakt('kopf', 0, hy - hh*1.1, hz);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 4 });
}

/* --- Phönix (Zweibeiner) --- */
function bauPhoenix(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), baby = s <= 2;
  const bl = L(9, 15), bw = L(4.6, 4.6), bh = L(4.8, 5.4), leg = L(3.2, 8.5), lr = L(1, 1.2);
  const by = leg + bh*.6, hals = L(1.2, 8.5), hy = by + bh*.7 + hals + L(4.2, 3), hz = bl*.36 + hals*.5;
  const hw = L(5.4, 3.5), hh = L(5.2, 3.4), hd = L(5, 3.8);
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg, -1]).bone('rumpf', 'huefte', [0, by, -1]).bone('kopf', 'rumpf', [0, by + bh*.5, bl*.3]);
  const glut = (y, z) => { const v = clamp((y - (by - bh))/(hy + hh - by + bh)); return baby ? F.daune : mix(F.unten, F.oben, v); };
  B.teil('rumpf', [E(0, by, -.5, bw, bh, bl*.5, 2.3), E(0, by + bh*.25, bl*.22, bw*.86, bh*.86, bl*.3, 2.3)], (x, y, z, h) => !baby && y < by - bh*.2 && z > -bl*.2 ? F.bauch : glut(y, z), { k: 3, ton: .05, flaum: baby ? .6 : .15 });
  B.teil('kopf', [C(0, by + bh*.45, bl*.28, 0, hy - hh*.5, hz - hd*.25, bw*.6, L(2.6, 1.9))], (x, y, z) => glut(y, z), { k: 2, ton: .05, flaum: baby ? .5 : .1 });
  const K = [E(0, hy, hz, hw, hh, hd, 2.4)];
  B.teil('kopf', K, (x, y, z) => glut(y, z), { k: 0, ton: .05, flaum: baby ? .45 : 0 });
  const bk = L(1.6, 3.6), sy = hy - hh*.15;
  B.teil('kopf', [C(0, sy + .3, hz + hd*.7, 0, sy - bk*.3, hz + hd*.7 + bk, L(1.3, 1.2), .4)], F.schnabel, { k: 0, ton: .03 });
  B.bone('kiefer', 'kopf', [0, sy - .6, hz + hd*.6]);
  B.teil('kiefer', [C(0, sy - 1, hz + hd*.6, 0, sy - 1.2 - bk*.2, hz + hd*.6 + bk*.7, .9, .4)], mix(F.schnabel, 0x000000, .2), { k: 0 });
  B.augen(K, 0, { x: hw*.5, y: hy + hh*.12, zc: hz, ry: .5, breite: L(4, 2.8), iris: F.iris });
  const kn = proStufe([0, 1, 2, 3, 3, 4, 4, 5, 5, 5], s), kl = L(1.6, 7.5)*(B.w ? .68 : 1);
  for (let i = 0; i < kn; i++) { const a = (i - (kn - 1)/2)*.32, x = sin(a)*kl*.4, l = kl*(1 - abs(i - (kn - 1)/2)*.12); B.teil('kopf', [C(0, hy + hh*.6, hz - hd*.1, x, hy + hh*.6 + l*.7, hz - hd*.2 - l*.7, 1, .5), E(x*1.05, hy + hh*.6 + l*.72, hz - hd*.2 - l*.72, 1.1, 1.3, 1.1)], (X, Y) => s === 10 ? (Y > hy + hh*.6 + l*.5 ? 0xffe27a : 0xffcc3d) : Y > hy + hh*.6 + l*.5 ? F.kamm : F.oben, { k: .6, ton: .04 }); }
  /* Beine */
  for (const [n, q] of [['HL', -1], ['HR', 1]]) {
    const X = q*bw*.45, sy2 = by - bh*.3, knie = leg*.5;
    B.bone(n, 'huefte', [X, sy2, -1]).bone(n + '2', n, [X, knie, -1]);
    B.teil(n, [C(X, sy2, -1, X, knie, -.4, lr*2.2, lr*1.2)], baby ? F.daune : F.unten, { flaum: .3 });
    B.teil(n + '2', [C(X, knie, -.4, X, 1, -.4, lr, lr*.9), C(X, .6, -.4, X, .6, 2.2, .7), C(X, .6, -.4, X + 1.6, .6, 1.6, .6), C(X, .6, -.4, X - 1.6, .6, 1.6, .6), C(X, .6, -.4, X, .6, -2, .6)], F.bein, { k: 0 });
    B.kontakt(n + '2', X, 0, -2).kontakt(n + '2', X, 0, 2.2);
  }
  /* Schwanzfedern */
  const tl = L(3, 24); let e = 'huefte';
  for (let i = 0; i < 3; i++) {
    const n = 'sw' + i, z0 = -bl*.45 - tl*i/3, y0 = by + bh*.1 - i*tl*.05, z1 = z0 - tl/3, y1 = y0 - tl*.05;
    B.bone(n, e, [0, y0, z0]); e = n;
    const fz = s >= 4 ? 5 : 3;
    for (let j = 0; j < fz; j++) { const a = (j - (fz - 1)/2)/(fz - 1 || 1), w = (1 + i*.6)*L(1, 3.2); B.teil(n, [C(a*w*.5, y0, z0, a*w, y1 + abs(a)*i*.4, z1, L(1.1, 1.3), L(1.1, 1.3)*(i === 2 ? 1.2 : .9))], (x, y, z) => mix(F.oben, F.schweif, clamp((z0 - z)/(tl/3)*.33 + i*.33)), { k: .8, ton: .05, flaum: baby ? .4 : 0 }); }
    if (i === 2 && s >= 5) for (const q of [-1, 0, 1]) B.teil(n, [E(q*L(1, 3.5)*1.4, y1 - .2, z1 - 1.8, 1.8, .9, 2.6, 2)], q ? F.schweif : F.kamm, { k: 0, ton: .04 });
  }
  fluegel(B, bw*.72, by + bh*.55, bl*.25, L(3.5, 15), L(4.5, 11), { feder: 1, farbe: baby ? F.daune : F.oben, deck: baby ? F.daune : mix(F.oben, F.kamm, .3), spitze: baby ? mix(F.daune, F.oben, .4) : F.schweif, dick: 1.2 });
  if (s === 1) B.teil('rumpf', [E(0, by - bh*.3, -.5, bw*1.18, bh*.9, bl*.56, 2.3)], (x, y, z, h) => h > .85 ? 0x9a8f96 : 0x5a4f58, { dick: .7, ton: .02, schnitt: (x, y, z) => y < by - bh*.35 + (Math.floor(Math.atan2(x, z)*3 + 20) % 2 ? 1.2 : 0) && y > leg*.4 });
  NAPF(B, hz + hd + bk + L(2, 3), L(3.6, 4.6), (k2, z) => { for (const [x, zz] of [[-1, 0], [1.2, .6], [0, -1.2], [.2, 1.3]]) B.teil(k2, [E(x, 2, z + zz, 1.1, 1, 1.1)], (X, Y) => Y > 2.3 ? 0xffd25e : 0xe8902a, { ton: .05 }); });
  B.kontakt('rumpf', 0, by - bh, 0).kontakt('kopf', 0, hy - hh*1.4, hz + hd*.5);
  Object.assign(B.R, { art: 'zwei', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, kopfH: hy + hh, schwanz: 3, rex: false });
}

/* --- Neunschwanz-Fuchs --- */
function bauKitsune(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 2 ? .55 : .15;
  const bl = L(10, 20), bw = L(4, 5), bh = L(3.8, 4.8), leg = L(3.4, 9), lr = L(1.5, 1.9);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(6.4, 5.6), hh = L(5.4, 4.6), hd = L(5, 5), hy = by + bh*.6 + hh*.7, hz = bl/2 + hd*.3;
  B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]).bone('kopf', 'rumpf', [0, by + bh*.55, bl/2 - 1.5]);
  const fell = (x, y, z, h) => y < by - bh*.35 || (z > bl*.3 && y < by + bh*.2 && abs(x) < bw*.55) ? F.weiss : F.fell;
  B.teil('rumpf', [E(0, by, -bl*.12, bw, bh, bl*.36, 2.4), E(0, by + bh*.08, bl*.2, bw*.95, bh, bl*.3, 2.4)], fell, { k: 4, ton: .05, flaum });
  B.teil('kopf', [C(0, by + bh*.5, bl/2 - 1.5, 0, hy - hh*.4, hz - hd*.3, bw*.6, hw*.55)], (x, y, z) => z > bl/2 && y < hy - hh*.5 ? F.weiss : F.fell, { k: 2, flaum });
  const sn = L(2.6, 5.6), K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy - hh*.38, hz + hd*.5 + sn*.5, hw*.36, hh*.36, sn*.6 + 1.4, 2.3)];
  for (const q of [-1, 1]) K.push(E(q*hw*.6, hy - hh*.42, hz + hd*.15, hw*.45, hh*.48, hd*.62));
  B.teil('kopf', K, (x, y, z) => { const u = abs(x)/hw, v = (y - hy)/hh; if (v < -.22 || (u > .55 && v < .05)) return F.weiss; if (s >= 5 && v > .2 && v < .4 && u > .2 && u < .55 && z > hz) return F.zeichen; return F.fell; }, { k: 2.2, ton: .04, flaum: flaum*.5 });
  B.augen(K, 2.2, { x: hw*.42, y: hy + hh*.1, zc: hz, ry: .2, breite: L(4.6, 3.6), iris: F.iris });
  B.mund(K, 2.2, { y: hy - hh*.48, zc: hz + sn*.2, ps: L(.62, .62), nase: 0x2a1f24 });
  if (s >= 8) B.bild('kopf', ['.R.','RYR','.R.'], { R: F.zeichen, Y: 0xffe27a }, B.flaeche(K, 2.2, 0, hy + hh*.55, hz, 0), { ps: .9, tiefe: 2 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.52, ey = hy + hh*.7, eh = L(4.6, 6.4);
    B.bone(n, 'kopf', [ex, ey, hz - hd*.1]);
    B.teil(n, [C(ex, ey - .6, hz - hd*.1, ex + q*1.4, ey + eh, hz - hd*.25, L(2.6, 2.4), .35)], (x, y, z) => y > ey + eh*.62 ? F.dunkel : z > hz - hd*.1 + .2 && abs(x - ex - q*.4) < 1.1 ? F.ohr : F.fell, { k: 0 });
  }
  /* Schwänze: einer pro Stufe ab Stufe 2, neun als Legende */
  const n = proStufe([1, 1, 2, 3, 4, 5, 6, 7, 8, 9], s), tl = L(7, 17), tr = L(1.9, 2.5)*(n > 5 ? .82 : 1), base = [0, by + bh*.25, -bl/2 + 1.4];
  for (let i = 0; i < n; i++) {
    const a = n === 1 ? 0 : lerp(-1, 1, i/(n - 1))*min(1.45, .28*n), e = .35 + (1 - abs(a)/1.45)*.55, d = [sin(a)*cos(e), sin(e), -cos(a)*cos(e)];
    const p1 = base.map((v, k) => v + d[k]*tl*.55), p2 = [p1[0] + d[0]*tl*.35, p1[1] + tl*.42, p1[2] + d[2]*tl*.2];
    B.bone('sw' + i, 'huefte', base);
    B.teil('sw' + i, [C(...base, ...p1, tr*.75, tr*1.15), C(...p1, ...p2, tr*1.15, tr*.55)], (x, y, z) => y > p1[1] + tl*.26 ? F.spitze : F.fell, { k: 1.5, flaum: .55, ton: .05 });
  }
  fabelBeine(B, fell, bw - lr*.7, zf, zb, leg + bh*.25, leg, lr, { flaum: flaum*.6, fuss: (nm, a, y) => y < leg*.42 ? F.dunkel : null });
  if (s >= 7) B.teil('kopf', [E(0, by + bh*.75, bl/2 - .6, bw*.78, 1.3, bh*.62, 2)], F.zeichen, { k: 0, schnitt: (x, y, z) => z > bl/2 - 2 });
  if (s === 10) { B.teil('kopf', [E(0, by + bh*.15, bl/2 + bh*.45, 1.6, 1.8, 1.6, 2.2)], (x, y) => y < by + bh*.05 ? 0xd6951f : 0xffcc3d, { ton: .03 }); B.bild('kopf', ['.WW.','WBBW','.WW.'], { W: 0xffffff, B: 0x7fd8ff }, [0, hy + hh*.95, hz - hd*.4], { ps: 1, tiefe: 2 }); }
  NAPF(B, hz + hd + sn + L(2, 3), L(3.8, 5), (k2, z) => { for (const [x, zz] of [[-1, -.4], [1.1, .4]]) { B.teil(k2, [E(x, 2.3, z + zz, 1.5, 1.5, 1.5)], 0xffffff, { ton: .03 }); B.teil(k2, [E(x, 1.7, z + zz + 1.2, 1.4, .8, .4, 2)], 0x2a3a2a, { k: 0 }); } });
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.35).kontakt('kopf', 0, hy - hh*1.1, hz);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: n });
}

/* --- Bewegungen: Flügel und Spezialaktionen --- */
const fluegelPose = (P, hub, zurueck) => { for (const q of [-1, 1]) P.r(q < 0 ? 'fluL' : 'fluR', 0, q*zurueck, q*hub); };
function fabelExtra(art, name, P, T, c, R) {
  if (P.mund) P.r('kiefer', P.mund === 2 ? .6 : .3);
  if (art === 'phoenix' && c.t > .4 && name !== 'schlafen' && c.takt(1.6)) c.ereignis('feuer', 'sw2', 1);
  if (!R.fluegel || name === 'spezial') return;
  const vogel = art === 'phoenix', atem = sin(T*1.4)*.04;
  if (name === 'springen' || name === 'freuen') fluegelPose(P, .35 + sin(T*14)*.75, .25);
  else if (name === 'rennen') fluegelPose(P, (vogel ? 0 : .55) + sin(T*7)*.3, .4);
  else if (name === 'schlafen') fluegelPose(P, vogel ? -1.2 : -.15, vogel ? 1.05 : 1.2);
  else if (vogel) fluegelPose(P, -1.15 + atem, 1.0 - atem);
  else fluegelPose(P, .95 + atem, .8);
}
function fabelSpezial(art, P, T, c, R) {
  if (art === 'drache') { // Feuer speien
    const u = (T % 4)/4, hol = puls(u, .02, .2, .26, .34), spei = puls(u, .3, .38, .78, .9);
    atmen(P, T, R, 1 + hol*3); P.r('rumpf', -hol*.12 + spei*.06); P.r('kopf', -hol*.4 + spei*.22, sin(T*3)*spei*.12); P.r('kiefer', spei*.7 + hol*.1);
    for (const n of ['VL', 'VR']) { P.r(n, -spei*.2); P.r(n + '2', spei*.35); }
    fluegelPose(P, .85 + hol*.45 - spei*.35 + spei*sin(T*8)*.08, .55 - hol*.3);
    schwanz(P, T, R, { tempo: 3 + spei*6, weite: .14 + spei*.12, heben: hol*.2 }); P.auge = hol > .5 ? 1 : 0;
    if (spei > .5 && c.takt(28)) c.ereignis('feuer', 'spitze', 2); if (c.einmal(u > .32, 'f')) c.ereignis('staub', 'huefte', 4); return;
  }
  if (art === 'einhorn') { // Aufbäumen mit Regenbogen
    const u = (T % 3.6)/3.6, w = puls(u, .04, .22, .62, .82), pad = sin(T*9)*w;
    P.r('huefte', -w*.72); P.r('HL', w*.62); P.r('HR', w*.62); P.r('HL2', w*.15); P.r('HR2', w*.15);
    P.r('VL', -w*1.1 + pad*.35); P.r('VR', -w*1.1 - pad*.35); P.r('VL2', w*1.5); P.r('VR2', w*1.5);
    P.r('kopf', w*.35, 0, sin(T*4)*w*.08); schwanz(P, T, R, { tempo: 5, weite: .25, heben: w*.5 });
    P.mund = w > .5 ? 1 : 0; P.auge = w > .7 ? 2 : 0;
    if (w > .6 && c.takt(16)) c.ereignis('regenbogen', 'spitze', 2); if (c.einmal(u > .8, 'l')) c.ereignis('staub', 'huefte', 6); return;
  }
  if (art === 'kitsune') { // Fuchsfeuer
    VB.sitzen(P, T, c, R); const w = .5 + sin(T*1.3)*.5;
    for (let i = 0; i < R.schwanz; i++) P.r('sw' + i, -.25*w, sin(T*2.4 - i*.7)*.28, 0);
    P.r('kopf', -.15, 0, sin(T*1.5)*.08); P.auge = 2; P.mund = 0;
    if (c.takt(7)) c.ereignis('geist', 'sw' + Math.floor((T*7) % R.schwanz), 1); if (c.takt(1.2)) c.ereignis('geist', 'kopf', 1); return;
  }
  // Greif und Phönix: abheben und schweben
  const u = (T % 4.4)/4.4, hoch = puls(u, .06, .3, .72, .94), fl = sin(T*(art === 'phoenix' ? 9 : 7.5)), vogel = R.art === 'zwei';
  P.luft = hoch*R.leg*(vogel ? 1.2 : .9) + hoch*fl*R.leg*.08;
  fluegelPose(P, lerp(vogel ? -1.15 : .9, .25, gl(u, 0, .08)*(1 - gl(u, .9, 1))) + fl*.85*hoch + (1 - hoch)*gl(u, 0, .08)*(1 - gl(u, .9, 1))*.3*sin(T*7), lerp(vogel ? 1 : .8, .15, gl(u, 0, .08)*(1 - gl(u, .9, 1))));
  P.r('rumpf', -hoch*.12); P.r('kopf', hoch*.08 - (u < .1 ? .2 : 0));
  if (vogel) for (const n of ['HL', 'HR']) { P.r(n, hoch*.7); P.r(n + '2', hoch*.6); }
  else { for (const n of ['VL', 'VR']) { P.r(n, -hoch*.7); P.r(n + '2', hoch*1.1); } for (const n of ['HL', 'HR']) { P.r(n, hoch*.6); P.r(n + '2', hoch*.3); } }
  schwanz(P, T, R, { tempo: 4, weite: .15, heben: vogel ? hoch*.1 : -hoch*.3 }); P.mund = u > .12 && u < .24 ? 1 : 0; P.auge = hoch > .5 ? 2 : 0;
  if (c.einmal(u > .07, 'ab') || c.einmal(u > .92, 'land')) c.ereignis('staub', 'huefte', 8);
  if (art === 'phoenix' && hoch > .3 && c.takt(18)) c.ereignis('feuer', 'rumpf', 1);
  if (art === 'greif' && u > .12 && u < .24 && c.takt(5)) c.ereignis('ruf', 'kopf', 1);
}

const fabelFell = (name, selten, o) => Object.assign({ name, selten }, o);
Object.assign(ARTEN, {
  drache: { name: 'Drache', bau: bauDrache, hoehe: 2.8, biom: 'vulkan', futter: 'Feuerbeeren', spezial: 'Feuer speien', besucher: 55, kosten: 15000, frisst: 50,
    felle: [fabelFell('Rubinrot', 'Normal', { fell: 0xd2443a, haut: 0xd2443a, bauch: 0xffd88a, muster: 0x8a2230, kamm: 0xffb23e, flug: 0xffa45a, iris: 0xffd23e, horn: 0xfdf3dc, kralle: 0xfdf3dc }),
      fabelFell('Smaragd', 'Selten', { fell: 0x3fae6a, haut: 0x3fae6a, bauch: 0xf3e6a6, muster: 0x1f6e48, kamm: 0xffd25e, flug: 0x8fe0a0, iris: 0xff9a2e, horn: 0xfff2d0, kralle: 0xfff2d0 }),
      fabelFell('Sternenschwarz', 'Episch', { fell: 0x3a3456, haut: 0x3a3456, bauch: 0xb9a6ff, muster: 0x1c1830, kamm: 0xffcc3d, flug: 0x7a5cd0, iris: 0x7ff0e0, horn: 0xffe9a8, kralle: 0xffe9a8 })],
    stufen: ['Eierschale auf dem Rücken, Stummelflügel','Erste Hornknubbel','Rückenzacken sprießen','Flügel werden größer','Schwanzspitze wie ein Pfeil','Langer Hals','Hörner biegen nach hinten','Mächtige Schwingen','Riesiger Drache mit Reißzähnen','Goldene Krone und Goldhörner'] },
  einhorn: { name: 'Einhorn', bau: bauEinhorn, hoehe: 2.5, biom: 'zauber', futter: 'Äpfel', spezial: 'Regenbogen', besucher: 48, kosten: 11000, frisst: 30,
    felle: [fabelFell('Schneeweiß', 'Normal', { fell: 0xfaf6ff, bauch: 0xe6dcf4, maul: 0xf8dfe8, nase: 0xf2a0b8, iris: 0x8a5cd0, horn: 0xffe27a, horn2: 0xfff8e0, huf: 0xd8b0e0, fessel: 0xf1e4ff, maehne: [0xff8fb4, 0xffc06a, 0xfff07a, 0x8fe0a0, 0x7fc8ff, 0xb9a0ff] }),
      fabelFell('Rosenrot', 'Selten', { fell: 0xffc4d8, bauch: 0xffe6ee, maul: 0xffe0ea, nase: 0xe8708e, iris: 0x2fa8a0, horn: 0xffffff, horn2: 0xffb3d0, huf: 0xc76a8e, fessel: 0xfff0f4, maehne: [0xffffff, 0xd88cff, 0x9fd8ff, 0xffffff, 0xff8fb4] }),
      fabelFell('Nachtstern', 'Episch', { fell: 0x2e3a7a, bauch: 0x4a5aa8, maul: 0x5a68b8, nase: 0x9fb4ff, iris: 0xffd25e, horn: 0xffcc3d, horn2: 0xfff2b0, huf: 0xc0c8ff, fessel: 0x3e4c96, sterne: 1, maehne: [0xd9e2ff, 0x9fb4ff, 0xffffff, 0x7fe0ff] })],
    stufen: ['Wackeliges Fohlen mit Hornknubbel','Mähne wird bunt','Horn wächst','Lange Fohlenbeine','Mähne fällt in Strähnen','Horn glänzt spiralig','Schlanker Pferdekopf','Langer Regenbogenschweif','Goldene Hufe','Blütenkranz und funkelndes Horn'] },
  greif: { name: 'Greif', bau: bauGreif, hoehe: 2.6, biom: 'savanne', futter: 'Fleisch', spezial: 'Abheben', besucher: 50, kosten: 13000, frisst: 40,
    felle: [fabelFell('Goldgreif', 'Normal', { fell: 0xdba253, bauch: 0xf4dca4, kopf: 0xfbf7ee, feder: 0x8a5a32, flug: 0xc98a48, schnabel: 0xffc03a, iris: 0xffb21e }),
      fabelFell('Sturmgrau', 'Selten', { fell: 0x8f97a6, bauch: 0xd6dbe4, kopf: 0xeef1f6, feder: 0x3a4256, flug: 0x6a7488, schnabel: 0xf2c94c, iris: 0x58b6e8 }),
      fabelFell('Himmelsblau', 'Episch', { fell: 0x4a8fd8, bauch: 0xbfe0ff, kopf: 0xffffff, feder: 0x1f3f8a, flug: 0x7fc4ff, schnabel: 0xffd25e, iris: 0xffcc3d })],
    stufen: ['Flaumiges Küken mit Löwentatzen','Schnabel wird krumm','Federohren sprießen','Brustgefieder','Flügel tragen schon','Kräftige Löwenhinterbeine','Adlerkrallen vorn','Schwanzquaste','Mächtige Schwingen','Goldkrone und Brustpanzer'] },
  phoenix: { name: 'Phönix', bau: bauPhoenix, hoehe: 2.1, biom: 'wueste', futter: 'Glutkörner', spezial: 'Flammenflug', besucher: 46, kosten: 12000, frisst: 14,
    felle: [fabelFell('Glut', 'Normal', { fell: 0xff7a2e, unten: 0xd9342a, oben: 0xffb23e, bauch: 0xffe08a, kamm: 0xfff07a, schweif: 0xc22a4a, daune: 0xffc08a, schnabel: 0xffe27a, bein: 0x8a3a2a, iris: 0xffffff, ring: 0x6a1a10 }),
      fabelFell('Blaue Flamme', 'Selten', { fell: 0x3f8fff, unten: 0x2a4ad0, oben: 0x7fd8ff, bauch: 0xd9f4ff, kamm: 0xffffff, schweif: 0x6a3ad0, daune: 0xa8d8ff, schnabel: 0xffe9a8, bein: 0x2a3a8a, iris: 0xffffff, ring: 0x0e1a5a }),
      fabelFell('Seelenfeuer', 'Episch', { fell: 0xc04ad8, unten: 0x6a2ab0, oben: 0xff7ad0, bauch: 0xffd6f4, kamm: 0x8ff0e0, schweif: 0x3a1a8a, daune: 0xe0b0f0, schnabel: 0xffcc3d, bein: 0x4a1a6a, iris: 0xffffff, ring: 0x2a0a3a })],
    stufen: ['Küken in der Aschenschale','Flaumiges Glutküken','Erste Federkrone','Federn färben sich','Schweiffedern mit Augen','Langer Hals','Funken fallen vom Schweif','Prächtige Federkrone','Lodernder Schweif','Goldene Flammenkrone'] },
  kitsune: { name: 'Neunschwanz', bau: bauKitsune, hoehe: 1.6, biom: 'bambus', futter: 'Reisbällchen', spezial: 'Fuchsfeuer', besucher: 42, kosten: 9000, frisst: 8,
    felle: [fabelFell('Feuerfuchs', 'Normal', { fell: 0xf08a3a, weiss: 0xfff6ea, dunkel: 0x3a2420, spitze: 0xfffaf0, ohr: 0xffd2b8, zeichen: 0xd2304a, iris: 0xffc03a }),
      fabelFell('Schneefuchs', 'Selten', { fell: 0xf6f4f8, weiss: 0xffffff, dunkel: 0xc9cfe0, spitze: 0xffd6e4, ohr: 0xffd6e4, zeichen: 0xe2405a, iris: 0xe2405a }),
      fabelFell('Geisterfuchs', 'Episch', { fell: 0x3a3a56, weiss: 0xc9e4ff, dunkel: 0x1a1a2a, spitze: 0x7fd8ff, ohr: 0x8fb4ff, zeichen: 0x7fd8ff, iris: 0x7fe8ff })],
    stufen: ['Flauschiges Fuchsbaby','Große Spitzohren','Zweiter Schwanz','Dritter Schwanz','Rote Zeichnung im Gesicht','Fünf Schwänze, schlanke Pfoten','Rotes Halsband','Juwel auf der Stirn','Acht Schwänze','Neun Schwänze und goldenes Glöckchen'] },
});

/* =====================================================================
   ZWEITE LIEFERUNG: Löwe, Giraffe, Zebra, Eisbär, Gorilla, Ankylosaurus, Spinosaurus
   ===================================================================== */
/* Fleckennetz (Giraffe): kleiner Wert = Fuge zwischen zwei Flecken */
function flecken(x, y, z, g) {
  x /= g; y /= g; z /= g; const X = Math.floor(x), Y = Math.floor(y), Z = Math.floor(z); let a = 9, b = 9;
  for (let i = -1; i < 2; i++) for (let j = -1; j < 2; j++) for (let k = -1; k < 2; k++) {
    const p = X + i, q = Y + j, r = Z + k, d = Math.hypot(p + .5 + (hash(p, q, r) - .5)*.8 - x, q + .5 + (hash(p + 9, q, r) - .5)*.8 - y, r + .5 + (hash(p, q + 9, r) - .5)*.8 - z);
    if (d < a) { b = a; a = d; } else if (d < b) b = d;
  }
  return b - a;
}
const grundBones = (B, leg, bh, zb) => B.bone('wurzel', null, [0,0,0]).bone('huefte', 'wurzel', [0, leg + bh*.2, zb]).bone('rumpf', 'huefte', [0, leg + bh*.5, zb]);
const steak = (B, r = 1) => (k2, z) => B.bild(k2, ['..RRRR...','.RPPPRR..','RPPWPPRKK','RPPPPRRKK','.RRRRR...'], { R: 0xb8323e, P: 0xe86a6a, W: 0xfff4e8, K: 0xfff4e8 }, [0, 2.4*r, z], { ps: r, tiefe: 4, rx: -.9 });
const pfote = (hell, r2) => (n, a, y, zz, X, z, r) => zz > z + r*1.35 && y < 1 && abs(a - X) % 1.9 > 1.1 ? mix(hell, 0x000000, .28) : y < r2 ? hell : null;

/* --- Löwe --- */
function bauLoewe(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 2 ? .55 : s === 3 ? .3 : 0;
  const bl = L(12.5, 28), bw = L(5, 7.4), bh = L(4.7, 6.8), leg = L(4.6, 11.5), lr = L(2.2, 3.2);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(7.4, 9.4), hh = L(6.3, 8.3), hd = L(5.6, 7.6), hy = by + bh*.66 + hh*.72, hz = bl/2 + hd*.34;
  grundBones(B, leg, bh, zb).bone('kopf', 'rumpf', [0, by + bh*.55, bl/2 - 1.5]);
  const tupf = proStufe([.5,.4,.25,.1,0,0,0,0,0,0], s), fell = (x, y, z) => tupf && rausch(x*.8, y*.8, z*.8) > .68 ? mix(F.fell, F.dunkel, tupf) : y > leg*.9 && y < by - bh*.42 && abs(x) < bw*.8 ? F.hell : F.fell;
  B.teil('rumpf', [R(0, by - .2, -bl*.2, bw*.9, bh*.92, bl*.31, bh*.85), R(0, by + .5, bl*.2, bw, bh*1.04, bl*.31, bh*.85)], fell, { k: 4, flaum });
  const K = [E(0, hy, hz, hw, hh, hd, 2.7), E(-hw*.5, hy - hh*.36, hz + hd*.1, hw*.5, hh*.52, hd*.72), E(hw*.5, hy - hh*.36, hz + hd*.1, hw*.5, hh*.52, hd*.72)];
  const KM = [...K, E(0, hy - hh*.36, hz + hd*.86, hw*.45, hh*.38, hd*.52, 2.3)];
  B.teil('kopf', KM, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh;
    if (z > hz + hd*.15) {
      if (u < .46 && v < -.16) return F.hell;
      if (Math.hypot((u - .42)/.19, (v - .5)/.14) < 1) return F.hell;
      if (s > 5 && u < .09 && v > .1) return mix(F.fell, F.dunkel, .35);
    }
    return v < -.62 ? F.hell : F.fell;
  }, { k: 2.4, flaum: flaum*.6 });
  /* Mähne wächst ab Stufe 4 */
  const mg = B.w ? 0 : proStufe([0,0,0,.16,.28,.4,.54,.68,.8,.88], s); // Löwinnen tragen keine
  if (mg) {
    const zm = hz - hd*.42, ry = hh*(1 + mg), rx = hw*(1 + mg*.92), my = hy - hh*.06;
    const farbe = (x, y, z, h) => { const d = Math.hypot(x/rx, (y - my)/ry), w = d + (rausch(Math.atan2(x, y - my)*5, d*3, 2) - .5)*.3; return w > .84 ? F.maehne2 : w > .62 ? mix(F.maehne, F.maehne2, .45) : F.maehne; };
    B.teil('kopf', [E(0, my, zm, rx, ry, L(2.4, 4.4) + mg*2, 2.2), E(0, my - ry*.12, zm - mg*5, rx*.84, ry*.84, 2.4 + mg*5, 2.1)], farbe, { flaum: .7 + mg*.5, ton: .07 });
    for (let i = 0; i < 14; i++) { const a = i/14*TAU + .2, c = cos(a), q = sin(a); B.teil('kopf', [C(q*rx*.8, my + c*ry*.8, zm + .6, q*rx*1.06, my + c*ry*1.06 - 1, zm - 1.2, 1.5 + mg*1.4, .6)], i % 2 ? F.maehne2 : mix(F.maehne, F.maehne2, .6), { flaum: .35, ton: .07 }); }
    if (s >= 7) B.teil('rumpf', [E(0, by + bh*.2, bl/2 - 1.5, bw*1.02, bh*1.22, 3.4 + (s - 7)*.6), E(0, by - bh*.75, bl*.3, bw*.45, bh*.5, bl*.16)], (x, y) => y < by - bh*.4 ? F.maehne2 : mix(F.maehne, F.maehne2, .5), { flaum: .9, ton: .07, k: 2 });
  }
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.68, ey = hy + hh*.84, er = L(2.7, 2.9), ez = hz + hd*(mg > .3 ? .12 : -.15);
    B.bone(n, 'kopf', [ex, ey - 1, ez]);
    B.teil(n, [E(ex, ey + er*.35, ez, er, er, 1.5)], (x, y, z) => z > ez && Math.hypot(x - ex, y - ey - er*.2) < er*.6 ? F.hell : z < ez ? F.dunkel : F.fell, { k: 0 });
  }
  B.augen(KM, 2.4, { x: hw*.42, y: hy + hh*.1, zc: hz, ry: .1, breite: L(4.3, 4.4), iris: F.iris });
  B.mund(KM, 2.4, { y: hy - hh*.42, zc: hz, ps: L(.74, .95), nase: F.nase, zahn: s >= 5 });
  fabelBeine(B, fell, bw - lr*.72, zf, zb, leg + bh*.25, leg, lr, { flaum: flaum*.5, fuss: pfote(F.hell, leg*.16) });
  const tl = L(8, 23), seg = 4; let e = 'huefte';
  for (let i = 0; i < seg; i++) {
    const z0 = -bl/2 + 1.2 - tl*i/seg, z1 = z0 - tl/seg, n = 'sw' + i, ty = by + bh*.35; B.bone(n, e, [0, ty, z0]); e = n;
    B.teil(n, [C(0, ty, z0, 0, ty, z1, L(1.2, 1.35))], F.fell, { k: 0 });
    if (i === 3) B.teil(n, [E(0, ty, z1 - .6, L(1.5, 2.8), L(1.5, 2.8), L(1.8, 3.8))], F.maehne2, { flaum: .6, ton: .07 });
  }
  if (s === 10) krone(B, 'kopf', 0, hy + hh*(B.w ? 1.05 : 1.98), hz - hd*.3, hw*.52, 0x2fa8e0);
  NAPF(B, hz + hd*1.6 + L(2, 3), L(4, 6), steak(B, L(.8, 1.1)));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('huefte', 0, by - bh*.75, -bl/2 + 1).kontakt('kopf', 0, hy - hh*1.05, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh*(1 + mg*.6), breit: hw*(1 + mg*.92)*.92, schwanz: seg });
}

/* --- Giraffe --- */
function bauGiraffe(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t);
  const bl = L(10, 19), bw = L(4.2, 5.8), bh = L(4.4, 6.2), leg = L(8, 19), lr = L(1.6, 2.1);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4, g = L(4.2, 7);
  const fell = (x, y, z) => { // große Flecken, Beine unten hell
    if (y < leg*.34) return F.hell; if (y < by - bh*.62 && y > leg*.9) return F.hell;
    return flecken(x*.3 + (x > 0 ? 40 : 0), y, z, y < leg ? g*.66 : g) < .15 ? F.hell : F.fleck;
  };
  grundBones(B, leg, bh, zb);
  B.teil('rumpf', [E(0, by - bh*.06, -bl*.16, bw*.94, bh*.92, bl*.36, 2.4), E(0, by + bh*.22, bl*.18, bw, bh*1.06, bl*.33, 2.4)], fell, { k: 4, ton: .04 });
  const n = 4, nl = proStufe([8,10,12,14.5,17,20,23,26,29,30], s), y0 = by + bh*.7, z0 = bl/2 - 2.6, dy = nl*.93, dz = nl*.36, r0 = bw*.62, r1 = L(1.9, 2.3); let e = 'rumpf';
  for (let i = 0; i < n; i++) {
    const a = i/n, b = (i + 1)/n, nm = 'hals' + i, ya = y0 + dy*a, za = z0 + dz*a, yb = y0 + dy*b, zc = z0 + dz*b, ra = lerp(r0, r1, sqrt(a)), rb = lerp(r0, r1, sqrt(b));
    B.bone(nm, e, [0, ya, za]); e = nm;
    B.teil(nm, [C(0, ya, za, 0, yb, zc, ra, rb)], (x, y, z) => flecken(x*.4 + (x > 0 ? 40 : 0), y, z, g*.72) < .15 ? F.hell : F.fleck, { ton: .04 });
    B.teil(nm, [C(0, ya + .4, za - ra - .1, 0, yb, zc - rb - .1, 1.05, 1)], F.maehne, { flaum: .35, ton: .06 }); // Stehmähne
  }
  const hw = L(5, 4.4), hh = L(4.6, 4.2), hd = L(4.6, 4.8), hy = y0 + dy + hh*.4, hz = z0 + dz + hd*.35, sn = L(3, 5.6);
  B.bone('kopf', e, [0, y0 + dy, z0 + dz]);
  const K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy - hh*.42, hz + hd*.5 + sn*.5, hw*.6, hh*.48, sn*.72 + 1, 2.5)];
  B.teil('kopf', K, (x, y, z) => z > hz + hd*.45 + sn*.62 ? F.maul : z < hz + hd*.2 && y < hy + hh*.5 && flecken(x, y, z, 3) > .2 ? F.fleck : F.hell, { k: 2.2, ton: .04 });
  for (const q of [-1, 1]) {
    const m = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.8, ey = hy + hh*.42, ez = hz - hd*.35, el = L(3.2, 4.4);
    B.bone(m, 'kopf', [ex, ey, ez]);
    B.teil(m, [C(ex, ey, ez, ex + q*el*.9, ey + el*.28, ez, 1.45, .6)], (x, y, z) => z > ez + .2 ? 0xf6c0b0 : F.hell, { k: 0 });
    const hl = L(1.6, 4.2), ox = q*hw*.36; // Hornzapfen mit Puschel
    B.teil('kopf', [C(ox, hy + hh*.75, hz - hd*.25, ox*1.15, hy + hh*.8 + hl, hz - hd*.4, .95, .85)], F.fleck, { k: 0 });
    B.teil('kopf', [E(ox*1.15, hy + hh*.8 + hl + .5, hz - hd*.4, 1.35, 1.2, 1.35, 2)], s === 10 ? 0xffcc3d : F.puschel, { k: 0 });
  }
  B.augen(K, 2.2, { x: hw*.56, y: hy + hh*.14, zc: hz, ry: .48, breite: L(4.2, 3.7), iris: F.iris });
  B.mund(K, 2.2, { y: hy - hh*.62, zc: hz, ps: L(.6, .66), nase: mix(F.maul, 0x3a2420, .55) });
  fabelBeine(B, fell, bw - lr*.8, zf, zb, leg + bh*.35, leg, lr, { huf: 1, vorn: 1.06, fuss: (m, a, y) => y < 2.2 ? F.huf : null });
  for (const x of [-1, 1]) for (const m of [['VL2','VR2'],['HL2','HR2']]) { const nm = m[x < 0 ? 0 : 1], p = B.knochen[B.idx[nm]].pos; B.teil(nm, [E(p[0], p[1], p[2], lr*1.18, lr*1.15, lr*1.18)], F.hell, { ton: .04 }); } // Knie
  const tl = L(5, 13); e = 'huefte';
  for (let i = 0; i < 3; i++) { const ya = by + bh*.45 - tl*i/3, nm = 'sw' + i; B.bone(nm, e, [0, ya, -bl/2 + .4 - i*.5]); e = nm; B.teil(nm, [C(0, ya, -bl/2 + .4 - i*.5, 0, ya - tl/3, -bl/2 - .1 - i*.5, .8, i === 2 ? 1.5 : .75)], i === 2 ? F.puschel : F.hell, { k: 0, flaum: i === 2 ? .5 : 0 }); }
  if (s === 10) for (let i = 0; i < 12; i++) { const a = i/12*TAU, r = lerp(r0, r1, .5) + .9; B.teil('hals1', [E(cos(a)*r, y0 + dy*.4 + sin(a)*-.9, z0 + dz*.4 + sin(a)*r, 1.45, 1.2, 1.45, 2)], [0xff8fb4, 0xffffff, 0xffd25e, 0x8fd8ff][i % 4], { ton: .03 }); }
  const laub = (x, y, z, h) => h > .5 ? 0x6cbb48 : 0x4e8f36;
  NAPF(B, z0 + dz + L(5, 8), L(3.6, 5), (k2, z) => B.teil(k2, [E(0, 2.2, z, 2.6, 2, 2.6)], laub, { flaum: .9 }));
  B.bone('hand', 'kopf', [0, hy - hh*.6, hz + hd + sn]); B.teil('hand', [E(0, hy - hh*.75, hz + hd*.6 + sn*1.25, 2.4, 1.2, 1.5)], laub, { flaum: .8 });
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.25);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 3, hals: n });
}

/* --- Zebra --- */
function bauZebra(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 2 ? .5 : 0;
  const bl = L(11, 22), bw = L(4.6, 6.4), bh = L(4.5, 6.4), leg = L(6.6, 12.5), lr = L(1.8, 2.3);
  const by = leg + bh*.7, zb = -bl/2 + lr + .8, zf = bl/2 - lr - .6, streif = mix(F.streif, F.braun, proStufe([.75,.6,.4,.2,0,0,0,0,0,0], s));
  const nb = [0, by + bh*.35, bl/2 - 2], nh = L(3.4, 7), nz = L(1.4, 4);
  const hw = L(5.4, 5), hh = L(5.2, 4.9), hd = L(4.8, 4.9), hy = nb[1] + nh + hh*.35, hz = nb[2] + nz + hd*.2;
  grundBones(B, leg, bh, zb).bone('kopf', 'rumpf', nb);
  const fell = (x, y, z) => {
    if (y < leg*1.02) return sin(y*1.75 + rausch(x, 2, z)*1.2) > .05 ? streif : F.fell;           // Beine: Ringe
    if (y < by - bh*.62) return F.fell;                                                         // Bauch
    const w = z < -bl*.18 ? z*.8 + (y - by)*.75 : z*1.18 + abs(x)*.12;                             // hinten schräg
    return sin(w*L(1.75, 1.12) + rausch(x*.22, y*.22, z*.1)*2.4) > .02 ? streif : F.fell;
  };
  B.teil('rumpf', [E(0, by, -bl*.14, bw, bh, bl*.35, 2.4), E(0, by + bh*.05, bl*.18, bw*.95, bh*.98, bl*.32, 2.4)], fell, { k: 4, ton: .03, flaum });
  B.teil('kopf', [C(nb[0], nb[1], nb[2], 0, hy - hh*.3, hz - hd*.4, bw*.7, L(2.9, 3))], (x, y, z) => sin((y*.8 + z*.55)*1.5) > .05 ? streif : F.fell, { k: 2, ton: .03, flaum });
  const sn = L(.8, 1.3)*hd, K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy - hh*.5, hz + hd*.55 + sn*.5, hw*.62, hh*.52, sn*.8 + 1, 2.4)];
  B.teil('kopf', K, (x, y, z) => {
    if (z > hz + hd*.5 + sn*.86) return F.maul;
    const u = abs(x)/hw, v = (y - hy)/hh;
    if (z > hz + hd*.35 && v > -.2) return u < .42 && sin(u*hw*2.9 + .9) > .1 ? streif : F.fell;     // Stirnstreifen längs
    return sin((z*.5 - y)*1.5 + u) > .15 ? streif : F.fell;
  }, { k: 2.5, ton: .03, flaum: flaum*.6 });
  B.augen(K, 2.5, { x: hw*.54, y: hy + hh*.12, zc: hz, ry: .44, breite: L(4.5, 4), iris: F.iris, ring: F.fell });
  B.mund(K, 2.5, { y: hy - hh*.66, zc: hz, ps: L(.64, .7), nase: mix(F.maul, 0xffffff, .18), linie: 0x120e12 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.58, ey = hy + hh*.75, eh = L(2.8, 4.2); B.bone(n, 'kopf', [ex, ey, hz - hd*.3]);
    B.teil(n, [C(ex, ey - .5, hz - hd*.3, ex + q*1, ey + eh, hz - hd*.4, 1.7, .6)], (x, y, z) => y > ey + eh*.8 ? streif : z > hz - hd*.3 + .3 ? 0xe9c3bc : F.fell, { k: 0 });
  }
  const ml = 8; // Bürstenmähne
  for (let i = 0; i < ml; i++) { const a = i/(ml - 1), nl = Math.hypot(nh, nz), off = lerp(L(2.5, 2.6), bw*.62, a) + .4, y = lerp(hy + hh*.7, nb[1] + bh*.35, a) + nz/nl*off, z = lerp(hz - hd*.35, nb[2] - 1.5, a) - nh/nl*off; B.teil('kopf', [E(0, y, z, 1.15, L(1.7, 2.9), L(1.5, 2.2), 2.4)], i % 2 ? F.fell : streif, { k: 0, flaum: .3, ton: .04 }); }
  const tl = L(5, 13); let e = 'huefte';
  for (let i = 0; i < 3; i++) { const n = 'sw' + i, z0 = -bl/2 + .8 - i*tl*.14, yy = by + bh*.45 - i*tl*.32, z1 = z0 - tl*.14, y1 = yy - tl*.32; B.bone(n, e, [0, yy, z0]); e = n; B.teil(n, [C(0, yy, z0, 0, y1, z1, i === 2 ? 1.3 : 1.05, i === 2 ? L(1.3, 2) : 1)], (x, y) => i === 2 ? streif : sin(y*2.2) > .1 ? streif : F.fell, { k: 0, flaum: i === 2 ? .5 : 0 }); }
  fabelBeine(B, fell, bw - lr*.85, zf, zb, leg + bh*.3, leg, lr, { huf: 1, flaum: flaum*.5, fuss: (n, a, y) => y < 2.4 ? (s >= 9 ? 0xffcc3d : F.huf) : null });
  if (s === 10) { // Renndecke mit Startnummer
    const RP = [E(0, by, -bl*.14, bw, bh, bl*.35, 2.4), E(0, by + bh*.05, bl*.18, bw*.95, bh*.98, bl*.32, 2.4)], h2 = bl*.22;
    B.teil('rumpf', RP, (x, y, z) => h2 - abs(z + 1) < 1.2 || y < by - bh*.2 + 1.2 ? 0xffcc3d : 0xe2405a, { k: 4, dick: 1, schnitt: (x, y, z) => abs(z + 1) < h2 && y > by - bh*.2, ton: .03 });
    for (const q of [-1, 1]) B.bild('rumpf', ['.WWWWW.','WWWKWWW','WWKKWWW','WWWKWWW','WWWKWWW','WWKKKWW','.WWWWW.'], { W: 0xffffff, K: 0x20242e }, [q*(bw + 2.2), by + bh*.2, -1], { ps: 1, tiefe: 2, ry: q*PI/2 });
  }
  NAPF(B, hz + hd + sn - L(.5, 3), L(4, 5.2), (k2, z) => B.teil(k2, [E(0, 2.2, z, 3, 1.8, 2.8)], (x, y, zz, h) => h > .6 ? 0xe9d070 : h > .3 ? 0x8fc452 : 0x6ca83e, { flaum: .9 }));
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('kopf', 0, hy - hh*1.2, hz + hd);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 3 });
}

/* --- Eisbär --- */
function bauEisbaer(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 3 ? .6 : .25;
  const bl = L(13, 29), bw = L(5.6, 9.2), bh = L(5, 8.2), leg = L(4.2, 9.5), lr = L(2.5, 3.9);
  const by = leg + bh*.72, zb = -bl/2 + lr + .6, zf = bl/2 - lr - .4;
  const hw = L(7.4, 7.6), hh = L(6.2, 6.4), hd = L(5.4, 6.6), hals = L(0, 3.4), hy = by + bh*.5 + hh*.62, hz = bl/2 + hd*.35 + hals;
  grundBones(B, leg, bh, zb).bone('kopf', 'rumpf', [0, by + bh*.35, bl/2 - 1.5]);
  const fell = (x, y, z) => mix(F.dunkel, F.fell, clamp((y - leg*.3)/(by + bh*.2)*1.1 + (rausch(x*.4, y*.4, z*.3) - .5)*.35 + .1));
  B.teil('rumpf', [R(0, by + bh*.08, -bl*.18, bw, bh*1.04, bl*.33, bh*.9), R(0, by, bl*.2, bw*.94, bh*.96, bl*.31, bh*.9)], fell, { k: 4, ton: .035, flaum });
  if (hals > .5) B.teil('kopf', [C(0, by + bh*.25, bl/2 - 2, 0, hy - hh*.2, hz - hd*.4, bw*.72, hw*.74)], fell, { ton: .035, flaum });
  const sl = L(2.4, 5.2), K = [E(0, hy, hz, hw, hh, hd, 2.6), E(-hw*.46, hy - hh*.34, hz + hd*.05, hw*.5, hh*.52, hd*.7), E(hw*.46, hy - hh*.34, hz + hd*.05, hw*.5, hh*.52, hd*.7), E(0, hy - hh*.34, hz + hd*.6 + sl*.5, hw*.44, hh*.42, sl*.75 + 1, 2.4)];
  B.teil('kopf', K, (x, y, z) => z > hz + hd*.75 ? mix(F.fell, F.dunkel, .25) : fell(x, y + 3, z), { k: 2.4, ton: .035, flaum: flaum*.4 });
  for (const q of [-1, 1]) {
    const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*.68, ey = hy + hh*.8, er = L(2.2, 2.1), ez = hz - hd*.25; B.bone(n, 'kopf', [ex, ey - 1, ez]);
    B.teil(n, [E(ex, ey + er*.3, ez, er, er, 1.4)], (x, y, z) => z > ez && Math.hypot(x - ex, y - ey - er*.2) < er*.55 ? F.ohr : F.fell, { k: 0 });
  }
  B.augen(K, 2.4, { x: hw*.42, y: hy + hh*.14, zc: hz, ry: .14, breite: L(4, 3.4), iris: F.iris, dunkel: 0x3d3648, lid: 0x3d3648 });
  B.mund(K, 2.4, { y: hy - hh*.46, zc: hz, ps: L(.7, .84), nase: 0x2a2430, zahn: s >= 5 });
  fabelBeine(B, fell, bw - lr*.78, zf, zb, leg + bh*.25, leg, lr, { flaum: flaum*.6, fuss: (n, a, y, zz, X, z, r) => zz > z + r*1.25 && y < 1.5 && abs(a - X) % 1.9 > 1 ? 0x3a3444 : null });
  B.bone('sw0', 'huefte', [0, by + bh*.4, -bl/2 + .5]); B.teil('sw0', [E(0, by + bh*.35, -bl/2 - .8, L(1.8, 2.4), L(1.7, 2.2), L(1.8, 2.6))], F.fell, { flaum: .4 });
  if (s === 10) { // Winterschal
    const p0 = [0, by + bh*.25, bl/2 - 2], p1 = [0, hy - hh*.2, hz - hd*.4], dy = p1[1] - p0[1], dz = p1[2] - p0[2], ll = dy*dy + dz*dz;
    const streif = (x, y, z) => Math.floor((Math.atan2(x, y - p0[1]) + 4)*2.6) % 2 ? 0xffffff : 0xe2405a;
    B.teil('kopf', [C(...p0, ...p1, bw*.86, hw*.96)], streif, { ton: .04, flaum: .25, dick: .8, schnitt: (x, y, z) => abs(((y - p0[1])*dy + (z - p0[2])*dz)/ll - .62) < 2.1/sqrt(ll) });
    const yc = by + bh*.3, zc = bl/2 - 1;
    B.teil('kopf', [C(bw*.42, yc - bh*.6, zc + 4.4, bw*.52, yc - bh*1.25, zc + 5, 1.7, 1.9)], (x, y) => Math.floor(y*.6 + 40) % 2 ? 0xffffff : 0xe2405a, { k: 0, flaum: .25 });
  }
  NAPF(B, hz + hd + sl + L(1, -1.5), L(4.4, 6), (k2, z) => { B.teil(k2, [C(-3, 2.4, z, 2, 2.8, z, 1.5, .8), E(3.2, 3, z, 1.3, 1.8, .7)], (x, y) => y > 2.8 ? 0x6fa8dc : 0xdfeef8, { k: 1 }); });
  B.kontakt('rumpf', 0, by - bh, -bl*.1).kontakt('rumpf', 0, by - bh, bl*.3).kontakt('huefte', 0, by - bh*.8, -bl/2 + 1).kontakt('kopf', 0, hy - hh*.95, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh, schwanz: 1 });
}

/* --- Gorilla: geht auf den Knöcheln, vorne hoch, hinten tief --- */
function bauGorilla(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), flaum = s <= 3 ? .7 : .3, silber = B.w ? 0 : proStufe([0,0,0,0,0,.15,.4,.85,1,1], s);
  const bl = L(10.5, 18), bw = L(5, 8.6), bh = L(4.8, 7.4), leg = L(3.6, 6.6), arm = L(5.2, 12.5), lr = L(2, 3), ar = L(2, 3.3);
  const yh = leg + bh*.72, yv = arm + bh*.5, by = (yh + yv)/2, zb = -bl/2 + lr + .6, zf = bl/2 - ar - .2;
  const hw = L(7, 6.9), hh = L(6, 6.4), hd = L(5.4, 6), hy = yv + bh*.5 + hh*.62, hz = bl/2 + hd*.42;
  grundBones(B, leg, bh, zb).bone('kopf', 'rumpf', [0, yv + bh*.45, bl/2 - 1.2]);
  const ruecken = y => (x, yy, z) => silber && z < bl*.06 && yy > y + (z + bl*.5)*.5 - bh*.3 ? mix(F.fell, F.silber, silber*(rausch(x*.5, yy*.5, z*.5) > .3 ? 1 : .8)) : F.fell;
  B.teil('rumpf', [E(0, yh, -bl*.24, bw*.86, bh*.92, bl*.28, 2.3), E(0, (yh + yv)/2, -bl*.02, bw*.92, bh*.96, bl*.28, 2.3), E(0, yv, bl*.2, bw*1.08, bh*1.04, bl*.3, 2.3)], (x, y, z) => z > bl*.36 && y < yv + bh*.25 && abs(x) < bw*.7 ? F.haut : ruecken(yh)(x, y, z), { k: 4, flaum, ton: .06 });
  const K = [E(0, hy, hz, hw, hh, hd, 2.5), E(0, hy + hh*(.45 + t*(B.w ? .12 : .35)), hz - hd*.2, hw*.6, hh*.62, hd*.7), E(0, hy - hh*.38, hz + hd*.62, hw*.62, hh*.46, hd*.6, 2.4)];
  B.teil('kopf', K, (x, y, z) => {
    const u = abs(x)/hw, v = (y - hy)/hh;
    if (z > hz + hd*.2) { if (v < -.02 && u < .74) return v < -.3 ? mix(F.haut, 0xffffff, .06) : F.haut; if (Math.hypot((u - .38)/.4, (v - .2)/.4) < 1) return F.haut; }
    return F.fell;
  }, { k: 2.4, flaum: flaum*.35, ton: .05 });
  if (s >= 5) B.teil('kopf', [C(-hw*.66, hy + hh*.42, hz + hd*.72, hw*.66, hy + hh*.42, hz + hd*.72, 1 + t*.45)], mix(F.haut, 0x000000, .15), { ton: .04 }); // Brauenwulst
  for (const q of [-1, 1]) { const n = q < 0 ? 'ohrL' : 'ohrR', ex = q*hw*1.02, ey = hy + hh*.05, er = L(2, 1.7); B.bone(n, 'kopf', [ex, ey, hz]); B.teil(n, [E(ex, ey, hz, 1.2, er, er*.8)], mix(F.haut, 0xffffff, .1), { k: 0 }); }
  B.augen(K, 2.4, { x: hw*.36, y: hy + hh*.1, zc: hz, ry: .06, breite: L(4, 3.2), iris: F.iris });
  B.mund(K, 2.4, { y: hy - hh*.5, zc: hz, ps: L(.66, .78), nase: mix(F.haut, 0x000000, .45), linie: 0x0e0a0e, zahn: s >= 6 });
  const X1 = bw*1.02, X2 = bw*.62, sy = yv + bh*.35, ka = arm*.52;
  for (const [n, q] of [['VL',-1],['VR',1]]) {
    const X = q*X1; B.bone(n, 'rumpf', [X, sy, zf]).bone(n + '2', n, [X, ka, zf + .4]);
    B.teil(n, [C(X, sy, zf, X, ka, zf + .4, ar*1.22, ar*.98)], F.fell, { flaum, ton: .06 });
    B.teil(n + '2', [C(X, ka, zf + .4, X, ar*1.1, zf + .6, ar*1.12, ar*1.02), R(X, 1.5, zf + 1, ar*1.02, 1.5, ar*1.08, 1)], (x, y, z) => y < 3 ? (z > zf + ar && abs(x - X) % 1.7 > 1 ? mix(F.haut, 0x000000, .35) : F.haut) : F.fell, { k: 1, flaum: flaum*.6, ton: .06 });
    B.kontakt(n + '2', X, 0, zf - .6).kontakt(n + '2', X, 0, zf + ar);
  }
  for (const [n, q] of [['HL',-1],['HR',1]]) {
    const X = q*X2, kn = leg*.5; B.bone(n, 'huefte', [X, leg + bh*.3, zb]).bone(n + '2', n, [X, kn, zb]);
    B.teil(n, [C(X, leg + bh*.3, zb, X, kn, zb, lr*1.3, lr*1.05)], F.fell, { flaum, ton: .06 });
    B.teil(n + '2', [C(X, kn, zb, X, lr*.9, zb, lr*1.05, lr*.95), R(X, 1.2, zb + 1.2, lr*1.05, 1.2, lr*1.5, 1)], (x, y) => y < 2.2 ? F.haut : F.fell, { k: 1, flaum: flaum*.5, ton: .06 });
    B.kontakt(n + '2', X, 0, zb - 1).kontakt(n + '2', X, 0, zb + lr*1.5);
  }
  if (s === 10) { // Meistergürtel
    B.teil('rumpf', [E(0, yh, -bl*.24, bw*.86, bh*.92, bl*.28, 2.3), E(0, (yh + yv)/2, -bl*.02, bw*.92, bh*.96, bl*.28, 2.3), E(0, yv, bl*.2, bw*1.08, bh*1.04, bl*.3, 2.3)], (x, y, z) => Math.floor(abs(x) + y) % 5 === 0 ? 0xfff2b0 : 0xffcc3d, { k: 4, dick: .9, ton: .03, schnitt: (x, y, z) => abs(z + bl*.06 + (y - by)*.35) < 1.7 });
    B.bild('rumpf', ['..GGG..','.GRRRG.','GRRWRRG','GRWWWRG','GRRWRRG','.GRRRG.','..GGG..'], { G: 0xffe27a, R: 0xe2405a, W: 0xffffff }, [0, (yh + yv)/2 + bh*1.12, -bl*.12], { ps: 1.15, tiefe: 2, rx: -PI/2 + .35 });
  }
  NAPF(B, hz + hd + L(3, 4), L(3.8, 5.4));
  const bx = L(2.6, 3.4), hby = hy - hh*.86, hbz = hz + hd*1.35; // Banane
  B.bone('hand', 'kopf', [0, hby, hbz]);
  B.teil('hand', [C(-bx, hby + 1.6, hbz, 0, hby - .2, hbz, .6, 1.5), C(0, hby - .2, hbz, bx, hby + 1.4, hbz, 1.5, .7)], (x) => abs(x) > bx - .3 ? 0x6b4a2a : 0xffd84a, { k: .6, ton: .03 });
  B.kontakt('rumpf', 0, yh - bh*.9, -bl*.2).kontakt('rumpf', 0, yv - bh*1.04, bl*.25).kontakt('kopf', 0, hy - hh*1.0, hz + hd*.4);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg: (leg + arm)/2, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: hy + hh*1.25, schwanz: 0 });
}

/* --- Ankylosaurus --- */
function bauAnkylo(B, s, F) {
  const t = REIFE[s-1], L = (a, b) => lerp(a, b, t), bo = boese(s); F = rauer(F, s);
  const bl = L(13.5, 28), bw = L(6.4, 11.5), bh = L(4.6, 6.6), leg = L(3.4, 6.2), lr = L(2.2, 3.3);
  const { by, zb, zf, haut } = dinoVier(B, s, F, { bl, bw, bh, leg, lr, buckel: .12, streif: 0 });
  const hw = L(6.2, 7), hh = L(5, 5.2), hd = L(5, 6), hy = by + bh*.05 + hh*.3, hz = bl/2 + hd*.62;
  B.bone('kopf', 'rumpf', [0, by, bl/2 - 1]);
  B.teil('kopf', [C(0, by, bl/2 - 2, 0, hy - hh*.1, hz - hd*.4, bw*.45, hw*.6)], F.haut);
  const K = [E(0, hy, hz, hw, hh*.95, hd, 2.6), E(0, hy - hh*.32, hz + hd*.72, hw*.58, hh*.46, hd*.55, 2.4)];
  B.teil('kopf', K, (x, y, z) => z > hz + hd*1.05 ? mix(F.haut, 0x2a1c14, .25 + bo*.35) : y > hy + hh*.35 ? mix(F.haut, F.muster, .55) : y < hy - hh*.5 ? mix(F.haut, F.bauch, .5) : F.haut, { k: 1.5, ton: .05 });
  unterkiefer(B, F, hy - hh*.6, hz, hz + hd*.95, hw*.34, false); nasen(B, K, 1.5, hw*.26, hy - hh*.1, hz, F);
  dinoAugen(B, K, 1.5, { x: hw*.55, y: hy + hh*.16, zc: hz, ry: .34, breite: L(3.7, 3.7), iris: bo > .5 ? 0xff9a1e : F.iris }, s, F);
  const gold = s === 10, hl = L(1, 4);
  for (const q of [-1, 1]) { B.teil('kopf', [C(q*hw*.72, hy + hh*.5, hz - hd*.4, q*(hw*.9 + hl), hy + hh*.5 + hl*.7, hz - hd*.4 - hl*.7, L(1.2, 1.9), .35)], F.horn, { k: 0, ton: .03 }); B.teil('kopf', [C(q*hw*.78, hy - hh*.35, hz - hd*.25, q*(hw*.95 + hl*.8), hy - hh*.45, hz - hd*.3 - hl*.5, L(1.1, 1.7), .35)], F.horn, { k: 0, ton: .03 }); }
  /* Panzer: Knochenplatten in Reihen, obenauf Stacheln */
  const oben = (x, z) => { const w = 1 - Math.pow(abs(x)/bw, 2.4) - Math.pow(abs(z + bl*.03)/(bl*.53), 2.4); return w > 0 ? by + bh*Math.pow(w, 1/2.4) : 0; };
  const reihen = proStufe([3,3,4,4,5,5,6,6,6,6], s), gr = proStufe([.8,.95,1.1,1.25,1.4,1.55,1.75,1.95,2.1,2.15], s), sp = proStufe([0,.2,.5,.9,1.4,1.9,2.5,3.1,3.7,4], s)*(B.w ? .6 : 1);
  for (let i = 0; i < reihen; i++) for (let j = -2; j <= 2; j++) {
    const z = bl*(.34 - .72*(i + (j % 2 ? .5 : 0))/reihen), x = j*bw*.38, y = oben(x, z); if (!y) continue;
    B.teil('rumpf', [E(x, y, z, gr*1.15, gr*.62, gr*1.15, 2.4)], gold && (i + j) % 2 ? 0xffcc3d : (i + j) % 2 ? F.kamm : mix(F.kamm, F.horn, .35), { k: 0, ton: .05 });
    if (sp > .3 && j % 2 === 0) B.teil('rumpf', [C(x, y, z, x*1.06, y + sp, z - sp*.5, gr*.55, .3)], F.horn, { k: 0, ton: .03 });
  }
  if (s >= 3) for (const q of [-1, 1]) for (let i = 0; i < 5; i++) { const z = bl*(.32 - i*.17), w = bw*(.96 - abs(i - 2)*.07); B.teil('rumpf', [C(q*w*.9, by - bh*.05, z, q*(w + sp*1.15 + .6), by - bh*.1 + sp*.15, z - sp*.5, L(1.1, 1.9), .35)], F.horn, { k: 0, ton: .03 }); }
  /* Schwanz mit Keule */
  const tl = L(9, 21), ke = proStufe([1.3,1.7,2.2,2.8,3.4,4,4.6,5.2,5.8,6], s), zk = -bl/2 + 1.5 - tl, yk = by - bh*.35;
  dinoSchwanz(B, 4, -bl/2 + 1.5, tl, by, bh*.62, bh*.35, haut);
  B.teil('sw3', [E(-ke*.5, yk, zk, ke*.75, ke*.62, ke*.9, 2.4), E(ke*.5, yk, zk, ke*.75, ke*.62, ke*.9, 2.4)], (x, y, z, h) => gold ? (h > .8 ? 0xfff2b0 : 0xffcc3d) : mix(F.horn, F.muster, h > .7 ? .55 : .35), { k: 1.5, ton: .06 });
  NAPF(B, hz + hd*1.3 + L(2, 3), L(4, 5.5), (k2, z) => B.teil(k2, [E(0, 2.4, z, 3, 2.2, 3)], (x, y, zz, h) => h > .5 ? 0x6cbb48 : 0x4e8f36, { flaum: .9 }));
  B.kontakt('kopf', 0, hy - hh*.8 - 1.2, hz + hd*.5);
  Object.assign(B.R, { art: 'vier', bl, bw, bh, leg, lr, by, hh, hy, hz, hd, hw, zb, zf, kopfH: by + bh + sp, schwanz: 4 });
}
const bauSpino = (B, s, F) => theropode(B, s, F, true, true);

/* --- Eigene Bewegungen der zweiten Lieferung --- */
const NEU = ['loewe', 'giraffe', 'zebra', 'eisbaer', 'gorilla'];
function neuSpezial(art, P, T, c, R) {
  if (art === 'loewe') { // Brüllen
    const u = (T % 3.8)/3.8, hol = puls(u, .02, .2, .24, .32), ruf = puls(u, .28, .36, .78, .92), z = ruf*sin(T*34);
    atmen(P, T, R, 1 + hol*4); P.r('rumpf', -ruf*.1); P.r('kopf', hol*.22 - ruf*.34, z*.05); for (const n of ['VL', 'VR']) P.r(n, ruf*.1);
    schwanz(P, T, R, { tempo: 5, weite: .2, heben: -ruf*.25 }); P.mund = ruf > .3 ? 1 : 0; P.auge = ruf > .5 ? 1 : 0;
    if (ruf > .8 && c.takt(5)) { c.ereignis('ruf', 'kopf', 2); c.ereignis('staub', 'huefte', 2); } return;
  }
  if (art === 'giraffe') { // Halstanz
    atmen(P, T, R); const w = gl(T, 0, .8), p = T*1.9;
    for (let i = 0; i < 4; i++) P.r('hals' + i, sin(p*2 - i*.5)*.05*w, 0, sin(p - i*.45)*.3*w);
    P.r('kopf', 0, 0, -sin(p - 1.8)*.5*w); P.r('huefte', 0, 0, sin(p)*.05*w); schwanz(P, T, R, { tempo: 4, weite: .3 }); P.auge = 2; return;
  }
  if (art === 'zebra') { // Ausschlagen
    const u = (T % 2.4)/2.4, hol = puls(u, .02, .2, .26, .36), w = puls(u, .28, .4, .56, .72);
    P.r('huefte', hol*-.06 + w*.42); for (const n of ['VL', 'VR']) { P.r(n, -w*.42 - hol*.1); P.r(n + '2', hol*.2); }
    for (const n of ['HL', 'HR']) { P.r(n, w*1.0 - hol*.35); P.r(n + '2', hol*.7 + w*.1); }
    P.r('kopf', -w*.5 + hol*.15); schwanz(P, T, R, { tempo: 6, weite: .3, heben: w*.8 }); P.mund = w > .4 ? 1 : 0; if (c.einmal(u > .7, 'tritt')) c.ereignis('staub', 'huefte', 10); return;
  }
  if (art === 'eisbaer') { // Aufrichten
    const u = (T % 4.2)/4.2, w = puls(u, .04, .22, .7, .86), p = sin(T*6)*w;
    P.r('huefte', -w*1.0); P.r('HL', w*.95); P.r('HR', w*.95); P.r('VL', -w*.5 + p*.4, 0, -w*.35); P.r('VR', -w*.5 - p*.4, 0, w*.35); P.r('VL2', w*.5); P.r('VR2', w*.5);
    P.r('kopf', w*.72, 0, sin(T*3)*w*.1); P.mund = w > .6 ? 1 : 0; if (w > .9 && c.takt(3)) c.ereignis('ruf', 'kopf', 1); if (c.einmal(u > .84, 'l')) c.ereignis('staub', 'huefte', 12); return;
  }
  // Gorilla: Brusttrommeln
  const u = (T % 4)/4, w = puls(u, .03, .16, .82, .96), q = sin(T*22)*w;
  P.r('huefte', -w*.12); P.r('HL', w*.12, -.2*w); P.r('HR', w*.12, .2*w); P.r('rumpf', -w*.8 - abs(q)*.03); P.r('kopf', w*.78 - w*.1, 0, sin(T*3)*w*.08);
  for (const [n, s] of [['VL', -1], ['VR', 1]]) { P.r(n, w*(.3 + s*q*.12), 0, s*w*.3); P.r(n + '2', -w*(2.0 + s*q*.3), 0, -s*w*1.15); }
  P.mund = w > .5 ? 1 : 0; if (w > .9 && c.takt(4)) c.ereignis('ruf', 'kopf', 1);
}

const neuFell = (name, selten, o) => Object.assign({ name, selten }, o);
Object.assign(ARTEN, {
  loewe: { name: 'Löwe', bau: bauLoewe, hoehe: 2.3, biom: 'savanne', futter: 'Fleisch', spezial: 'Brüllen', besucher: 24, kosten: 3200, frisst: 20,
    felle: [neuFell('Savannengold', 'Normal', { fell: 0xe2a44e, hell: 0xfff0d2, dunkel: 0x8a5a2c, maehne: 0xb9642a, maehne2: 0x7c3a1e, nase: 0xc46a5c, iris: 0xe0a52e }),
      neuFell('Weißer Löwe', 'Selten', { fell: 0xf7efe0, hell: 0xffffff, dunkel: 0xb8a68c, maehne: 0xfffaf0, maehne2: 0xe0cfae, nase: 0xf2a0a0, iris: 0x58b6e8 }),
      neuFell('Nachtmähne', 'Episch', { fell: 0xc98a4a, hell: 0xf4dcb8, dunkel: 0x3a2430, maehne: 0x3d3152, maehne2: 0x1f1a30, nase: 0x5a3440, iris: 0x7ff0c8 })],
    stufen: ['Geflecktes Kuscheljunges','Flecken verblassen','Pinselschwanz wird sichtbar','Erster Flaum am Kopf','Kleine Irokesenmähne','Mähne wird rund','Brustmähne wächst','Volle Mähne','Prachtmähne, dunkle Spitzen','Krone des Königs'] },
  giraffe: { name: 'Giraffe', bau: bauGiraffe, hoehe: 4.2, biom: 'savanne', futter: 'Blätter', spezial: 'Halstanz', besucher: 26, kosten: 4500, frisst: 34,
    felle: [neuFell('Karamell', 'Normal', { fell: 0xc4772f, fleck: 0xc4772f, hell: 0xffe9bd, maehne: 0x8a4a22, maul: 0xe8cfa6, puschel: 0x3a2420, huf: 0x5a4236, iris: 0x7a4a2c }),
      neuFell('Milchkaffee', 'Selten', { fell: 0xd9b48c, fleck: 0xd9b48c, hell: 0xffffff, maehne: 0xb08460, maul: 0xf6dcd0, puschel: 0x8a6248, huf: 0x9a7a62, iris: 0x58a0d8 }),
      neuFell('Veilchen', 'Episch', { fell: 0x7a5cc8, fleck: 0x7a5cc8, hell: 0xf3e6ff, maehne: 0x4a3590, maul: 0xe6ccf4, puschel: 0x2c2058, huf: 0x3a2c6a, iris: 0xffcc3d })],
    stufen: ['Staksiges Kalb mit Puschelhörnchen','Findet das Gleichgewicht','Flecken werden größer','Beine schießen in die Höhe','Hals streckt sich','Reicht an die Büsche','Schaut über jeden Zaun','Frisst aus der Baumkrone','Turmhoher Hals','Blumenkette und goldene Hörnchen'] },
  zebra: { name: 'Zebra', bau: bauZebra, hoehe: 2.2, biom: 'savanne', futter: 'Heu', spezial: 'Ausschlagen', besucher: 14, kosten: 1200, frisst: 16,
    felle: [neuFell('Klassisch', 'Normal', { fell: 0xfbf8f2, streif: 0x26212a, braun: 0x9a6a44, maul: 0x352c34, huf: 0x3a3236, iris: 0x5a3c2a }),
      neuFell('Schoko', 'Selten', { fell: 0xfff2dc, streif: 0x7a4426, braun: 0xc08a58, maul: 0x6a3c28, huf: 0x5a3826, iris: 0x6fb07a }),
      neuFell('Galaxie', 'Episch', { fell: 0xbfe6ff, streif: 0x3a2f8f, braun: 0x8a7ad8, maul: 0x2c2468, huf: 0x2c2468, iris: 0xffd25e })],
    stufen: ['Wuschelfohlen mit braunen Streifen','Steht sicher auf den Beinen','Streifen werden dunkler','Bürstenmähne stellt sich auf','Streifen sind jetzt schwarz','Schlanke Läuferbeine','Kräftiger Hals','Voll ausgewachsen','Goldene Hufe','Renndecke mit Startnummer 1'] },
  eisbaer: { name: 'Eisbär', bau: bauEisbaer, hoehe: 2.5, biom: 'eis', futter: 'Fisch', spezial: 'Aufrichten', besucher: 25, kosten: 3800, frisst: 26,
    felle: [neuFell('Schneeweiß', 'Normal', { fell: 0xfffdf6, dunkel: 0xd6dce6, ohr: 0xc9b8bc, iris: 0x4a3830 }),
      neuFell('Honigcreme', 'Selten', { fell: 0xf6dca2, dunkel: 0xc99e62, ohr: 0xa87850, iris: 0x6a4630 }),
      neuFell('Nordlicht', 'Episch', { fell: 0x9ff0dc, dunkel: 0x6a86e0, ohr: 0x7a6ad8, iris: 0xffcc3d })],
    stufen: ['Schneeball mit Knopfaugen','Kugelt durch den Schnee','Dicke Tatzen','Schnauze wird länger','Erste Eckzähne','Breiter Rücken','Langer Schwimmerhals','Riesige Pranken','Koloss aus Schnee','Rot-weißer Winterschal'] },
  gorilla: { name: 'Gorilla', bau: bauGorilla, hoehe: 2.2, biom: 'dschungel', futter: 'Bananen', spezial: 'Brusttrommeln', besucher: 23, kosten: 3400, frisst: 22,
    felle: [neuFell('Nachtgrau', 'Normal', { fell: 0x3c3a46, haut: 0x5c5258, silber: 0xb9bec8, iris: 0x8a4a22 }),
      neuFell('Kastanie', 'Selten', { fell: 0x8a4a2c, haut: 0xc08a6c, silber: 0xe6c09a, iris: 0x4a3024 }),
      neuFell('Kobalt', 'Episch', { fell: 0x2f55b8, haut: 0x7fb4f0, silber: 0xd6f0ff, iris: 0xffcc3d })],
    stufen: ['Flauschkopf mit Segelohren','Klammert sich überall fest','Läuft auf den Knöcheln','Arme werden lang','Brauenwulst erscheint','Breite Schultern','Erster Silberschimmer','Echter Silberrücken','Riesige Oberarme','Goldener Meistergürtel'] },
  ankylo: { name: 'Ankylosaurus', bau: bauAnkylo, hoehe: 1.75, biom: 'wueste', futter: 'Farn', spezial: 'Keulenschlag', besucher: 30, kosten: 6200, frisst: 40,
    felle: [dinoFell('Felsbraun', 'Normal', 0xa8805a, 0xf0dcb4, 0x6a4a36, 0x7c6a5c, 0xe0a52e), dinoFell('Kaktus', 'Selten', 0x6aa860, 0xeef0b8, 0x3a6a48, 0xc9793a, 0xe2603a), dinoFell('Obsidian', 'Episch', 0x4a4a62, 0xd0c8e8, 0x24243a, 0x38d0c8, 0x7ff0e0)],
    stufen: ['Wandelnde Kartoffel','Erste Knochenplättchen','Kleine Seitenstacheln','Panzer schließt sich','Hörner am Kopf','Keule wird schwer','Dichter Panzer','Keule bricht Bäume','Wandelnde Festung','Goldpanzer und goldene Keule'] },
  spino: { name: 'Spinosaurus', bau: bauSpino, hoehe: 3.4, biom: 'dschungel', futter: 'Fisch', spezial: 'Fischfang', besucher: 44, kosten: 11500, frisst: 65,
    felle: [dinoFell('Flussgrün', 'Normal', 0x4f8f8a, 0xf0e6b4, 0x27564f, 0xe2703a, 0xe0a52e), dinoFell('Abendrot', 'Selten', 0xd07a4a, 0xffe2b8, 0x7a3440, 0xffc04a, 0x6fc07a), dinoFell('Tiefsee', 'Episch', 0x2f4aa0, 0xbfe4ff, 0x18265e, 0xc04ae0, 0x7ff0e0)],
    stufen: ['Eierschale auf dem Kopf, Mini-Segel','Plantscht in jeder Pfütze','Segel stellt sich auf','Schnauze wird länger','Segel bekommt Farbe','Schnappt den ersten Fisch','Großes Segel','Krokodilschnauze voller Zähne','Riesensegel','Goldrand am Segel'] },
});

/* ---------- Geometrie-Vorrat ---------- */
/* Weibchen: etwas heller, Schmuckfarben gedeckter. Was sich an der Form ändert, steht bei den Arten (B.w). */
const SCHMUCK = { kamm: .42, muster: .32, feder: .42, flug: .22, schweif: .3, gold: .35, kopf: 0 };
const weiblich = F => { const N = Object.assign({}, F), g = F.fell === undefined ? F.rueck : F.fell; for (const k in SCHMUCK) if (typeof F[k] === 'number') N[k] = mix(F[k], g, SCHMUCK[k]); for (const k of ['fell', 'haut', 'fleck', 'seite']) if (typeof F[k] === 'number') N[k] = mix(N[k], 0xffffff, k === 'fleck' ? .2 : .09); return N; };
const klasse = a => DINOS.includes(a) ? 'dino' : FABEL.includes(a) ? 'fabel' : 'zoo';
const KLEINER = .93; // Weibchen sind etwas kleiner
const hoeheVon = (art, stufe, gr = 1, w = false) => ARTEN[art].hoehe*GROESSE[stufe - 1]*gr*(w ? KLEINER : 1);
const vorrat = new Map(), schluessel = (art, stufe, fell, w) => art + stufe + '_' + (fell || 0) + (w ? 'w' : '');
/* Baut ein Modell in Häppchen: const b = baumeister(...); while (!b.schritt(5)) ...nächster Frame. 5 = Millisekunden. */
function baumeister(art, stufe, fell = 0, w = false) {
  const key = schluessel(art, stufe, fell, w), A = ARTEN[art]; let B = null, i = 0;
  return { key, schritt(ms = 1e9) {
    if (vorrat.has(key)) return true; const t0 = performance.now();
    if (!B) { B = new Bau(); B.w = !!w; B.offen = []; A.bau(B, stufe, w ? weiblich(A.felle[fell]) : A.felle[fell]); }
    while (i < B.offen.length) { B.offen[i](); B.offen[i++] = null; if (performance.now() - t0 > ms) return false; }
    vorrat.set(key, { key, n: 0, geo: B.netz.geometrie(true), knochen: B.knochen, idx: B.idx, R: B.R, t: REIFE[stufe-1], mass: A.hoehe * GROESSE[stufe-1] / B.R.kopfH,
      inv: B.knochen.map(k => new THREE.Matrix4().makeTranslation(-k.pos[0], -k.pos[1], -k.pos[2])) }); return true; } };
}
function modell(art, stufe, fell, w) {
  const key = schluessel(art, stufe, fell, w); if (!vorrat.has(key)) baumeister(art, stufe, fell, w).schritt();
  const m = vorrat.get(key); vorrat.delete(key); vorrat.set(key, m); return m; // zuletzt benutzt steht hinten
}
/* Wirft Modelle weg, die gerade kein Tier trägt, bis höchstens so viele übrig sind */
function raeumeAuf(uebrig = 24) { let n = 0; for (const m of vorrat.values()) if (!m.n) n++; for (const m of [...vorrat.values()]) { if (n <= uebrig) break; if (!m.n) { m.geo.dispose(); vorrat.delete(m.key); n--; } } return vorrat.size; }
let material;
const stoff = () => material || (material = new THREE.MeshLambertMaterial({ vertexColors: true }));

/* =====================================================================
   ANIMATIONEN
   P.r(knochen,x,y,z) dreht, P.m verschiebt (Voxel), P.s skaliert
   ===================================================================== */
class Pose {
  constructor(m) { this.m = m; this.n = m.knochen.length; this.a = new Float32Array(this.n*9); this.leer(); }
  leer() { this.a.fill(0); for (let i = 0; i < this.n; i++) { const j = i*9; this.a[j+6] = this.a[j+7] = this.a[j+8] = 1; } this.luft = 0; this.auge = 0; this.mund = 0; this.zeige = {}; return this; }
  r(k, x, y = 0, z = 0) { const i = this.m.idx[k]; if (i === undefined) return; const j = i*9; this.a[j] += x; this.a[j+1] += y; this.a[j+2] += z; }
  mv(k, x, y, z) { const i = this.m.idx[k]; if (i === undefined) return; const j = i*9; this.a[j+3] += x; this.a[j+4] += y; this.a[j+5] += z; }
  s(k, x, y = x, z = x) { const i = this.m.idx[k]; if (i === undefined) return; const j = i*9; this.a[j+6] *= x; this.a[j+7] *= y; this.a[j+8] *= z; }
}
const DINOS = ['trex', 'triceratops', 'brachio', 'stego', 'raptor', 'ankylo', 'spino'];
const VIER = ['VL', 'VR', 'HL', 'HR'];
const gl = (T, a, b) => glatt(a, b, T);
const puls = (T, a, b, c, d) => gl(T, a, b) * (1 - gl(T, c, d));

function atmen(P, T, R, st = 1) {
  const b = sin(T*2.1)*.014*st; P.s('rumpf', 1 + b, 1 + b*1.3, 1);
}
function ohren(P, T, seed, R, ele) {
  if (ele) { const w = .42 + sin(T*1.7 + seed)*.16; P.r('ohrL', 0, -w, 0); P.r('ohrR', 0, w, 0); return; }
  const z = sin(T*.9 + seed*7) > .93 ? sin(T*38)*.22 : 0; P.r('ohrL', 0, 0, z); P.r('ohrR', 0, 0, -z*.6);
}
function schwanz(P, T, R, o) { // o: tempo, weite, heben, wellen
  const n = R.schwanz || 0;
  for (let i = 0; i < n; i++) P.r('sw' + i, (o.heben || 0)*(i === 0 ? 1 : .55) + (o.roll || 0), sin(T*o.tempo - i*.75)*o.weite*(.6 + i*.25), 0);
}
function ruessel(P, T, R, kurve, schwung = .06) {
  for (let i = 0; i < (R.ruessel || 0); i++) P.r('ru' + i, (typeof kurve === 'function' ? kurve(i) : kurve) + sin(T*1.5 - i*.6)*schwung, 0, sin(T*1.1 - i*.5)*schwung*.8);
}
const ruhe = i => i === 0 ? -.2 : .07 + (i === 4 ? -.34 : 0);

/* --- Vierbeiner: Elefant, Tiger, Roter Panda --- */
const VB = {
  stehen(P, T, c, R) {
    atmen(P, T, R); const bl = sin(T*.45 + c.seed)*.5, g = glatt(.25, .6, abs(bl))*Math.sign(bl);
    P.r('kopf', sin(T*1.05)*.035, g*.45, sin(T*.6 + 1)*.05);
    P.r('huefte', 0, 0, sin(T*.8)*.012*(1 + (1 - c.t)*2));
    schwanz(P, T, R, { tempo: 1.6, weite: c.ele ? .1 : .16, heben: c.ele ? 0 : c.art === 'rotpanda' ? -.06 : -.1 });
  },
  laufen(P, T, c, R) {
    const f = lerp(1.9, c.ele ? .95 : 1.15, c.t), A = lerp(.5, c.ele ? .36 : .46, c.t), p = TAU*T*f;
    [['HL',0],['VL',.25],['HR',.5],['VR',.75]].forEach(([n, o]) => { const q = p + o*TAU; P.r(n, sin(q)*A); P.r(n + '2', max(0, -cos(q))*A*1.5); });
    P.r('huefte', 0, sin(p)*.05, sin(p)*lerp(.13, .04, c.t)); P.mv('huefte', 0, 0, 0);
    P.r('rumpf', sin(p*2)*.02, -sin(p)*.07, 0);
    P.r('kopf', sin(p*2 + .6)*.05, sin(p)*.06, -sin(p)*lerp(.12, .03, c.t));
    P.luft = abs(sin(p))*R.leg*.05;
    schwanz(P, T, R, { tempo: f*TAU*.5, weite: .22, heben: c.ele ? 0 : -.12 });
    if (c.ele) { P.r('ohrL', 0, sin(p)*.12); P.r('ohrR', 0, -sin(p)*.12); }
    c.tempo = 4*A*R.leg*f*.92; if (c.takt(f*2)) c.ereignis('staub', 'huefte', 1);
  },
  rennen(P, T, c, R) {
    const f = lerp(2.7, c.ele ? 1.7 : 2.1, c.t), A = c.ele ? .58 : .85, p = TAU*T*f;
    if (c.ele) [['HL',0],['VL',.2],['HR',.5],['VR',.7]].forEach(([n, o]) => { const q = p + o*TAU; P.r(n, sin(q)*A); P.r(n + '2', max(0, -cos(q))*A*1.6); });
    else {
      [['VL',0],['VR',.1],['HL',.48],['HR',.58]].forEach(([n, o]) => { const q = p + o*TAU; P.r(n, sin(q)*A - .06); P.r(n + '2', max(0, -cos(q))*A*1.35); });
      P.r('rumpf', sin(p + 1.2)*.13); P.r('kopf', -sin(p + 1.2)*.12 + .08);
      P.luft = max(0, sin(p + 2.3))*R.leg*.34;
    }
    if (c.ele) { P.luft = abs(sin(p))*R.leg*.1; P.r('huefte', 0, 0, sin(p)*.05); P.r('kopf', -.16 + sin(p*2)*.05); P.r('ohrL', 0, .5 + sin(p*2)*.3); P.r('ohrR', 0, -.5 - sin(p*2)*.3); ruessel(P, T*3, R, i => i < 3 ? -.5 : .5, .1); }
    schwanz(P, T, R, { tempo: f*TAU, weite: .14, heben: c.ele ? -.5 : .12 });
    c.tempo = 4*A*R.leg*f*(c.ele ? 1 : 1.15); P.mund = 1; if (c.takt(f*2)) c.ereignis('staub', 'huefte', 3);
  },
  springen(P, T, c, R) {
    const D = 1.5, u = (T % D)/D, duck = puls(u, 0, .2, .24, .32), flug = clamp((u - .28)/.36), land = puls(u, .62, .67, .7, .9), fl = flug > 0 && flug < 1 ? 1 : 0;
    const h = 4*flug*(1 - flug), st = fl*sin(flug*PI);
    P.luft = h*(c.ele ? R.leg*.55 : R.leg*lerp(1.6, 1.5, c.t));
    const b = duck*.75 + land*.6;
    VIER.forEach((n, i) => { const v = i < 2; P.r(n, (v ? -1 : 1)*b*(v ? .9 : -.9) + st*(v ? -.75 : .75)); P.r(n + '2', b*(v ? 1.5 : 1.6)*(v ? 1 : 1) + st*(v ? .5 : .3)); });
    P.r('rumpf', -st*.22*(1 - flug*2) + duck*.08); P.r('kopf', -duck*.15 + st*.05);
    P.s('rumpf', 1 + b*.07, 1 - b*.1 + st*.05, 1);
    schwanz(P, T, R, { tempo: 3, weite: .1, heben: -.25*st }); ruessel(P, T, R, i => -.35*st);
    if (c.ele) { P.r('ohrL', 0, .6*st); P.r('ohrR', 0, -.6*st); }
    P.auge = st > .3 ? 2 : 0; if (c.einmal(u > .64, 'land')) c.ereignis('staub', 'huefte', 8);
  },
  buecken(P, c, R, w) { // Vorderkörper runter
    P.r('rumpf', .2*w); P.r('VL', -.95*w - .2*w); P.r('VR', -.95*w - .2*w); P.r('VL2', 1.75*w); P.r('VR2', 1.75*w);
    P.r('kopf', .2*w); P.mv('kopf', 0, -R.hh*1.02*w, R.hd*.3*w); if (c.art === 'zebra') P.r('kopf', .42*w);
  },
  fressen(P, T, c, R) {
    if (c.ele) {
      const u = (T % 4)/4, hol = puls(u, .04, .2, .26, .42), hoch = puls(u, .34, .52, .72, .9), hat = u > .22 && u < .62;
      ruessel(P, T, R, i => ruhe(i) + hol*(i === 0 ? -.5 : i === 1 ? -.1 : i > 2 ? .18 : .05) + hoch*(i === 0 ? -.75 : i === 1 ? .55 : i === 2 ? 1.15 : .95), .03);
      P.r('kopf', hol*.22 - hoch*.14); const kau = (u > .6 || u < .05) ? abs(sin(T*8)) : 0; P.r('kiefer', hoch*.35 + kau*.28);
      P.zeige.hand = hat ? 1 : 0; P.zeige.futter = u < .22 || u > .85 ? 1 : 0; atmen(P, T, R); schwanz(P, T, R, { tempo: 2.4, weite: .22 });
      P.auge = u > .62 && u < .95 ? 2 : 0; if (u > .62 && c.takt(4)) c.ereignis('kruemel', 'kiefer', 2, 0xfff0c0); return;
    }
    if (c.art === 'rotpanda' || c.art === 'gorilla') {
      const affe = c.art === 'gorilla'; VB.sitzen(P, T, c, R); const k = abs(sin(T*7));
      for (const [n, q] of [['VL',1],['VR',-1]]) { if (affe) { P.r(n, -.75 + sin(T*1.8)*.06, 0, q*.35); P.r(n + '2', -.95, 0, q*.3); } else { P.r(n, -.85 + sin(T*1.8)*.06, 0, -q*.1); P.r(n + '2', -.3, 0, q*.15); } }
      P.zeige.hand = 1; P.r('kopf', .1 + k*.05, sin(T*1.3)*.06); P.mund = k > .5 ? 1 : 0; if (c.takt(5)) c.ereignis('kruemel', 'hand', 1, affe ? 0xffe68a : 0x86cc58); P.auge = (T % 5) > 3.2 ? 2 : 0; return;
    }
    const k = abs(sin(T*6)), zug = max(0, sin(T*1.3))**6;
    VB.buecken(P, c, R, 1); P.r('kopf', k*.1 - zug*.25, zug*sin(T*14)*.22); P.mund = k > .45 ? 1 : 0; P.zeige.futter = 1;
    schwanz(P, T, R, { tempo: 1.8, weite: .3, heben: -.15 }); if (c.takt(4)) c.ereignis('kruemel', 'futter', 1, 0xe86a6a);
  },
  trinken(P, T, c, R) {
    P.zeige.napf = 1;
    if (c.ele) {
      const u = (T % 4.4)/4.4, hol = puls(u, .02, .16, .36, .5), hoch = puls(u, .42, .58, .84, .98);
      ruessel(P, T, R, i => ruhe(i) + hol*(i === 0 ? -.42 : i > 2 ? .12 : 0) + hoch*(i === 0 ? -.75 : i === 1 ? .55 : i === 2 ? 1.15 : .95), .02);
      P.r('kopf', hol*.24 - hoch*.2); P.r('kiefer', hoch*.45); atmen(P, T, R);
      if (hoch > .9 && c.takt(16)) c.ereignis('wasser', 'kiefer', 1); if (hol > .9 && c.takt(8)) c.ereignis('wasser', 'napf', 1); P.auge = hoch > .6 ? 2 : 0; return;
    }
    VB.buecken(P, c, R, 1); const k = sin(T*11); P.r('kopf', -.06 + k*.045); P.mund = k > 0 ? 1 : 0; P.auge = (T % 4) > 2.6 ? 2 : 0;
    schwanz(P, T, R, { tempo: 1.5, weite: .22, heben: -.12 }); if (c.takt(6)) c.ereignis('wasser', 'napf', 1);
  },
  sitzen(P, T, c, R) {
    if (c.art === 'giraffe') { for (const [n, q] of [['VL',-1],['VR',1]]) P.r(n, -1.5, q*.2); for (const [n, q] of [['HL',-1],['HR',1]]) P.r(n, -1.46, q*.35); P.r('kopf', sin(T*1.1)*.04, sin(T*.5)*.4); atmen(P, T, R, 1.4); schwanz(P, T, R, { tempo: 1.5, weite: .3 }); return; }
    const a = ['tiger', 'loewe', 'eisbaer', 'zebra'].includes(c.art) || FABEL.includes(c.art) ? Math.asin(clamp(R.leg*.95/(R.bl*.72), .2, .7)) : c.ele || c.art === 'ankylo' ? .42 : .95;
    P.r('rumpf', -a); P.r('kopf', a*.92 + sin(T*1.1)*.04, sin(T*.5)*.25, sin(T*.7)*.06);
    for (const [n, q] of [['HL',-1],['HR',1]]) { P.r(n, -1.42, q*.28, 0); P.r(n + '2', .12); }
    for (const [n, q] of [['VL',-1],['VR',1]]) P.r(n, c.art === 'rotpanda' ? -.25 : c.art === 'gorilla' ? .5 : a, 0, q*.05);
    atmen(P, T, R, 1.4); schwanz(P, T, R, { tempo: 1.5, weite: .3, heben: c.ele ? .5 : .05 });
  },
  schlafen(P, T, c, R) {
    const b = sin(T*1.25);
    for (const [n, q] of [['VL',-1],['VR',1]]) { P.r(n, -1.5, q*.2, 0); P.mv(n, q*R.lr*.35, 0, 0); }
    for (const [n, q] of [['HL',-1],['HR',1]]) { P.r(n, -1.46, q*.35, 0); P.mv(n, q*R.lr*.5, 0, 0); }
    P.s('rumpf', 1 + b*.018, 1 + b*.035, 1); P.r('kopf', .1 + b*.02, 0, .1); P.mv('kopf', 0, -R.hh*.72, R.hd*.15);
    for (let i = 0; i < R.schwanz; i++) P.r('sw' + i, c.ele ? .2 : i === 0 ? .16 : 0, c.ele ? 0 : c.art === 'rotpanda' ? .62 : .5, 0);
    ruessel(P, T*.5, R, i => i === 0 ? -1.15 : -.12, .03); P.auge = 1; if (c.takt(.8)) c.ereignis('zzz', 'kopf', 1);
  },
  freuen(P, T, c, R) {
    const p = T*(9 - 2*c.t), h = abs(sin(p*.5));
    P.luft = c.ele ? 0 : h*R.leg*.3;
    P.r('huefte', 0, sin(p*.5)*.1, sin(p*.5)*.07); P.r('kopf', -.16 + sin(p)*.08, 0, sin(p*.5)*.2);
    if (c.ele) { [['VL',0],['VR',PI]].forEach(([n, o]) => { const w = max(0, sin(p*.5 + o)); P.r(n, -w*.7); P.r(n + '2', w*.9); }); P.r('ohrL', 0, sin(p)*.5); P.r('ohrR', 0, -sin(p)*.5); ruessel(P, T*2, R, i => -.52 + (i > 2 ? .2 : 0), .14); P.r('kiefer', .4); }
    else { VIER.forEach((n, i) => { P.r(n, (i < 2 ? -1 : 1)*h*.28); P.r(n + '2', h*.35); }); }
    schwanz(P, T, R, { tempo: 14, weite: .34, heben: c.ele ? -.3 : -.3 }); P.auge = 2; P.mund = 1;
    if (c.takt(2.2)) c.ereignis('herz', 'kopf', 1);
  },
  spezial(P, T, c, R) {
    if (c.ele) { // Wasserdusche
      const u = (T % 5)/5, hol = puls(u, .02, .12, .24, .34), hoch = puls(u, .3, .44, .84, .96);
      ruessel(P, T, R, i => ruhe(i)*(1 - hoch) + hol*(i === 0 ? -.45 : 0) + hoch*(i === 0 ? -1.25 : i === 1 ? -.75 : i === 2 ? -.55 : -.42), .05);
      P.r('kopf', hol*.22 - hoch*.3); P.r('kiefer', hoch*.4); P.r('ohrL', 0, hoch*sin(T*9)*.3); P.r('ohrR', 0, -hoch*sin(T*9)*.3);
      P.r('huefte', 0, 0, hoch*sin(T*6)*.04); schwanz(P, T, R, { tempo: 5, weite: .3 });
      P.auge = hoch > .4 ? 2 : 0; P.zeige.napf = hoch < .1 && u < .4 ? 1 : 0; if (hoch > .9 && c.takt(26)) c.ereignis('dusche', 'spitze', 2); return;
    }
    if (c.art === 'rotpanda') { // Männchen mit erhobenen Pfoten
      const u = (T % 4)/4, w = puls(u, .02, .14, .84, .97), q = sin(T*5)*w;
      P.r('rumpf', -1.42*w); P.r('kopf', 1.38*w, q*.12, q*.1); P.mv('kopf', 0, -R.hh*.1*w, R.hd*.2*w);
      P.r('huefte', 0, 0, q*.05); for (const [n, s] of [['VL',-1],['VR',1]]) { P.r(n, -1.55*w, 0, s*1.05*w + q*.16); P.mv(n, s*2.4*w, 0, 0); P.r(n + '2', -.2*w, 0, -s*.35*w); }
      P.r('HL', 0, -.2*w); P.r('HR', 0, .2*w); schwanz(P, T, R, { tempo: 4, weite: .25, heben: -.04 });
      P.mund = w > .5 ? 1 : 0; return;
    }
    const D = 4, u = (T % D)/D, sch = puls(u, .02, .12, .56, .6), flug = clamp((u - .58)/.14), st = flug > 0 && flug < 1 ? sin(flug*PI) : 0, land = puls(u, .71, .74, .78, .88), wa = puls(u, .4, .44, .55, .58);
    const p = T*5; // anschleichen, Popo wackeln, Satz nach vorn
    for (const [n, o, v] of [['VL',0,1],['VR',PI,1],['HL',PI,0],['HR',0,0]]) { const b = sch*.8 + land*.6; P.r(n, (v ? -b : -b*.9) + sch*(1 - wa)*sin(p + o)*.3 + st*(v ? -1 : 1)); P.r(n + '2', b*1.7 + st*.2); }
    P.r('huefte', 0, wa*sin(T*20)*.12, wa*sin(T*20)*.06); P.r('rumpf', sch*.1 + wa*.06 - st*.15); P.r('kopf', sch*.02 + st*.1); P.mv('kopf', 0, -sch*R.hh*.4, 0);
    P.luft = 4*flug*(1 - flug)*R.leg*1.1; P.mv('huefte', 0, 0, gl(u, .58, .72)*R.bl*.45*(1 - gl(u, .9, 1)));
    schwanz(P, T, R, { tempo: 3 + wa*5, weite: .2 + wa*.2, heben: .06 - st*.2 }); P.mund = st > .2 || land > .3 ? 1 : 0; P.auge = u > .78 ? 2 : 0;
    if (c.einmal(u > .72, 'satz')) c.ereignis('staub', 'kopf', 10);
  },
};

/* --- Erdmännchen: steht aufrecht, läuft auf vier Pfoten --- */
function vierPfoten(P, R, w) {
  P.r('rumpf', 1.36*w); P.r('kopf', -1.32*w); P.mv('kopf', 0, 0, -R.hh*.35*w); P.r('VL', -1.36*w); P.r('VR', -1.36*w); P.mv('VL', 0, 0, 1.5*w); P.mv('VR', 0, 0, 1.5*w);
}
const EM = {
  haende(P, a = 1) { for (const [n, q] of [['VL',1],['VR',-1]]) { P.r(n, -.5*a, 0, q*.16*a); P.r(n + '2', -.75*a, 0, q*.35*a); } },
  stehen(P, T, c, R) {
    atmen(P, T, R); EM.haende(P); const g = Math.floor(T*.7 + c.seed*3), z = hash(g, 3, 1)*2 - 1, z0 = hash(g - 1, 3, 1)*2 - 1, k = gl((T*.7 + c.seed*3) % 1, 0, .18), y = lerp(z0, z, k);
    P.r('kopf', sin(T*1.3)*.03, y*.8, 0); P.r('rumpf', -.02, y*.15, sin(T*.9)*.02); schwanz(P, T, R, { tempo: 1.2, weite: .1, heben: .06 });
  },
  laufen(P, T, c, R) {
    vierPfoten(P, R, 1); const f = lerp(2.5, 2, c.t), A = .55, p = TAU*T*f;
    [['HL',0],['VL',.25],['HR',.5],['VR',.75]].forEach(([n, o]) => { const q = p + o*TAU; P.r(n, sin(q)*A); P.r(n + '2', max(0, -cos(q))*A); });
    P.r('huefte', 0, sin(p)*.06, sin(p)*lerp(.1, .05, c.t)); P.r('kopf', sin(p*2)*.05, 0, 0);
    schwanz(P, T, R, { tempo: 6, weite: .14, heben: -.3 }); c.tempo = 4*A*R.al*f*.7; if (c.takt(f)) c.ereignis('staub', 'huefte', 1);
  },
  rennen(P, T, c, R) {
    vierPfoten(P, R, 1); const f = 3, A = .95, p = TAU*T*f;
    [['VL',0],['VR',.1],['HL',.5],['HR',.6]].forEach(([n, o]) => { const q = p + o*TAU; P.r(n, sin(q)*A); P.r(n + '2', max(0, -cos(q))*A); });
    P.r('rumpf', sin(p + 1)*.16); P.r('kopf', -sin(p + 1)*.16); P.luft = max(0, sin(p + 2.2))*R.al*.35; P.mund = 1;
    schwanz(P, T, R, { tempo: 12, weite: .1, heben: -.42 }); c.tempo = 4*A*R.al*f*.6; if (c.takt(f*2)) c.ereignis('staub', 'huefte', 2);
  },
  springen(P, T, c, R) {
    const u = (T % 1.1)/1.1, duck = puls(u, 0, .2, .24, .32), fl = clamp((u - .28)/.4), st = fl > 0 && fl < 1 ? sin(fl*PI) : 0, land = puls(u, .66, .7, .74, .92), b = duck + land*.8;
    P.luft = 4*fl*(1 - fl)*R.H*.5; for (const n of ['HL','HR']) { P.r(n, -b*.9 + st*.4); P.r(n + '2', b*1.5 + st*.4); }
    P.r('rumpf', b*.3 - st*.1); P.r('kopf', -b*.25); P.s('rumpf', 1 + b*.08, 1 - b*.1, 1); P.r('VL', -b*.3 - st*2.4, 0, -st*.3); P.r('VR', -b*.3 - st*2.4, 0, st*.3); EM.haende(P, 1 - st);
    schwanz(P, T, R, { tempo: 3, weite: .1, heben: .1 + st*.15 }); P.auge = st > .2 ? 2 : 0; P.mund = st > .2 ? 1 : 0; if (c.einmal(u > .68, 'l')) c.ereignis('staub', 'huefte', 4);
  },
  fressen(P, T, c, R) {
    atmen(P, T, R); const k = abs(sin(T*9)), u = (T % 4)/4, beiss = puls(u, .1, .2, .8, .9);
    for (const [n, q] of [['VL',1],['VR',-1]]) { P.r(n, -.95 - beiss*.35, 0, q*.28); P.r(n + '2', -.75 - beiss*.1, 0, q*.35); }
    P.mv('hand', 0, beiss*R.al*.25, -beiss*.6); P.r('kopf', .2 + beiss*.12 + k*.06*beiss, 0, 0); P.zeige.hand = 1; P.mund = beiss > .5 && k > .5 ? 1 : 0; P.auge = beiss > .8 && u > .5 ? 2 : 0;
    schwanz(P, T, R, { tempo: 2, weite: .2, heben: .06 }); if (beiss > .5 && c.takt(5)) c.ereignis('kruemel', 'hand', 1, 0xd98a2b);
  },
  trinken(P, T, c, R) {
    vierPfoten(P, R, 1); P.r('rumpf', .12); for (const n of ['VL','VR']) { P.r(n, -.55); P.r(n + '2', .8); } const k = sin(T*13); P.r('kopf', .5 + k*.04); P.mv('kopf', 0, -.4, -R.hh*.45); P.zeige.napf = 1; P.mund = k > 0 ? 1 : 0;
    schwanz(P, T, R, { tempo: 2, weite: .2, heben: -.1 }); if (c.takt(6)) c.ereignis('wasser', 'napf', 1);
  },
  sitzen(P, T, c, R) {
    atmen(P, T, R, 1.5); P.r('rumpf', -.16 + sin(T*.8)*.03); P.r('kopf', .12, sin(T*.6)*.3, sin(T*.8)*.08); for (const [n, q] of [['HL',-1],['HR',1]]) { P.r(n, -1.4, q*.35, 0); P.r(n + '2', .1); }
    P.r('VL', -.35, 0, .1); P.r('VR', -.35, 0, -.1); P.r('VL2', -.4, 0, .5); P.r('VR2', -.4, 0, -.5); schwanz(P, T, R, { tempo: 1.4, weite: .2, heben: .1 });
  },
  schlafen(P, T, c, R) {
    const b = sin(T*1.3); P.r('rumpf', 1.45); P.s('rumpf', 1 + b*.02, 1, 1 + b*.05); P.r('kopf', -1.25, 0, .12); P.mv('kopf', 0, -R.hh*.1, -R.hh*.1);
    P.r('VL', -2.95, 0, -.3); P.r('VR', -2.95, 0, .3); P.r('HL', 1.5, -.3); P.r('HR', 1.5, .3); for (let i = 0; i < R.schwanz; i++) P.r('sw' + i, i ? 0 : .1, .45); P.auge = 1; if (c.takt(.9)) c.ereignis('zzz', 'kopf', 1);
  },
  freuen(P, T, c, R) {
    const p = T*10, h = abs(sin(p*.5)); P.luft = h*R.leg*.7; P.r('huefte', 0, 0, sin(p*.5)*.1); P.r('rumpf', 0, sin(p*.5)*.2, 0); P.r('kopf', -.1, 0, sin(p*.5)*.2);
    P.r('VL', -2.7 + sin(p)*.3, 0, -.4); P.r('VR', -2.7 - sin(p)*.3, 0, .4); schwanz(P, T, R, { tempo: 14, weite: .3 }); P.auge = 2; P.mund = 1; if (c.takt(2.2)) c.ereignis('herz', 'kopf', 1);
  },
  spezial(P, T, c, R) { // Wache halten: hoch auf die Zehen, scannen, Warnruf
    const u = (T % 6)/6, g = Math.floor(u*8), zi = [0, 1, 1, -1, -1, .5, 0, 0][g], vo = [0, 0, 1, 1, -1, -1, .5, 0][g], y = lerp(vo, zi, gl((u*8) % 1, 0, .2)), ruf = puls(u, .74, .77, .94, .97);
    P.s('rumpf', .96, 1.07, .96); P.r('rumpf', -.04, y*.3); P.r('kopf', -.06 - ruf*.2, y*.85); P.luft = 0; P.r('HL2', .35); P.r('HR2', .35); P.r('HL', -.2); P.r('HR', -.2);
    P.r('VL', -.12, 0, .05); P.r('VR', -.12, 0, -.05); if (g > 0 && g < 5) { P.r('VR', -2.1, 0, .25); P.r('VR2', -1.1, 0, -.9); }
    P.mund = ruf > .5 && sin(T*22) > 0 ? 1 : 0; schwanz(P, T, R, { tempo: 2, weite: .05, heben: .05 }); if (ruf > .5 && c.takt(5)) c.ereignis('ruf', 'kopf', 1);
  },
};

/* --- Pinguin --- */
const PG = {
  fluegel(P, a, v = 0) { P.r('VL', v, 0, -a); P.r('VR', v, 0, a); },
  stehen(P, T, c, R) {
    atmen(P, T, R, 1.4); const g = sin(T*.5 + c.seed); P.r('kopf', sin(T*1.1)*.04, glatt(.3, .7, abs(g))*Math.sign(g)*.6, sin(T*.8)*.07); P.r('huefte', 0, 0, sin(T*.9)*.03);
    const z = sin(T*.7 + c.seed*5) > .86 ? abs(sin(T*14))*.5 : 0; PG.fluegel(P, .1 + z);
  },
  laufen(P, T, c, R) { // watscheln
    const f = lerp(2, 1.45, c.t), p = TAU*T*f, w = lerp(.2, .14, c.t); P.r('huefte', 0, sin(p)*.12, sin(p)*w); P.r('rumpf', .05); P.r('kopf', 0, -sin(p)*.1, -sin(p)*w*.8);
    P.r('HL', max(0, -sin(p))*-.75 + .1); P.r('HR', max(0, sin(p))*-.75 + .1); PG.fluegel(P, .38 + sin(p*2)*.08, sin(p)*.12); P.luft = abs(sin(p))*R.leg*.14; c.tempo = f*R.r*.95; if (c.takt(f*2)) c.ereignis('staub', 'huefte', 1);
  },
  rennen(P, T, c, R) {
    const p = TAU*T*3, w = .13; P.r('huefte', 0, sin(p)*.12, sin(p)*w); P.r('rumpf', .34); P.r('kopf', -.3, 0, -sin(p)*w); P.r('HL', -sin(p)*.9); P.r('HR', sin(p)*.9);
    PG.fluegel(P, .95 + sin(p*2)*.25, .5); P.luft = abs(sin(p))*R.leg*.35; P.r('kiefer', .35); c.tempo = R.r*3.3; if (c.takt(6)) c.ereignis('staub', 'huefte', 2);
  },
  springen(P, T, c, R) {
    const u = (T % 1.2)/1.2, duck = puls(u, 0, .2, .24, .32), fl = clamp((u - .28)/.38), st = fl > 0 && fl < 1 ? sin(fl*PI) : 0, land = puls(u, .64, .68, .72, .9), b = duck + land*.8;
    P.luft = 4*fl*(1 - fl)*R.H*.38; P.s('rumpf', 1 + b*.08 - st*.03, 1 - b*.12 + st*.05, 1 + b*.08 - st*.03); P.r('rumpf', duck*.14); P.r('HL', st*.8); P.r('HR', st*.8);
    PG.fluegel(P, .2 + st*(1.2 + sin(T*40)*.4) + duck*.1, -duck*.4); P.auge = st > .2 ? 2 : 0; P.r('kiefer', st*.4); if (c.einmal(u > .66, 'l')) c.ereignis('staub', 'huefte', 5);
  },
  fressen(P, T, c, R) { // Fisch fällt in den Schnabel
    const u = (T % 2.6)/2.6, auf = puls(u, .05, .2, .52, .58), faellt = clamp((u - .2)/.34), kau = u > .6 ? abs(sin(T*12)) : 0; P.r('kopf', -auf*.75 + kau*.05); P.r('kiefer', auf*.6 + kau*.25); P.r('rumpf', -auf*.08);
    PG.fluegel(P, .15 + auf*.35 + (u > .6 ? abs(sin(T*10))*.5 : 0)); P.zeige.hand = u > .12 && u < .55 ? 1 : 0; P.mv('hand', 0, (1 - faellt*faellt)*R.H*.5 - 5.5, -faellt*R.bl*.4 - 1); P.r('hand', -1.3*faellt, 0, 0);
    P.auge = u > .62 ? 2 : 0; if (c.einmal(u > .56, 'f')) c.ereignis('wasser', 'kiefer', 3); atmen(P, T, R);
  },
  trinken(P, T, c, R) {
    const u = (T % 3)/3, w = puls(u, .02, .2, .42, .6), h = puls(u, .56, .7, .85, .98); P.zeige.napf = 1; P.r('rumpf', w*.85); P.r('kopf', -w*.4 - h*.6); P.r('kiefer', w*.25 + h*.2); P.mv('huefte', 0, 0, -w*2); PG.fluegel(P, .15 + w*.5, w*.4);
    if (w > .9 && c.takt(8)) c.ereignis('wasser', 'napf', 1); P.auge = h > .5 ? 2 : 0;
  },
  sitzen(P, T, c, R) { atmen(P, T, R, 1.6); P.r('rumpf', -.2 + sin(T*.8)*.03); P.r('kopf', .16, sin(T*.6)*.3, sin(T*.9)*.1); P.r('HL', -1.3, -.3); P.r('HR', -1.3, .3); PG.fluegel(P, .3 + sin(T*1.6)*.06); },
  schlafen(P, T, c, R) {
    const b = sin(T*1.2); P.r('rumpf', 1.42); P.s('rumpf', 1 + b*.02, 1, 1 + b*.04); P.r('kopf', -1.3, 0, .16); P.mv('kopf', 0, 0, -1); P.r('HL', 1.3); P.r('HR', 1.3); PG.fluegel(P, .55 + b*.03, 0); P.auge = 1; if (c.takt(.8)) c.ereignis('zzz', 'kopf', 1);
  },
  freuen(P, T, c, R) {
    const p = T*10, h = abs(sin(p*.5)); P.luft = h*R.leg*.8; P.r('huefte', 0, sin(p*.25)*.35, sin(p*.5)*.12); P.r('kopf', -.15, 0, sin(p*.5)*.18); P.r('kiefer', .4); PG.fluegel(P, 1.1 + sin(p*1.5)*.6); P.r('HL', -h*.3); P.r('HR', -h*.3); P.auge = 2; if (c.takt(2.2)) c.ereignis('herz', 'kopf', 1);
  },
  spezial(P, T, c, R) { // Bauchrutschen
    P.r('rumpf', 1.5 + sin(T*3)*.03); P.r('kopf', -1.3 + sin(T*3)*.05); P.r('huefte', 0, sin(T*1.7)*.12, sin(T*2.2)*.1); PG.fluegel(P, 1.0 + sin(T*9)*.22, .2); P.r('HL', 1.35 + sin(T*18)*.35); P.r('HR', 1.35 - sin(T*18)*.35);
    P.r('kiefer', .4); P.auge = 2; c.tempo = R.r*4.2; if (c.takt(14)) c.ereignis('schnee', 'huefte', 2);
  },
};


/* =====================================================================
   TIER
   ===================================================================== */
const v1 = new THREE.Vector3(), v2 = new THREE.Vector3();
let zaehler = 0;
class Tier {
  constructor(art, o = {}) {
    if (!ARTEN[art]) throw new Error('Unbekannte Tierart: ' + art);
    this.art = art; this.daten = ARTEN[art]; this.stufe = clamp(o.stufe || 1, 1, 10); this.fell = o.fell || 0; this.weiblich = !!o.weiblich; this.gr = (o.gr || 1)*(o.weiblich ? KLEINER : 1); this.seed = o.seed === undefined ? hash(++zaehler, 5, 9)*10 : o.seed;
    this.gruppe = new THREE.Group(); this.gruppe.userData.tier = this; this.fx = o.partikel || null; this.beiEreignis = null;
    this.anim = 'stehen'; this.zeit = this.seed; this.alt = null; this.blend = 1; this.pop = 1; this.tempo = 0; this.flags = {}; this.acc = {};
    this._bauen();
  }
  _bauen() {
    if (this.M) this.M.n--; const M = this.M = modell(this.art, this.stufe, this.fell, this.weiblich), alt = this.netz; M.n++;
    if (alt) { this.gruppe.remove(alt); alt.skeleton.dispose(); }
    this.bones = M.knochen.map(k => { const b = new THREE.Bone(); b.name = k.name; return b; });
    const n = this.netz = new THREE.SkinnedMesh(M.geo, stoff());
    M.knochen.forEach((k, i) => { const e = k.eltern < 0 ? null : M.knochen[k.eltern]; (e ? this.bones[k.eltern] : n).add(this.bones[i]); k.lokal = e ? [k.pos[0]-e.pos[0], k.pos[1]-e.pos[1], k.pos[2]-e.pos[2]] : k.pos; });
    n.bind(new THREE.Skeleton(this.bones, M.inv), new THREE.Matrix4());
    n.castShadow = n.receiveShadow = true; const bs = M.geo.boundingSphere; n.boundingSphere = new THREE.Sphere(bs.center.clone(), bs.radius*1.7);
    this.gruppe.add(n); this.P = new Pose(M); this.Q = new Pose(M); this.alt = null; this.blend = 1; this._pose(0);
  }
  /* Höhe des Tiers in Welteinheiten */
  get hoehe() { return this.daten.hoehe * GROESSE[this.stufe-1] * this.gr; }
  /* Halbe Standfläche in Welteinheiten, z. B. für Abstände im Gehege */
  get radius() { const R = this.M.R; return (R.bl ? R.bl*.62 : R.r*1.3) * this.M.mass * this.gr; }
  setStufe(s, effekt = true) { s = clamp(Math.round(s), 1, 10); if (s === this.stufe) return this; this.stufe = s; this._bauen(); if (effekt) { this.pop = 0; this._ereignis('funken', 'rumpf', 26); } return this; }
  setFell(f) { if (f !== this.fell) { this.fell = clamp(f, 0, this.daten.felle.length - 1); this._bauen(); } return this; }
  spiele(name, o = {}) {
    if (!ANIM[name]) throw new Error('Unbekannte Animation: ' + name);
    if (name !== this.anim) { this.alt = { anim: this.anim, zeit: this.zeit }; this.blend = 0; this.anim = name; this.zeit = name === 'stehen' ? this.seed : 0; this.flags = {}; this.acc = {}; }
    this.danach = o.dauer ? { t: o.dauer, n: o.danach || 'stehen' } : null; return this;
  }
  streicheln() { this._ereignis('herz', 'kopf', 3); return this.spiele('freuen', { dauer: 2.2 }); }
  _ereignis(typ, knochen, anzahl, farbe) {
    let p; const M = this.M;
    if (knochen === 'spitze' && M.R.spitze) { const s = M.R.spitze; p = v1.set(s[1], s[2], s[3]).applyMatrix4(this.bones[s[0]].matrixWorld); }
    else { const b = this.bones[M.idx[knochen] === undefined ? M.idx.kopf : M.idx[knochen]]; p = v1.setFromMatrixPosition(b.matrixWorld); if (typ === 'staub' || typ === 'schnee') p.y = this.gruppe.getWorldPosition(v2).y + .05; if (typ === 'herz' || typ === 'zzz' || typ === 'ruf' || typ === 'stern') p.y += M.R.hh*1.9*M.mass; if (knochen === 'kiefer') p.y -= M.mass*2; }
    const dir = typ === 'feuer' && knochen === 'spitze' ? new THREE.Vector3(0, -.25, 1).transformDirection(this.bones[M.R.spitze[0]].matrixWorld) : null;
    if (this.fx) this.fx.spruehe(typ, p, anzahl, farbe, this.hoehe, dir); if (this.beiEreignis) this.beiEreignis(typ, p.clone(), this);
  }
  _anim(P, name, T, echt, dt) {
    const M = this.M, R = M.R, S = this; P.leer();
    const c = { t: M.t, seed: this.seed, art: this.art, ele: this.art === 'elefant', tempo: 0,
      ereignis: (a, b, n, f) => { if (echt) S._ereignis(a, b, n, f); },
      takt: hz => { if (!echt || !dt) return false; const k = 'h' + hz.toFixed(1); S.acc[k] = (S.acc[k] || 0) + dt*hz; if (S.acc[k] >= 1) { S.acc[k] %= 1; return true; } return false; },
      einmal: (b, k) => { if (!echt) return false; const w = S.flags[k]; S.flags[k] = b; return b && !w; } };
    const dino = DINOS.includes(this.art);
    const fabel = FABEL.includes(this.art), neu = NEU.includes(this.art);
    if (neu && name === 'spezial') neuSpezial(this.art, P, T, c, R); else if (fabel && name === 'spezial') fabelSpezial(this.art, P, T, c, R); else if (dino && R.art === 'vier' && name === 'spezial') dinoSpezial(this.art, P, T, c, R); else ({ vier: VB, steh: EM, vogel: PG, zwei: ZB })[R.art][name](P, T, c, R);
    if (dino || this.art === 'giraffe') dinoExtra(this.art, name, P, T, c, R); if (fabel) fabelExtra(this.art, name, P, T, c, R); if (name !== 'freuen') ohren(P, T, this.seed, R, c.ele);
    if (c.ele && !['fressen','trinken','spezial','freuen','rennen','schlafen','springen'].includes(name)) ruessel(P, T, R, ruhe);
    if (echt) this.tempo = c.tempo * M.mass * this.gr; return P;
  }
  _pose(dt) {
    const M = this.M, P = this._anim(this.P, this.anim, this.zeit, true, dt); let w = 1, Q;
    if (this.alt && this.blend < 1) { w = glatt(0, 1, this.blend); Q = this._anim(this.Q, this.alt.anim, this.alt.zeit, false, 0); }
    const a = P.a, q = Q && Q.a, zeig = w > .5 || !Q ? P : Q;
    for (let i = 0; i < P.n; i++) {
      const j = i*9, b = this.bones[i], l = M.knochen[i].lokal, g = o => q ? lerp(q[j+o], a[j+o], w) : a[j+o];
      b.rotation.set(g(0), g(1), g(2)); b.position.set(l[0] + g(3), l[1] + g(4), l[2] + g(5)); b.scale.set(g(6), g(7), g(8));
    }
    // Gesicht und Requisiten umschalten
    const I = M.idx, an = (n, v) => { if (I[n] !== undefined) this.bones[I[n]].scale.setScalar(v ? 1 : .0001); };
    let auge = zeig.auge; const bl = (this.zeit*.9 + this.seed*3.7) % 3.6; if (!auge && (bl < .13 || (bl > .3 && bl < .4 && this.seed % 1 > .5))) auge = 1;
    an('augeA', auge === 0); an('augeZ', auge === 1); an('augeF', auge === 2); an('mundZ', !zeig.mund); an('mundA', zeig.mund);
    for (const n of ['napf', 'futter', 'hand']) an(n, zeig.zeige[n]);
    const luft = Q ? lerp(Q.luft, P.luft, w) : P.luft, pop = this.pop < 1 ? 1 + sin(this.pop*PI*3)*.22*(1 - this.pop) : 1;
    const gm = M.mass*this.gr; this.netz.scale.set(gm*(2 - pop), gm*pop, gm*(2 - pop));
    // Boden finden: tiefster Kontaktpunkt steht auf y = 0
    const h = this.bones[I.huefte]; this.gruppe.updateWorldMatrix(true, false); this.netz.updateMatrixWorld(true);
    const inv = v2.setFromMatrixPosition(this.netz.matrixWorld).y, sk = v1.setFromMatrixScale(this.netz.matrixWorld).y; let tief = 1e9;
    for (const k of M.R.kontakt) { const e = this.bones[k[0]].matrixWorld.elements; tief = min(tief, (e[1]*k[1] + e[5]*k[2] + e[9]*k[3] + e[13] - inv)/sk); }
    h.position.y += luft - tief; h.updateMatrixWorld(true);
  }
  update(dt) {
    dt = min(dt, .1); this.zeit += dt; if (this.alt) { this.alt.zeit += dt; this.blend += dt/.28; if (this.blend >= 1) this.alt = null; } if (this.pop < 1) this.pop = min(1, this.pop + dt/.7);
    if (this.danach && (this.danach.t -= dt) <= 0) { const n = this.danach.n; this.danach = null; this.spiele(n); }
    if (this.hirn) this.hirn(dt); this._pose(dt); return this;
  }
  /* Einfaches Eigenleben: schlendern, fressen, spielen, schlafen. bereich: {x, z, r} */
  lebe(bereich) {
    if (!bereich) { this.hirn = null; return this; }
    const G = this.gruppe, rnd = Math.random; let ziel = null, rest = .5 + rnd()*2;
    this.hirn = dt => {
      if (this.danach) return;
      if (ziel) {
        const dx = ziel.x - G.position.x, dz = ziel.z - G.position.z, d = Math.hypot(dx, dz); let dr = Math.atan2(dx, dz) - G.rotation.y; dr = ((dr + PI) % TAU + TAU) % TAU - PI;
        G.rotation.y += clamp(dr, -2.4*dt, 2.4*dt); const v = this.tempo*(abs(dr) > 1 ? .35 : 1)*dt; G.position.x += sin(G.rotation.y)*v; G.position.z += cos(G.rotation.y)*v; rest -= dt;
        if (d < .25 || rest < 0) { ziel = null; rest = 1 + rnd()*2; this.spiele('stehen'); } return;
      }
      if ((rest -= dt) > 0) return; const w = rnd();
      if (w < .5) { const a = rnd()*TAU, r = sqrt(rnd())*max(0, bereich.r - this.radius); ziel = { x: bereich.x + cos(a)*r, z: bereich.z + sin(a)*r }; rest = 9; this.spiele(w < .36 ? 'laufen' : this.art === 'pinguin' && w < .44 ? 'spezial' : 'rennen'); }
      else if (w < .62) this.spiele('fressen', { dauer: 5 + rnd()*3 }); else if (w < .7) this.spiele('trinken', { dauer: 4.4 }); else if (w < .78) this.spiele('sitzen', { dauer: 4 + rnd()*4 }); else if (w < .84) this.spiele('schlafen', { dauer: 8 + rnd()*6 });
      else if (w < .92) this.spiele('springen', { dauer: this.daten.hoehe > 3 ? 1.5 : 3 }); else this.spiele(this.art === 'pinguin' ? 'freuen' : 'spezial', { dauer: 4 }); rest = .6 + rnd()*1.6;
    }; return this;
  }
  trifft(strahl) { const b = this.M.geo.boundingSphere; v1.set(0, this.hoehe*.5, 0).add(this.gruppe.getWorldPosition(v2)); return strahl.intersectsSphere(new THREE.Sphere(v1, max(this.hoehe*.62, this.radius*1.15))); }
  entfernen() { if (this.gruppe.parent) this.gruppe.parent.remove(this.gruppe); this.netz.skeleton.dispose(); if (this.M.n > 0) this.M.n--; }
}

/* ---------- Partikel (Würfel + Pixelzeichen) ---------- */
class Partikel {
  constructor(scene, max_ = 320) {
    this.n = max_; this.w = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 1, 1), new THREE.MeshLambertMaterial(), max_); this.w.frustumCulled = false; this.w.instanceMatrix.setUsage(THREE.DynamicDrawUsage); scene.add(this.w);
    this.p = Array.from({ length: max_ }, () => ({ l: 0 })); this.i = 0; this.o = new THREE.Object3D(); this.c = new THREE.Color(); for (let i = 0; i < max_; i++) this.w.setColorAt(i, this.c);
    const bild = (z, f) => { const k = document.createElement('canvas'); k.width = z[0].length; k.height = z.length; const x = k.getContext('2d'); z.forEach((r, j) => [...r].forEach((q, i) => { if (f[q]) { x.fillStyle = f[q]; x.fillRect(i, j, 1, 1); } })); const t = new THREE.CanvasTexture(k); t.magFilter = t.minFilter = THREE.NearestFilter; t.generateMipmaps = false; t.colorSpace = THREE.SRGBColorSpace; return t; };
    const T = { herz: bild(['.RR..RR.','RWRRRRRR','RWRRRRRR','RRRRRRRR','.RRRRRR.','..RRRR..','...RR...'], { R: '#ff4f7b', W: '#ffd0dc' }), zzz: bild(['ZZZZZ','...Z.','..Z..','.Z...','ZZZZZ'], { Z: '#ffffff' }), ruf: bild(['RR','RR','RR','RR','..','RR'], { R: '#ffdf4a' }), stern: bild(['...S...','...S...','SSSWSSS','.SSSSS.','..SSS..','.SS.SS.','S.....S'], { S: '#ffd23e', W: '#fff6c4' }) };
    this.z = Array.from({ length: 24 }, () => { const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: T.herz, transparent: true, depthWrite: false })); s.visible = false; scene.add(s); return { s, l: 0 }; }); this.T = T; this.zi = 0;
  }
  spruehe(typ, pos, n = 1, farbe, g = 1.5, dir = null) {
    const r = () => Math.random() - .5, m = Math.pow(g, .8);
    if (this.T[typ]) { for (let i = 0; i < n; i++) { const q = this.z[this.zi++ % this.z.length]; q.s.material.map = this.T[typ]; q.s.visible = true; q.l = q.L = typ === 'ruf' ? .5 : 1.6; q.g = (typ === 'ruf' ? .16 : .24)*m; q.typ = typ; q.s.position.set(pos.x + r()*.5*m*(n > 1 ? 1.6 : .5), pos.y + r()*.2, pos.z + r()*.5*m); q.ph = Math.random()*6; } return; }
    const A = { staub: [0xe8d7b5, .5, .7, .5, -1], schnee: [0xffffff, .8, 1.4, .45, -4], kruemel: [farbe || 0xffffff, .7, .8, .34, -6], wasser: [0x7fd4ff, .7, 1, .34, -6], dusche: [0x8adcff, 1.1, 1.1, .6, -5], funken: [0xffe066, .9, 2.4, .6, -1.5], feuer: [0xff8a2a, .6, .7, .6, 2.2], regenbogen: [0xffffff, 1.1, 1.5, .5, -1.2], geist: [0x7fd8ff, 1.4, .35, .55, 1.1] }[typ] || [0xffffff, .6, 1, .5, -3];
    for (let i = 0; i < n; i++) { const p = this.p[this.i++ % this.n], s = A[2]*m; p.l = p.L = A[1]*(.7 + Math.random()*.6); p.x = pos.x + r()*.25*m; p.y = pos.y + (typ === 'funken' ? r()*g*.8 : 0); p.z = pos.z + r()*.25*m; p.vx = r()*s*2; p.vy = (typ === 'dusche' ? 1.5 + Math.random()*1.4 : typ === 'staub' ? .4 + Math.random()*.4 : .6 + Math.random()*1.3)*(typ === 'kruemel' ? .5 : 1); p.vz = r()*s*2; if (dir) { const v = 2.3*m; p.l = p.L = .55 + Math.random()*.25; p.vx = dir.x*v + r()*.7*m; p.vy = dir.y*v + .2 + r()*.5; p.vz = dir.z*v + r()*.7*m; } if (typ === 'geist') p.vy = .25 + Math.random()*.3; p.g = A[4]; p.s = .1*A[3]*m*2*(.6 + Math.random()*.7); this.c.setHex(typ === 'feuer' ? [0xffd23e, 0xff8a2a, 0xff4a2a, 0xfff0a0][i % 4] : typ === 'regenbogen' ? [0xff6f8f, 0xffb84a, 0xfff07a, 0x7fe08f, 0x6fc4ff, 0xb48cff][Math.floor(Math.random()*6)] : typ === 'geist' ? [0x7fd8ff, 0xc8f2ff, 0x5a9cff][i % 3] : typ === 'funken' ? [0xffe066, 0xffffff, 0xff9ec4, 0x8ff0e0][i % 4] : typ === 'dusche' && i % 3 === 0 ? 0xe6faff : A[0]); this.w.setColorAt((this.i - 1) % this.n, this.c); }
    this.w.instanceColor.needsUpdate = true;
  }
  update(dt) {
    const o = this.o; this.p.forEach((p, i) => { if (p.l > 0) { p.l -= dt; p.vy += p.g*dt; p.x += p.vx*dt; p.y += p.vy*dt; p.z += p.vz*dt; if (p.y < .03 && p.vy < 0) { p.y = .03; p.vy = 0; p.vx *= .8; p.vz *= .8; } } const s = p.l > 0 ? p.s*min(1, p.l/p.L*2) : 0; o.position.set(p.x || 0, p.l > 0 ? p.y : -99, p.z || 0); o.scale.setScalar(s || .0001); o.updateMatrix(); this.w.setMatrixAt(i, o.matrix); }); this.w.instanceMatrix.needsUpdate = true;
    for (const q of this.z) { if (q.l <= 0) { q.s.visible = false; continue; } q.l -= dt; const a = q.l/q.L; q.s.position.y += dt*(q.typ === 'ruf' ? .2 : .5); q.s.position.x += sin(q.ph + q.l*4)*dt*.22; const e = q.g*min(1, (1 - a)*6); q.s.scale.set(e*(q.typ === 'ruf' ? .4 : 1), e, 1); q.s.material.opacity = min(1, a*2.5); }
  }
}

/* Kopie der Spielwerte einer Stufe: Besucherwert, Futter pro Tag, Minuten bis zur nächsten Stufe, Verkaufspreis */
function werte(art, stufe, fell = 0) {
  const A = ARTEN[art], i = stufe - 1, sel = [1, 1.6, 2.6][fell], suess = [1.5, 1.4, 1.25, 1.05, .95, .95, 1, 1.15, 1.45, 2.4][i];
  return { stufe, name: STUFEN[i], neu: A.stufen[i], hoehe: +(A.hoehe*GROESSE[i]).toFixed(2), besucher: Math.round(A.besucher*suess*sel), futter: Math.max(1, Math.round(A.frisst*GROESSE[i]**2)), minuten: WACHSZEIT[i], wert: Math.round(A.kosten*(.5 + i*.28)*sel/10)*10 };
}
g.ZooTiere = { version: 3, klasse, hoehe: hoeheVon, baumeister, raeumeAuf, ARTEN, STUFEN, ANIM, WACHSZEIT, erstelle: (a, o) => new Tier(a, o), Partikel, werte, modell,
  /* Baukasten zum Weiterbauen (Deko, neue Tiere) */
  bau: { Bau, Netz, voxel, pixelbild, E, R, C, mix, hash, rausch, stoff } };
})(typeof window !== 'undefined' ? window : globalThis);
