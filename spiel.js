/* Spiel – Hauptcharakter steuern, Tiere fangen, abliefern, ausstellen
   Braucht insel.js, figur.js, zootiere.js. Wird von index.html einmal je Insel gebaut:

   const spiel = SpielTeil.baue({ w, welt, cam, canvas, ton, melde, daten, ... });
   spiel.tiere            // alle Tiere: art, name, stufe, w (Weibchen), gr (Wuchs), hoch (Meter), status 'wild' | 'last' | 'station' | 'zoo'
                          // Wilde kommen und gehen: jeder Bereich hat Plätze, auf denen immer wieder neue auftauchen
   spiel.starte()         // steuern beginnen, spiel.ende() zurück zur Karte
   spiel.update(dt)       // jeden Frame
   spiel.sichere()        // Spielstand: Aussehen, Ort, Tiere
   Figur und Tiere laufen als Einheitsvektor n mit Blickrichtung f über die Kugel, siehe w.geh.
*/
(function (g) {
'use strict';
const T3 = g.THREE, Z = g.ZooTiere, F = g.Figur, B = g.Bauten, { hash } = Z.bau;
const { PI, sin, cos, abs, min, max, hypot, floor, round, sqrt, exp, atan2, random } = Math, TAU = PI*2;
const clamp = (v, a = 0, b = 1) => v < a ? a : v > b ? b : v, lerp = (a, b, t) => a + (b - a)*t, glatt = (a, b, v) => { v = clamp((v - a)/(b - a)); return v*v*(3 - 2*v); };
const V3 = (x = 0, y = 0, z = 0) => new T3.Vector3(x, y, z);
const MAXLAST = 3, WURF = 17;
// Netze bis zum Fang, Fluchttempo in m/s, wehrt es sich?
const WESEN = { rotpanda: [1, 5.5], erdmaennchen: [1, 6.5], pinguin: [1, 4.5], zebra: [2, 9], tiger: [2, 8.5, 1], loewe: [2, 8.5, 1], giraffe: [2, 8], gorilla: [2, 6.5, 1], eisbaer: [3, 6.5, 1], elefant: [3, 5.5],
  raptor: [2, 9, 1], stego: [2, 5.5], ankylo: [3, 4.8], triceratops: [3, 6.5], brachio: [3, 6], spino: [3, 7, 1], trex: [3, 7.5, 1], kitsune: [2, 8.5], phoenix: [2, 7.5], einhorn: [2, 9.5], greif: [2, 8.5], drache: [3, 8, 1] };
// Wie oft ein freier Platz in der Wildnis welche Gruppe würfelt. Gibt es die Gruppe in dem Bereich nicht, bleibt der Platz erst mal leer.
const CHANCE = { fabel: .022, dino: .178, zoo: .8 };
const STUFE = [0, 5, 8, 10, 12, 14, 16, 17, 15, 3]; // Gewichte für Stufe 1 bis 10: Neugeborene streunen nicht allein, Legenden sind rar
const PLATZ = { klein: [1.7, 2], mittel: [2.65, 3], gross: [9, 4] }; // bis zu welcher Größe der ausgewachsenen Art, wie viele Tiere
const GEHEGE_FUER = h => h <= PLATZ.klein[0] ? 'klein' : h <= PLATZ.mittel[0] ? 'mittel' : 'gross';

function baue(o) {
  const { w, welt, cam, ton, melde } = o, R = w.R, d0 = o.daten || {}, sp = { an: false, aktiv: false, zu: 'wagen', tiere: [], film: null, figurAuf: false, gezaehlt: new Set(d0.gezaehlt || []), gefangen: { ...d0.gefangen }, schuld: d0.schuld | 0, punkte: d0.punkte | 0 };
  // Wachstum kostet Punkte: jedes abgelieferte Tier 1, eine neue Art 3. Jeder Schritt kostet mehr als der davor.
  const KOSTEN = n => 4 + n; sp.wachsInfo = () => { const n = w.wuchs + sp.schuld; return n >= g.Insel.MAXW ? null : { p: sp.punkte, n: KOSTEN(n) }; };
  const wurzel = new T3.Group(); welt.add(wurzel); sp.wurzel = wurzel; const stoff = new T3.MeshLambertMaterial({ vertexColors: true });
  let aus = F.sauber(d0.figur); const ich = F.person(stoff), auto = F.wagen(stoff); ich.kleide(aus); auto.lackiere(aus); wurzel.add(auto.gruppe); ich.gruppe.scale.setScalar(.95);

  /* ---------- Rechnen auf der Kugel ---------- */
  const a1 = V3(), a2 = V3(), a3 = V3(), a4 = V3(), m4 = new T3.Matrix4(), q1 = new T3.Quaternion(), q2 = new T3.Quaternion(), K0 = V3();
  const nach = (x, z) => w.punkt(x, z, 0).normalize(), tang = (v, n) => v.addScaledVector(n, -v.dot(n)).normalize();
  const bogen = (a, b) => a.angleTo(b)*R, boden = n => { const [x, z] = w.flach(n); return w.hoeheG(x, z); };
  const dreheF = (f, n, w_) => f.applyQuaternion(q1.setFromAxisAngle(n, w_)), winkel = (f, n, d) => atan2(a4.crossVectors(f, d).dot(n), f.dot(d));
  const richtung = (von, zu, aus_) => tang(aus_.copy(zu).sub(von), von);
  const versetzt = (n, f, vor, seit, r) => { r.copy(n).addScaledVector(f, vor/R); if (seit) r.addScaledVector(a4.crossVectors(n, f), seit/R); return r.normalize(); };
  function stell(gr, n, f, h, vor, seit) { // aufrichten, auf Wunsch mit Neigung zum Gelände
    if (!vor) { a1.copy(f); a2.copy(n); } else { const t = -.9, H = (v, s) => max(t, boden(versetzt(n, f, v, s, a3))); a1.copy(f).multiplyScalar(vor*2).addScaledVector(n, H(vor, 0) - H(-vor, 0)).normalize(); a2.crossVectors(n, f).multiplyScalar(seit*2).addScaledVector(n, H(0, seit) - H(0, -seit)); a2.crossVectors(a1, a2).normalize(); }
    a3.crossVectors(a2, a1).normalize(); a1.crossVectors(a3, a2); q2.setFromRotationMatrix(m4.makeBasis(a3, a2, a1)); gr.position.copy(n).multiplyScalar(R + h); return q2; }
  const frei = (n, opt) => { const [x, z] = w.flach(n); return w.passt(x, z, opt); };
  /* Ein Schritt mit Anstoßen und Entlangrutschen. Gibt den Anteil zurück, der geklappt hat. */
  const p1 = V3(), p2 = V3(), f1 = V3();
  function schritt(o, m, opt) { const drin = !frei(o.n, opt), h = max(boden(o.n), opt.tief - .3), vz = m < 0 ? -1 : 1; const geht = r => { f1.copy(o.f).multiplyScalar(vz); if (r) dreheF(f1, o.n, r); for (const s of opt.breit ? [0, opt.breit, -opt.breit] : [0]) { versetzt(o.n, f1, abs(m) + opt.vor, s, p1); if (!frei(p1, opt)) return false; } versetzt(o.n, f1, abs(m) + opt.vor, 0, p1); return boden(p1) - h < opt.steig; };
    for (const r of drin ? [null] : [0, .5, -.5, 1.05, -1.05]) if (r === null || geht(r)) { const f2 = p2.copy(o.f); if (r) dreheF(f2, o.n, r*1); const c = abs(r || 0) > .9 ? .4 : r ? .7 : 1; w.geh(o.n, f2, m*c); if (r) { o.f.copy(f2); dreheF(o.f, o.n, -r*(opt.folgt ? .82 : 1)); } else o.f.copy(f2); tang(o.f, o.n); return c; } return 0; }

  /* ---------- Startplätze ---------- */
  const auf = (d, x, z, fx, fz) => d && d.length === 6 ? { n: V3(d[0], d[1], d[2]).normalize(), f: tang(V3(d[3], d[4], d[5]), V3(d[0], d[1], d[2]).normalize()), v: 0 } : (() => { const n = nach(x, z); return { n, f: tang(nach(x + fx, z + fz).sub(n), n), v: 0 }; })();
  const W = sp.wagen = auf(d0.wagen, 0, 33.5, 0, -1), I = sp.ich = auf(d0.ich, 2, 33, 0, 1); sp.zu = d0.zu === 'fuss' ? 'fuss' : 'wagen'; if (!frei(W.n, WO())) Object.assign(W, auf(null, 0, 33.5, 0, -1)); let lenk = 0, stoss = 0, wasserT = 0;
  function WO() { return { tief: -1.25, vor: 1.9, breit: .95, steig: 2.1, zoo: true, folgt: true }; }
  const WAGEN = WO(), FUSS = { tief: -.7, vor: .45, breit: 0, steig: 1.2, zoo: true, folgt: true }, WILD = { tief: -.3, vor: .8, breit: 0, steig: 2.2, zoo: false };
  const akt = () => sp.zu === 'wagen' ? W : I;

  /* ---------- Tiere ---------- */
  const wahl = (L, g) => { let n = 0; for (const x of L) n += g(x); n *= random(); for (const x of L) if ((n -= g(x)) < 0) return x; return L[L.length - 1]; };
  const wuchs = () => +(1 + (random() + random() - 1)*.17).toFixed(3); // die meisten mittel, wenige sehr klein oder sehr groß
  function neuesTier(art, n, q = {}) { const A = Z.ARTEN[art], [k, v, bo] = WESEN[art] || [2, 7], st = clamp(q.stufe || 5, 1, 10), kraft = clamp(round(k*(.55 + .1*st)), 1, 4), gr = q.gr || 1, w_ = !!q.w;
    const T = { art, name: A.name, biom: A.biom, klasse: Z.klasse(art), stufe: st, w: w_, gr, fell: q.fell || 0, hoch: Z.hoehe(art, st, gr, w_), status: 'wild', geh: null, kraft, energie: kraft, v0: v*(.75 + .05*st), bos: bo && st > 3, heim: n.clone(), n: n.clone(), f: tang(V3(random() - .5, .1, random() - .5), n), zu: 'ruhe', t: random()*3, puste: 1, matt: 0, leben: 0, rest: 0, tier: null, halt: null, netz: null }; sp.tiere.push(T); return T; }
  sp.titel = T => T.name + ', ' + (T.w ? 'Weibchen' : 'Männchen'); sp.meter = T => (T.hoch < 1 ? T.hoch.toFixed(2) : T.hoch.toFixed(1)).replace('.', ',') + ' m';

  /* ---------- Wildnis: jeder Bereich hat Plätze, und auf jedem taucht immer wieder ein Tier auf, das dort lebt ---------- */
  const ZAHM = { ...WILD, zoo: true }, BIOME = {}; for (const art in Z.ARTEN) (BIOME[Z.ARTEN[art].biom] = BIOME[Z.ARTEN[art].biom] || []).push(art);
  const plaetze = sp.plaetze = [], felder = {};
  const platzOk = (n, biom, o_ = WILD) => { const [x, z] = w.flach(n); if (w.region(x, z) !== biom || w.hoehe(x, z) > 7) return false; for (const [p, q] of [[0,0],[4,0],[-4,0],[0,4],[0,-4]]) if (!w.passt(x + p, z + q, o_) || abs(w.hoehe(x + p, z + q) - w.hoehe(x, z)) > 2) return false; return true; };
  function vermesse() { // Wie groß ist jeder Bereich? Danach richtet sich, wie viele Tiere dort Platz haben
    const zahl = {}; for (const b in BIOME) { zahl[b] = 0; felder[b] = []; } const H = w.H, RQ = R*PI/2; for (let k = 1; k < H.length; k += 3) { if (H[k] <= 0) continue; const [x, z] = w.mitte(k), u = x > 500 ? x - 1000 : x; if (u*u + z*z > RQ*RQ) continue; const b = w.region(x, z), L = felder[b]; if (!L) continue; const n = ++zahl[b]; if (L.length < 500) L.push(k); else { const i = floor(random()*n); if (i < 500) L[i] = k; } }
    for (const b in BIOME) { const soll = zahl[b] ? clamp(round(3.4 + zahl[b]*3/1500), 4, 26) : 0; let da = 0; for (const q of plaetze) if (q.biom === b) da++; for (; da < soll; da++) plaetze.push({ biom: b, T: null, t: random()*12 }); } }
  function findeOrt(biom, fern) { // zufällige freie Stelle im Bereich, nicht vor der Nase des Spielers und nicht auf einem anderen Tier
    const L = felder[biom]; if (!L || !L.length) return null; for (const o_ of [WILD, ZAHM]) for (const [ab, um] of [[fern, 11], [fern*.6, 5]]) for (let i = 0; i < 70; i++) { const [x, z] = w.mitte(L[floor(random()*L.length)]), n = nach(x, z); if (bogen(n, akt().n) < ab || !platzOk(n, biom, o_)) continue; if (sp.tiere.some(T => T.status === 'wild' && bogen(T.heim, n) < um)) continue; return { n, zahm: o_ === ZAHM }; } return null; }
  function wuerfle(q, fern, leise) {
    const z = random(), kl = z < CHANCE.fabel ? 'fabel' : z < CHANCE.fabel + CHANCE.dino ? 'dino' : 'zoo', L = BIOME[q.biom].filter(a => Z.klasse(a) === kl); if (!L.length) { q.t = 60 + random()*80; return; }
    const da = {}; for (const p of plaetze) if (p.T && p.biom === q.biom) da[p.T.art] = (da[p.T.art] || 0) + 1; const art = wahl(L, a => 1/(1 + 3*(da[a] || 0))), o_ = findeOrt(q.biom, fern); if (!o_) { q.t = 15; return; }
    const T = q.T = neuesTier(art, o_.n, { stufe: 1 + wahl([0,1,2,3,4,5,6,7,8,9], i => STUFE[i]), w: random() < .5, gr: wuchs() }); T.zahm = o_.zahm ? ZAHM : null; T.leben = (kl === 'zoo' ? 260 : 340) + random()*300; if (!leise && kl === 'fabel' && sp.an) { melde('Fabelwesen gesichtet: ' + T.name); ton('frei'); } }
  const frei_ = T => { for (const q of plaetze) if (q.T === T) { q.T = null; q.t = 18 + random()*25; } };
  const schlaf = T => { netzAb(T); if (T.tier) { T.tier.entfernen(); T.tier = null; } if (T.halt) { if (T.halt.parent) T.halt.parent.remove(T.halt); T.halt = null; } };
  const weg_ = T => { frei_(T); schlaf(T); T.status = 'weg'; sp.tiere.splice(sp.tiere.indexOf(T), 1); };
  function wildnis(dt, blick) { for (const q of plaetze) { if (q.T) { const T = q.T; if ((T.leben -= dt) < 0 && T.status === 'wild' && !T.fl && T !== sp.spur && (!sp.aktiv || bogen(T.n, akt().n) > 68) && (!wurzel.visible || bogen(T.n, blick) > 68)) { weg_(T); q.t = 2 + random()*6; } } else if ((q.t -= dt) < 0) wuerfle(q, sp.aktiv ? 64 : 20); } }
  sp.neueWildnis = () => { for (const T of sp.tiere.filter(T => T.status === 'wild' && !T.fl)) weg_(T); for (const q of plaetze) if (!q.T) wuerfle(q, 22, true); sp.spur = null; o.geaendert(); };
  sp.wilde = art => sp.tiere.filter(T => T.status === 'wild' && !T.fl && T.art === art).sort((a, b) => bogen(a.n, akt().n) - bogen(b.n, akt().n));
  sp.freilassen = T => { if (T.status !== 'station' && T.status !== 'zoo') return; weg_(T); o.geaendert(); };
  /* Wird aus der Heimat eines wilden Tiers Zoo, zieht es in die nächste freie Gegend, die zu ihm passt. */
  sp.zieheUm = () => { const weg = []; for (const T of sp.tiere) { if (T.status !== 'wild' || T.fl || T.zahm || !w.imZoo(...w.flach(T.heim))) continue; const o_ = findeOrt(T.biom, 0); if (!o_) continue; T.zahm = o_.zahm ? ZAHM : null; if (o_.zahm) continue; T.heim.copy(o_.n); T.n.copy(o_.n); tang(T.f, T.n); T.zu = 'ruhe'; T.t = 1; T.h = undefined; weg.push(T.name); } return weg; };

  /* Figuren entstehen erst, wenn ein Tier in die Nähe kommt, in kleinen Häppchen, damit die Fahrt nicht ruckelt */
  sp.wecke = T => { if (T.tier) return; T.tier = Z.erstelle(T.art, { stufe: T.stufe, fell: T.fell, weiblich: T.w, gr: T.gr }); T.halt = new T3.Group(); T.halt.add(T.tier.gruppe); T.halt.visible = false; T.h = undefined; T.tier.beiEreignis = typ => { if (!T.halt) return; if (T.halt.visible && typ === 'staub' && random() < .3) { const [x, z] = w.flach(T.n); w.staub(x, z, 1); } if (typ === 'herz') herz(T); }; wurzel.add(T.halt); if (T.status === 'wild' && bogen(T.n, akt().n) < 62) T.tier.pop = 0; if (T.froh) { T.froh = 0; T.tier.spiele('freuen', { dauer: 2.4 }); } };
  let weckT = 0, meister = null;
  function weckLauf(dt, blick, weit) { const SICHT = max(95, weit + 15); if ((weckT -= dt) < 0) { weckT = .3; let b = null, bd = SICHT; for (const T of sp.tiere) { if (T.status === 'station') { if (T.tier) schlaf(T); continue; } const d = T.status === 'last' ? 0 : bogen(T.n, blick); if (T.tier) { if (d > SICHT + 30 && !T.fl) schlaf(T); } else if (d < bd) { bd = d; b = T; } } if (meister) { if (!sp.tiere.includes(meister.T)) meister = null; } else if (b) meister = { T: b, b: Z.baumeister(b.art, b.stufe, b.fell, b.w) }; else Z.raeumeAuf(30); }
    if (meister && meister.b.schritt(4)) { if (sp.tiere.includes(meister.T)) sp.wecke(meister.T); meister = null; weckT = 0; } }
  sp.anfang = () => { const L = sp.tiere.filter(T => T.status !== 'station').map(T => [T.status === 'last' ? -1 : bogen(T.n, akt().n), T]).filter(q => q[0] < 110).sort((a, b) => a[0] - b[0]); return L.slice(0, 12).map(q => q[1]); };
  const herz = T => { const [x, z] = w.flach(T.n); for (let i = 0; i < 3; i++) w.staub(x, z, 1, i % 2 ? 0xff4f7b : 0xff9ec4, { br: 1.6, auf: 4 + T.tier.hoehe*1.6, g: -3, v: .8, l: 1.3, s: .26 }); };
  const gehegeVon = T => T.geh && w.gehege().find(q => abs(q.x - T.geh[0]) < .6 && abs(q.z - T.geh[1]) < .6) || null;
  function insGehege(T) { const q = gehegeVon(T); if (!q) { T.status = 'station'; T.geh = null; return; } T.gg = q; const r = random()*TAU; T.n.copy(nach(q.x + sin(r)*q.w*.18, q.z + cos(r)*q.d*.18)); T.f.copy(tang(V3(random() - .5, .1, random() - .5), T.n)); T.zu = 'ruhe'; T.t = 1; }
  sp.pruefeGehege = () => { let n = 0; for (const T of sp.tiere) if (T.status === 'zoo') { const q = gehegeVon(T); if (!q) { T.status = 'station'; T.geh = T.gg = null; schlaf(T); n++; } else T.gg = q; } return n; };
  /* Wer wohnt wo: Gehege werden über ihre Mitte erkannt */
  const wohntIn = (t, q) => t.status === 'zoo' && t.geh && abs(t.geh[0] - q.x) < .6 && abs(t.geh[1] - q.z) < .6;
  sp.bewohner = q => sp.tiere.filter(t => wohntIn(t, q));
  sp.plaetzeIn = q => PLATZ[q.art] ? PLATZ[q.art][1] : 0;
  sp.passtIn = (T, q) => q.biom === T.biom && PLATZ[q.art] && Z.ARTEN[T.art].hoehe <= PLATZ[q.art][0];
  sp.platzListe = T => w.gehege().filter(q => sp.passtIn(T, q) && !wohntIn(T, q) && sp.bewohner(q).length < sp.plaetzeIn(q));
  sp.platzFuer = T => sp.platzListe(T)[0] || null;
  sp.gehegeArt = T => GEHEGE_FUER(Z.ARTEN[T.art].hoehe);
  sp.gehegeVon = T => T.status === 'zoo' ? gehegeVon(T) : null;
  const freu = T => { if (T.tier) T.tier.spiele('freuen', { dauer: 2.4 }); else T.froh = 1; };
  sp.ausstellen = (T, q) => { q = q || sp.platzFuer(T); if (!q || !sp.passtIn(T, q)) return false; T.status = 'zoo'; T.geh = [q.x, q.z]; insGehege(T); T.h = undefined; freu(T); o.geaendert(); return true; };
  sp.umsetzen = (T, q) => sp.ausstellen(T, q);
  sp.zurStation = T => { if (T.status !== 'zoo') return; T.status = 'station'; T.geh = T.gg = null; schlaf(T); o.geaendert(); };
  /* Ein Gehege ist umgezogen: die Bewohner kommen mit, an dieselbe Stelle im neuen Gehege */
  sp.zieheGehege = (b, ax, az) => { for (const T of sp.tiere) if (T.status === 'zoo' && T.geh && abs(T.geh[0] - ax) < .6 && abs(T.geh[1] - az) < .6) { T.geh = [b.x, b.z]; insGehege(T); T.h = undefined; freu(T); } };
  for (const t of d0.tiere || []) { if (!Z.ARTEN[t[0]] || t[1] === 'wild') continue; const alt = t.length < 5, T = neuesTier(t[0], akt().n, { stufe: t[3] || 5, w: alt ? random() < .5 : t[4], gr: t[5], fell: t[6] }); T.status = ['last', 'station', 'zoo'].includes(t[1]) ? t[1] : 'station'; T.geh = t[2] || null; if (alt && !sp.gefangen[T.art]) sp.gefangen[T.art] = 1; if (T.status === 'zoo') insGehege(T); }
  vermesse(); for (const t of d0.wild || []) { const A = Z.ARTEN[t[0]], q = A && plaetze.find(q => q.biom === A.biom && !q.T); if (!q) continue; const n = nach(t[5], t[6]); const frei1 = platzOk(n, A.biom); if (!frei1 && !platzOk(n, A.biom, ZAHM)) continue; q.T = neuesTier(t[0], n, { stufe: t[1], w: t[2], gr: t[3], fell: t[4] }); q.T.zahm = frei1 ? null : ZAHM; q.T.leben = t[7] || 200; }
  { const neu = !(d0.wild && d0.wild.length); for (const q of plaetze) if (!q.T) neu ? wuerfle(q, 14, true) : q.t = random()*60; }
  const last = () => sp.tiere.filter(T => T.status === 'last'); sp.last = last; sp.MAXLAST = MAXLAST;
  function aufLadung() { last().forEach((T, i) => { const p = auto.last[i % 3]; if (T.halt && T.halt.parent !== p) { p.add(T.halt); T.halt.position.set(0, 0, 0); T.halt.quaternion.identity(); T.halt.rotation.y = [2.6, 3.5, 3][i % 3]; T.halt.scale.setScalar(min(1, 1.05/T.tier.hoehe, .62/T.tier.radius)); T.halt.visible = true; T.tier.spiele('sitzen'); } }); }

  /* Bewegung eines Tiers: Ruhe, Schlendern, Flucht, Angriff */
  const ANIM = ['stehen', 'stehen', 'fressen', 'sitzen', 'stehen', 'spezial'];
  const imGehege = (T, n) => { const [x, z] = w.flach(n), q = T.gg, r = T.tier.radius + .7; return abs(x - q.x) < q.w/2 - r && abs(z - q.z) < q.d/2 - r; };
  function tierLauf(T, dt, dich, dN) {
    const zoo = T.status === 'zoo', t = T.tier; T.t -= dt; T.matt = max(0, T.matt - dt); let v = 0, zielw = null;
    if (!zoo && dich && T.zu !== 'angriff' && T.zu !== 'flucht' && dN < (sp.zu === 'wagen' ? 13 : 6.5) && T.matt < 1) { T.zu = 'flucht'; T.t = 4 + random()*2; T.quer = (random() - .5)*1.4; ruf(T); }
    if (T.zu === 'flucht') { richtung(akt().n, T.n, a1); tang(a1, T.n); const fern = bogen(T.n, T.heim); if (fern > 34) { richtung(T.n, T.heim, a2); a1.addScaledVector(a2, min(2, (fern - 34)*.12)); tang(a1, T.n); } dreheF(a1, T.n, T.quer + sin(T.t*2.3)*.45); zielw = a1; T.puste = max(0, T.puste - dt*.17); v = T.v0*(T.matt ? .3 : T.puste < .12 ? .5 : 1); if (T.t < 0) { if (dN < 20) { T.t = 2 + random()*2; T.quer = (random() - .5)*1.8; } else { T.zu = 'ruhe'; T.t = 1; } } }
    else if (T.zu === 'angriff') { richtung(T.n, akt().n, a1); zielw = a1; v = T.v0*1.25; if (dN < 3 && sp.zu === 'wagen') { W.v = -9; stoss = 1; ton('rumms'); melde(T.name + ' wehrt sich!'); T.zu = 'flucht'; T.t = 3; T.quer = 0; } else if (T.t < 0) { T.zu = 'flucht'; T.t = 3; T.quer = .4; } }
    else { T.puste = min(1, T.puste + dt*.25); if (T.zu === 'gehen') { const z = richtung(T.n, T.ort, a1); zielw = z; v = 1.5 + t.hoehe*.25; if (bogen(T.n, T.ort) < .8 || T.t < 0) { T.zu = 'ruhe'; T.t = 2 + random()*4; } }
      else if (T.t < 0) { const q = random(); if (q < .55) { const a = random()*TAU; if (zoo) T.ort = nach(T.gg.x + (random() - .5)*(T.gg.w - 4), T.gg.z + (random() - .5)*(T.gg.d - 4)); else { T.ort = versetzt(T.heim, tang(V3(sin(a), .3, cos(a)), T.heim), 3 + random()*9, 0, V3()); } T.zu = 'gehen'; T.t = 7; } else { T.zu = 'ruhe'; T.t = 3 + random()*4; const n = ANIM[floor(random()*ANIM.length)]; if (!t.danach) t.spiele(n); } } }
    if (zielw) { const dr = winkel(T.f, T.n, zielw); dreheF(T.f, T.n, clamp(dr, -4.5*dt, 4.5*dt)); tang(T.f, T.n); const m = v*dt*(abs(dr) > 1.4 ? .4 : 1);
      if (zoo) { p1.copy(T.n); f1.copy(T.f); w.geh(p1, f1, m); if (imGehege(T, p1) || !imGehege(T, T.n)) { T.n.copy(p1); T.f.copy(f1); } else { T.zu = 'ruhe'; T.t = .6; } } else { const c = schritt(T, m, T.zahm || WILD); if (!c) { dreheF(T.f, T.n, (T.quer > 0 ? 1 : -1)*2.2*dt*3); T.quer = (T.quer || .5) + (T.quer > 0 ? 1 : -1)*dt*2; if (T.zu === 'gehen') T.t = -1; } }
      const n = v > 3.2 ? 'rennen' : 'laufen'; if (t.anim !== n && !t.danach) t.spiele(n); } else if (/laufen|rennen/.test(t.anim)) t.spiele('stehen');
  }
  const ruf = T => { ton('huch'); const [x, z] = w.flach(T.n); w.staub(x, z, 3, 0xffdf4a, { auf: 5 + T.tier.hoehe, g: -6, s: .24 }); };
  function tierBild(T, dt, mal) { // Pose immer aufrecht rechnen, dann auf die Kugel stellen
    const H = T.halt, p = H.parent, s = H.scale.x; H.position.set(0, 0, 0); H.quaternion.identity(); H.scale.setScalar(1); wurzel.add(H); T.tier.update(dt*mal); if (p !== wurzel) p.add(H); H.scale.setScalar(s); }

  /* ---------- Netz ---------- */
  const netzG = F.netzGeo(), haube = F.haubeGeo(), netze = []; let pause = 0, wurfT = 0; const spurF = V3();
  const neuNetz = () => { const m = new T3.Mesh(netzG, stoff); m.castShadow = true; wurzel.add(m); return m; };
  const netzAb = T => { if (T.netz) { T.netz.parent && T.netz.parent.remove(T.netz); T.netz = null; } };
  sp.zielTier = () => { let b = null, bd = WURF; for (const T of sp.tiere) if (T.status === 'wild' && T.tier && !T.fl) { const d = bogen(T.n, W.n); if (d < bd) { bd = d; b = T; } } return b; };
  sp.werfe = () => { if (sp.zu !== 'wagen' || pause > 0 || sp.film) return; if (last().length >= MAXLAST) { melde('Die Ladefläche ist voll. Ab zur Auffangstation!'); ton('nein'); return; } pause = .75; wurfT = .45; const T = sp.zielTier(), z = V3(); let dauer = .55;
    if (T) { const d = bogen(T.n, W.n); dauer = .28 + d/34; const v = T.zu === 'flucht' || T.zu === 'angriff' ? T.v0*(T.matt ? .3 : T.puste < .12 ? .5 : 1) : T.zu === 'gehen' ? 1.8 : 0; versetzt(T.n, T.f, v*dauer*.9, 0, z); } else { versetzt(W.n, W.f, 12, 0, z); melde('Kein Tier in Reichweite. Fahr näher ran.'); }
    netze.push({ m: neuNetz(), a: W.n.clone(), b: z, t: 0, dauer }); ton('wurf'); };
  function netzLauf(dt) { for (let i = netze.length - 1; i >= 0; i--) { const q = netze[i]; q.t += dt; const u = min(1, q.t/q.dauer); p1.copy(q.a).lerp(q.b, u).normalize(); const h = lerp(boden(q.a) + 2, boden(q.b) + .6, u) + sin(u*PI)*3.2; q.m.position.copy(p1).multiplyScalar(R + h); q.m.quaternion.setFromUnitVectors(K0.set(0, 1, 0), p1).multiply(q1.setFromAxisAngle(K0, q.t*9)); q.m.scale.setScalar(.35 + u*1.15); if (u < 1) continue;
      netze.splice(i, 1); let T = null, bd = 99; for (const t of sp.tiere) if (t.status === 'wild' && t.tier && !t.fl) { const d = bogen(t.n, q.b) - t.tier.radius; if (d < bd) { bd = d; T = t; } } const [x, z] = w.flach(q.b);
      if (T && bd < 1.9) { T.energie--; netzAb(T); T.netz = q.m; q.m.geometry = haube; w.staub(x, z, 8, 0xfff4d8); ton('treffer'); if (T.energie <= 0) fang(T); else { T.matt = 2.4; T.zu = T.bos && random() < .75 ? 'angriff' : 'flucht'; T.t = T.zu === 'angriff' ? 4 : 5; T.quer = (random() - .5)*2; T.puste = 1; melde(T.energie === 1 ? 'Getroffen! Noch ein Netz.' : 'Getroffen! Noch ' + T.energie + ' Netze.'); } } else { wurzel.remove(q.m); w.staub(x, z, 4); if (T && bd < 12) melde('Daneben!'); } }
    for (const T of sp.tiere) if (T.netz && T.status === 'wild') { const s = T.tier.radius*1.15 + .25; T.netz.scale.set(s, T.tier.hoehe*1.08, s); T.netz.position.copy(T.n).multiplyScalar(R + boden(T.n)); T.netz.quaternion.setFromUnitVectors(K0.set(0, 1, 0), T.n); if (!T.fl && !T.matt) netzAb(T); } }
  function fang(T) { T.fl = { t: 0, n: T.n.clone() }; T.zu = 'fest'; T.tier.spiele('sitzen'); melde(sp.titel(T) + ' gefangen!'); ton('fang'); if (navigator.vibrate) try { navigator.vibrate(60); } catch (e) {} }
  function fangLauf(T, dt) { const q = T.fl; q.t += dt; if (q.t < .7) return; const u = min(1, (q.t - .7)/.7); netzAb(T); T.n.copy(q.n).lerp(W.n, u).normalize(); T.luft = sin(u*PI)*4 + u*1.4; T.halt.scale.setScalar(lerp(1, .5, u)); if (u >= 1) { T.fl = null; T.luft = 0; T.status = 'last'; T.energie = T.kraft; frei_(T); sp.gefangen[T.art] = (sp.gefangen[T.art] || 0) + 1; aufLadung(); ton('ein'); o.geaendert(); o.hud(); if (last().length >= MAXLAST) setTimeout(() => melde('Ladefläche voll. Ab zur Auffangstation!'), 1500); } }

  /* ---------- Auffangstation ---------- */
  sp.station = () => { let b = null, bd = 1e9; for (const q of w.bauten) if (q.art === 'station' && q.fertig) { const d = bogen(nach(q.x, q.z), akt().n); if (d < bd) { bd = d; b = q; } } return b; };
  function liefern() { const L = last(); if (!L.length || sp.zu !== 'wagen' || sp.film) return; const b = sp.station(); if (!b || bogen(nach(b.x, b.z), W.n) > 11.5) return; let neu = 0; for (const T of L) { T.status = 'station'; schlaf(T); if (!sp.gezaehlt.has(T.art)) { sp.gezaehlt.add(T.art); neu++; } } w.staub(b.x, b.z, 26, 0xffc93d, { br: 8, v: 3 }); ton('frei'); let mehr = 0; if (w.wuchs + sp.schuld < g.Insel.MAXW) { sp.punkte += L.length + neu*2; while (w.wuchs + sp.schuld < g.Insel.MAXW && sp.punkte >= KOSTEN(w.wuchs + sp.schuld)) { sp.punkte -= KOSTEN(w.wuchs + sp.schuld); sp.schuld++; mehr++; } } else sp.punkte = 0;
    const wi = sp.wachsInfo(); melde((L.length === 1 ? L[0].name + ' ist in der Auffangstation' : L.length + ' Tiere sind in der Auffangstation') + (mehr ? '. Die Insel wächst!' : wi ? '. Wachstum ' + wi.p + '/' + wi.n : '')); o.geaendert(); o.hud(); if (mehr) schuldT = 1.2; } let schuldT = 1.5; // Wachstum, das noch aussteht, auch nach dem Neuladen

  /* ---------- Die Insel wächst: Kamera fliegt hoch, Land steigt aus dem Meer ---------- */
  sp.wachse = n => { if (sp.film) return; sp.schuld = max(0, sp.schuld - n); const r = w.wachse(n); if (!r) { sp.schuld = 0; melde('Dein ganzer Planet ist schon Land'); return; } vermesse(); const N = akt().n, s = hypot(N.x, N.z) || 1, c = clamp(r.bis - 120, 0, 330)/R; a1.set(N.x/s*sin(c), cos(c), N.z/s*sin(c)); a2.set(N.x/s*cos(c), -sin(c), N.z/s*cos(c)); w.welle.value = r.von; sp.film = { t: 0, ...r, alt: sp.an, n }; sp.an = false; o.filmStart(a1, a2); };
  function filmLauf(dt) { const q = sp.film; q.t += dt; const u = glatt(1.5, 5.2, q.t); if (!q.gut) w.welle.value = lerp(q.von, q.bis, u); if (u > 0 && u < 1) { w.neu = true; if (!q.ton || q.t - q.ton > .22) { q.ton = q.t; ton('land'); } } if (u >= 1 && !q.gut) { q.gut = 1; w.welle.value = 1e4; w.neu = true; melde(w.wuchs === 15 ? 'Geschafft! Deine Insel bedeckt den ganzen Planeten' : 'Deine Insel ist gewachsen: ' + sp.prozent() + '\u00a0% vom Planeten' + (q.neu.length ? '. Neu: ' + (q.neu.length > 3 ? q.neu[0] + ' und ' + (q.neu.length - 1) + ' weitere' : q.neu.join(', ')) : '')); ton('frei'); } if (q.t > 7.8) { sp.film = null; sp.an = q.alt && sp.aktiv; o.filmEnde(); } }
  sp.prozent = () => round((1 - cos(min(PI, w.radius()/R)))/2*100);

  /* ---------- Steuern ---------- */
  const stick = sp.stick = { x: 0, y: 0 }, kF = V3(0, 0, 1), D = V3(), kn = V3(), kz = V3(); let kd = 46, kh = 1, kZoom = 1; kF.copy(W.f).multiplyScalar(-1); sp.zoom = f => { kZoom = clamp(kZoom*f, .62, 1.7); };
  sp.starte = () => { sp.an = sp.aktiv = true; kF.copy(akt().f).multiplyScalar(-1); tang(kF, akt().n); spurNeu(); w.neu = true; };
  sp.ende = () => { sp.an = sp.aktiv = false; stick.x = stick.y = 0; w.loch.z = 0; W.v = 0; o.geaendert(); };
  sp.nahWagen = () => sp.zu === 'fuss' && bogen(I.n, W.n) < 4.6;
  sp.wechsel = weit => { if (sp.zu === 'wagen') { for (const s of weit ? [3.4, -3.4] : [2.1, -2.1]) { versetzt(W.n, W.f, -.2, s, p1); if (frei(p1, FUSS) || s < 0) { I.n.copy(p1); break; } } I.f.copy(W.f); tang(I.f, I.n); W.v = 0; sp.zu = 'fuss'; } else if (sp.nahWagen()) { sp.zu = 'wagen'; } else { // weit weg: Wagen kommt angerollt
      versetzt(I.n, I.f, 0, 2.2, p1); if (!frei(p1, WAGEN)) { melde('Hier kann der Wagen nicht stehen'); ton('nein'); return; } W.n.copy(p1); W.f.copy(I.f); tang(W.f, W.n); W.v = 0; const [x, z] = w.flach(W.n); w.staub(x, z, 14, 0xe8d7b5, { br: 3 }); } ton('ein'); o.hud(); o.geaendert(); };
  sp.rufen = () => { let n = 0; for (const T of sp.tiere) if (T.status === 'zoo' && T.halt && T.halt.visible && bogen(T.n, I.n) < 16) { richtung(T.n, I.n, T.f); T.tier.streicheln(); n++; } winkT = 1.4; ton(n ? 'frei' : 'klick'); return n; }; let winkT = 0;
  w.spielerNah = q => { const n = akt().n; return (q.a*n.x + q.c*n.y + q.e*n.z) > cos(9/R); };
  function fahren(dt) {
    const l = sp.film || sp.figurAuf ? 0 : min(1, hypot(stick.x, stick.y)); let dr = 0; if (l > .08) { a2.crossVectors(W.n, kF); D.copy(a2).multiplyScalar(stick.x).addScaledVector(kF, stick.y); tang(D, W.n); dr = winkel(W.f, W.n, D); } const nass = boden(W.n) < -.35, vm = (nass ? 6 : 15)*l*(abs(dr) > 1.9 ? .25 : 1 - min(.55, abs(dr)*.38)), v0 = W.v;
    W.v += clamp(vm - W.v, -(l ? 16 : 12)*dt, (W.v < 0 ? 26 : 10)*dt); lenk += (clamp(dr*1.6, -1, 1) - lenk)*min(1, dt*9); if (l > .08) dreheF(W.f, W.n, clamp(dr, -1, 1)*min(1, dt*(abs(W.v) < 3 ? 4.6 : 3.4))); tang(W.f, W.n);
    const weg = W.v*dt; if (abs(weg) > 1e-4) { const [x, z] = w.flach(versetzt(W.n, W.f, 1.2*Math.sign(weg), 0, p1)); const n = w.umfahren(x, z, 1.45); if (n >= .9) { W.v *= .88; ton('holz', .08); } const c = schritt(W, weg, WAGEN); if (!c) { if (abs(W.v) > 7) { ton('rumms', .3); stoss = .6; } W.v *= W.v > 7 ? -.25 : .2; } else if (c < 1) W.v *= 1 - dt*1.6; }
    auto.fahre(dt, W.v, l ? clamp(dr*1.6, -1, 1) : 0, clamp((W.v - v0)/dt/10, -1.5, 1)); if (abs(W.v) > 3 && random() < dt*abs(W.v)*1.5) { const [x, z] = w.flach(versetzt(W.n, W.f, -1.7, (random() - .5)*1.8, p1)); w.staub(x, z, 1, nass ? 0xbfeeff : o.staubFarbe(x, z), nass ? { auf: 4, s: .3 } : { auf: 1.6, g: -2, s: .4 }); } if (nass && abs(W.v) > 1) { if ((wasserT -= dt) < 0) { wasserT = .3; ton('platsch', .1); } }
    o.motor(sp.an && sp.zu === 'wagen' ? .25 + abs(W.v)/15 : 0); }
  function laufen(dt) {
    const l = sp.film || sp.figurAuf ? 0 : min(1, hypot(stick.x, stick.y)); winkT -= dt; if (l > .08) { a2.crossVectors(I.n, kF); D.copy(a2).multiplyScalar(stick.x).addScaledVector(kF, stick.y); tang(D, I.n); dreheF(I.f, I.n, clamp(winkel(I.f, I.n, D), -11*dt, 11*dt)); tang(I.f, I.n); winkT = 0; }
    I.v += ((l > .08 ? l*6.2 : 0) - I.v)*min(1, dt*10); if (I.v > .15 && !schritt(I, I.v*dt, FUSS)) I.v *= .5; ich.pose(sp.figurAuf ? figurPose > 0 ? 'winken' : 'stehen' : winkT > 0 ? 'winken' : I.v > 3.6 ? 'rennen' : I.v > .3 ? 'gehen' : 'stehen', dt, I.v); o.motor(0); }
  let figurPose = 0; sp.dreheFigur = w_ => { dreheF(kF, (sp.zeigWagen ? W : I).n, -w_); };
  sp.hoehe = () => kh;
  sp.kamera = (dt, auge, ziel) => { // folgt weich, dreht sich langsam hinter die Fahrtrichtung
    const A = sp.figurAuf && sp.zeigWagen ? W : akt(), v = abs(A.v), l = hypot(stick.x, stick.y), wa = sp.zu === 'wagen'; tang(kF, A.n); if (sp.figurAuf) { const q = sp.zeigWagen ? 2 : 1; if (sp.figurDa !== q) { sp.figurDa = q; kF.copy(A.f); dreheF(kF, A.n, q > 1 ? .75 : -.35); tang(kF, A.n); } } else if (v > .8 && l > .1) { D.copy(A.f).multiplyScalar(-1); const q = winkel(kF, A.n, D); dreheF(kF, A.n, sin(clamp(q, -PI/1.02, PI/1.02))*min(1, dt*(wa ? 1.5 : 1))*min(1, v/7)*(abs(q) > 2.6 ? .2 : 1)); } tang(kF, A.n);
    const zd = sp.figurAuf ? sp.zeigWagen ? 22 : 9.5 : (wa ? 45 + v*.5 : 29)*kZoom; kd = auge.d; kd = exp(lerp(Math.log(kd), Math.log(zd), 1 - exp(-dt*(kd > 120 ? 2.6 : 4)))); auge.d = kd; versetzt(A.n, A.f, sp.figurAuf ? 0 : clamp(A.v, -3, 15)*.32, 0, kz); if (kn.lengthSq() < .1 || kn.angleTo(kz)*R > 30) { w.punkt(auge.x, auge.z, 0, kn).normalize(); } kn.lerp(kz, 1 - exp(-dt*(kn.angleTo(kz)*R > 30 ? 4 : 9))).normalize(); tang(a1.copy(kF), kn); o.setzN(auge, kn, a1); Object.assign(ziel, { x: auge.x, z: auge.z, yaw: auge.yaw, d: max(40, min(90, kd)) }); kh = max(0, boden(A.n)) + (sp.figurAuf ? .95 : .8); stoss = max(0, stoss - dt*2.2);
    return (sp.figurAuf ? sp.zeigWagen ? .42 : .2 : lerp(wa ? .82 : .74, .95, glatt(60, 200, kd))) + (stoss ? sin(stoss*40)*.012*stoss : 0); };
  function guckloch() { if (!sp.an) { w.loch.z = 0; return; } if (sp.figurAuf && sp.zeigWagen) { w.loch.z = 0; return; } const A = akt(), px = o.pixel(); a1.copy(A.n).multiplyScalar(R + max(0, boden(A.n)) + 1); const t = a1.distanceTo(cam.position); a2.copy(a1).project(cam); w.lochH.value = a1.length() + 2.8; const r = (sp.zu === 'wagen' ? 5.2 : 3.4)/(t*Math.tan(cam.fov*PI/360)*2)*px[1]; w.loch.set((a2.x + 1)/2*px[0], (a2.y + 1)/2*px[1], r, t - (sp.zu === 'wagen' ? 2.6 : 1.2)); }

  /* ---------- Spur: Pfeil zum nächsten Ziel ---------- */
  sp.spur = null; function spurNeu() { let b = null, bd = 1e9; for (const T of sp.tiere) if (T.status === 'wild' && !T.fl) { const d = bogen(T.n, akt().n)*(sp.gezaehlt.has(T.art) ? 1 : .6); if (d < bd) { bd = d; b = T; } } sp.spur = b; } // neue Arten gehen vor
  sp.spurWeiter = () => { const L = [], da = new Set(); for (const T of sp.tiere.filter(T => T.status === 'wild' && !T.fl).sort((a, b) => bogen(a.n, akt().n) - bogen(b.n, akt().n))) if (!da.has(T.art)) { da.add(T.art); L.push(T); } const i = L.findIndex(T => sp.spur && T.art === sp.spur.art); sp.spur = L.length ? L[(i + 1) % L.length] : null; }; // von jeder Art das nächste
  sp.spurInfo = () => { const A = akt(), voll = last().length, st = sp.station(); if (sp.spur && sp.spur.status !== 'wild' || !sp.spur) spurNeu(); let n, name; if (voll >= MAXLAST || voll && !sp.spur) { if (!st) return { name: 'Bau eine Auffangstation', d: -1, w: 0, bau: true }; n = nach(st.x, st.z); name = 'Auffangstation'; } else if (sp.spur) { n = sp.spur.n; name = sp.titel(sp.spur); } else return null; richtung(A.n, n, a1); tang(a2.copy(kF).multiplyScalar(-1), A.n); return { name, d: round(bogen(A.n, n)), w: -winkel(a2, A.n, a1) }; };

  /* ---------- Aussehen ---------- */
  sp.aus = () => ({ ...aus }); sp.kleide = a => { aus = F.sauber(a); ich.kleide(aus); auto.lackiere(aus); figurPose = 1.3; o.geaendert(); };
  sp.figur = an => { sp.figurAuf = an; sp.figurDa = 0; if (an) { if (sp.zu === 'wagen') { sp.vorFigur = 'wagen'; sp.wechsel(true); W.v = 0; } if (!sp.an) sp.starte(); figurPose = 1.2; } else if (sp.vorFigur) { sp.zu = 'wagen'; sp.vorFigur = null; } w.neu = true; };

  /* ---------- Jeden Frame ---------- */
  let liefT = 0, hudT = 0;
  sp.update = (dt, auge, blick) => {
    if (sp.film) filmLauf(dt); else if (sp.schuld && sp.an && !sp.figurAuf && (schuldT -= dt) < 0) sp.wachse(sp.schuld); pause -= dt; wurfT -= dt; figurPose -= dt; const fern = auge.d > 300; wurzel.visible = !fern || !!sp.film && auge.d < 420;
    if (sp.aktiv) { if (sp.zu === 'wagen') { fahren(dt); ich.pose(wurfT > 0 ? 'werfen' : 'sitzen', dt, lenk); } else { laufen(dt); W.v = 0; auto.fahre(dt, 0, 0); } } else o.motor(0);
    if (sp.zu === 'wagen') { if (ich.gruppe.parent !== auto.sitz) { auto.sitz.add(ich.gruppe); ich.gruppe.position.set(0, 0, 0); ich.gruppe.quaternion.identity(); for (let i = 0; i < 20; i++) ich.pose('sitzen', .05, 0); } } else { if (ich.gruppe.parent !== wurzel) wurzel.add(ich.gruppe); ich.gruppe.quaternion.copy(stell(ich.gruppe, I.n, I.f, (I.h = lerp(I.h === undefined ? boden(I.n) : I.h, max(-.6, boden(I.n)), min(1, dt*14))))); }
    W.h = lerp(W.h === undefined ? boden(W.n) : W.h, max(-.9, boden(W.n)), min(1, dt*12)); const q = stell(auto.gruppe, W.n, W.f, W.h, 1.3, .95); auto.gruppe.quaternion.slerp(q, sp.aktiv ? min(1, dt*10) : 1);
    wildnis(dt, blick); if (wurzel.visible) { netzLauf(dt); aufLadung(); const weit = min(150, auge.d*.9 + 30), L = []; weckLauf(dt, blick, weit); for (const T of sp.tiere) { if (!T.tier || T.status === 'station') { if (T.halt) T.halt.visible = false; continue; } if (T.status === 'last') { tierBild2(T, dt); continue; } T.dB = bogen(T.n, blick); if (T.dB < weit || T.fl) L.push(T); else T.halt.visible = false; }
      if (L.length > 26) { L.sort((a, b) => a.dB - b.dB); for (const T of L.splice(26)) T.halt.visible = false; }
      for (const T of L) { T.halt.visible = !(sp.film && sp.film.t > .8); if (!T.halt.visible) continue; const dN = bogen(T.n, akt().n); if (T.fl) fangLauf(T, dt); else if (T.status === 'wild' || T.gg) tierLauf(T, dt, sp.an && !sp.figurAuf, dN); if (T.status === 'last') continue; T.rest += dt; T.dran = !T.dran; if (T.dB < 42 || T.dran || T.fl) { tierBild(T, T.rest, T.zu === 'flucht' || T.zu === 'angriff' ? 1.7 : T.zu === 'gehen' ? 1.25 : 1); T.rest = 0; } const h = boden(T.n); T.h = T.h === undefined ? h : lerp(T.h, h, min(1, dt*12)); T.halt.quaternion.copy(stell(T.halt, T.n, T.f, T.h + (T.luft || 0))); } }
    if ((liefT -= dt) < 0) { liefT = .3; if (sp.an) liefern(); } if (sp.aktiv && (hudT -= dt) < 0) { hudT = .12; o.hud(); } guckloch(); };
  function tierBild2(T, dt) { const H = T.halt, p = H.parent; if (!p) return; const P = H.position.clone(), Q = H.quaternion.clone(); tierBild(T, dt, 1); H.position.copy(P); H.quaternion.copy(Q); }
  sp.sichere = () => { const p = q => [q.n.x, q.n.y, q.n.z, q.f.x, q.f.y, q.f.z].map(v => +v.toFixed(5)); return { figur: aus, zu: sp.zu, wagen: p(W), ich: p(I), gezaehlt: [...sp.gezaehlt], schuld: sp.schuld, punkte: sp.punkte, gefangen: sp.gefangen, tiere: sp.tiere.filter(T => T.status !== 'wild').map(T => [T.art, T.status, T.geh, T.stufe, T.w ? 1 : 0, T.gr, T.fell]), wild: sp.tiere.filter(T => T.status === 'wild').map(T => { const [x, z] = w.flach(T.heim); return [T.art, T.stufe, T.w ? 1 : 0, T.gr, T.fell, +x.toFixed(1), +z.toFixed(1), round(max(0, T.leben))]; }) }; };
  sp.entferne = () => { for (const T of sp.tiere) schlaf(T); welt.remove(wurzel); o.motor(0); w.loch.z = 0; };
  return sp;
}
g.SpielTeil = { version: 2, WESEN, PLATZ, CHANCE, baue };
})(window);
