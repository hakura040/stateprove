'use strict';
// The general simplex of Dutertre and de Moura (CAV 2006), for the arithmetic of the own SMT (proposal I §3.2).
// Variables have optional lower and upper bounds (delta-rationals, so x < c is x <= c - δ). A row defines a basic variable as a
// linear sum of nonbasic ones. Bounds come with a reason (a literal of the SAT part, or null for a fact) and are undone on backtracking
// (push/pop of levels); the assignment is kept, as in the paper. check() restores the bounds of the basic variables by pivoting
// (Bland's rule: no cycling) or returns a conflict: the reasons of the bounds that cannot hold together (Farkas).
const R = require('./rational.cjs');

// a conflict: the reasons (the literals that asserted the bounds) with .farkas, the multiplier of each (rationals); a bound without a
// reason (none is asserted that way now) is left out, and then the multipliers do not add up: a checker falls back to the elimination
function farkas(pairs) { const kept = pairs.filter((p) => p[0] != null), out = kept.map((p) => p[0]); out.farkas = kept.map((p) => p[1]); out.complete = kept.length === pairs.length; return out; }
class Simplex {
  constructor() {
    this.n = 0; this.lo = []; this.hi = []; this.loWhy = []; this.hiWhy = []; this.val = []; this.isInt = [];
    this.rows = new Map(); // basic -> Map(nonbasic -> coefficient)
    this.cols = [];        // nonbasic -> Set(basic) whose row contains it
    this.undo = []; this.marks = [];
    this.pivots = 0; this.blandAfter = 50;
    this.dirty = new Set();
  }
  newVar(isInt = false) { const x = this.n++; this.lo.push(null); this.hi.push(null); this.loWhy.push(null); this.hiWhy.push(null); this.val.push(R.dZERO); this.isInt.push(isInt); this.cols.push(new Set()); return x; }
  isBasic(x) { return this.rows.has(x); }

  // a new basic variable s = sum(coef * x); members that are basic are replaced by their rows
  addRow(linear) {
    const s = this.newVar(false), row = new Map();
    const addTo = (x, c) => { const v = R.add(row.get(x) || R.ZERO, c); if (R.isZero(v)) row.delete(x); else row.set(x, v); };
    for (const [x, c] of linear) {
      if (this.isBasic(x)) for (const [y, d] of this.rows.get(x)) addTo(y, R.mul(c, d));
      else addTo(x, c);
    }
    let v = R.dZERO; for (const [x, c] of row) v = R.dadd(v, R.dscale(c, this.val[x]));
    this.val[s] = v; this.rows.set(s, row); for (const x of row.keys()) this.cols[x].add(s); this.dirty.add(s);
    return s;
  }

  // levels: bounds asserted after push() are removed by pop()
  push() { this.marks.push(this.undo.length); }
  pop() { const m = this.marks.pop(); while (this.undo.length > m) { const [x, which, b, w] = this.undo.pop(); if (which === 0) { this.lo[x] = b; this.loWhy[x] = w; } else { this.hi[x] = b; this.hiWhy[x] = w; } } }

  // x <= c (delta-rational): null, or the conflict (reasons)
  assertUpper(x, c, why) {
    if (this.hi[x] && R.dcmp(c, this.hi[x]) >= 0) return null;
    if (this.lo[x] && R.dcmp(c, this.lo[x]) < 0) return farkas([[why, R.ONE], [this.loWhy[x], R.ONE]]);
    this.undo.push([x, 1, this.hi[x], this.hiWhy[x]]); this.hi[x] = c; this.hiWhy[x] = why;
    if (this.isBasic(x)) this.dirty.add(x);
    else if (R.dcmp(this.val[x], c) > 0) this.update(x, c);
    return null;
  }
  assertLower(x, c, why) {
    if (this.lo[x] && R.dcmp(c, this.lo[x]) <= 0) return null;
    if (this.hi[x] && R.dcmp(c, this.hi[x]) > 0) return farkas([[why, R.ONE], [this.hiWhy[x], R.ONE]]);
    this.undo.push([x, 0, this.lo[x], this.loWhy[x]]); this.lo[x] = c; this.loWhy[x] = why;
    if (this.isBasic(x)) this.dirty.add(x);
    else if (R.dcmp(this.val[x], c) < 0) this.update(x, c);
    return null;
  }

  // a nonbasic x gets the value v; the basic variables of its column follow
  update(x, v) {
    const delta = R.dsub(v, this.val[x]);
    for (const b of this.cols[x]) { this.val[b] = R.dadd(this.val[b], R.dscale(this.rows.get(b).get(x), delta)); this.dirty.add(b); }
    this.val[x] = v;
  }

  // basic b leaves, nonbasic x enters; b gets the value v
  pivotAndUpdate(b, x, v) {
    const row = this.rows.get(b), a = row.get(x), theta = R.dscale(R.div(R.ONE, a), R.dsub(v, this.val[b]));
    this.val[b] = v; this.val[x] = R.dadd(this.val[x], theta);
    for (const k of this.cols[x]) if (k !== b) { this.val[k] = R.dadd(this.val[k], R.dscale(this.rows.get(k).get(x), theta)); this.dirty.add(k); }
    this.pivot(b, x); this.dirty.delete(b); this.dirty.add(x);
  }
  pivot(b, x) {
    this.pivots++;
    const row = this.rows.get(b), a = row.get(x);
    // x = (b - sum_{k != x} row[k] k) / a
    const nrow = new Map(); const inv = R.div(R.ONE, a);
    nrow.set(b, inv);
    for (const [k, c] of row) if (k !== x) nrow.set(k, R.neg(R.mul(c, inv)));
    this.rows.delete(b); for (const k of row.keys()) this.cols[k].delete(b);
    // substitute x in every other row that has it
    for (const o of [...this.cols[x]]) {
      const orow = this.rows.get(o), c = orow.get(x); orow.delete(x); this.cols[x].delete(o);
      for (const [k, d] of nrow) {
        const v = R.add(orow.get(k) || R.ZERO, R.mul(c, d));
        if (R.isZero(v)) { if (orow.has(k)) { orow.delete(k); this.cols[k].delete(o); } }
        else { if (!orow.has(k)) this.cols[k].add(o); orow.set(k, v); }
      }
    }
    this.rows.set(x, nrow); for (const k of nrow.keys()) this.cols[k].add(x);
  }


  check(maxPivots = Infinity) {
    let left = maxPivots, here = 0;
    for (;;) {
      const bland = here >= this.blandAfter;
      let b = -1, worst = null;
      for (const k of this.dirty) {
        if (!this.rows.has(k)) { this.dirty.delete(k); continue; }
        const under = this.lo[k] && R.dcmp(this.val[k], this.lo[k]) < 0, over = !under && this.hi[k] && R.dcmp(this.val[k], this.hi[k]) > 0;
        if (!under && !over) { this.dirty.delete(k); continue; }
        if (bland) { if (b < 0 || k < b) b = k; continue; }
        const e = under ? R.dsub(this.lo[k], this.val[k]) : R.dsub(this.val[k], this.hi[k]);
        if (b < 0 || R.dcmp(e, worst) > 0 || (R.dcmp(e, worst) === 0 && k < b)) { b = k; worst = e; }
      }
      if (b < 0) return null;
      if (left-- <= 0) return 'unknown';
      here++;
      const row = this.rows.get(b), below = !!(this.lo[b] && R.dcmp(this.val[b], this.lo[b]) < 0);
      let x = -1;
      for (const [k, a] of row) {
        const up = R.sign(a) > 0 === below; // b must grow: k grows when a > 0, falls when a < 0
        const ok = up ? !(this.hi[k] && R.dcmp(this.val[k], this.hi[k]) >= 0) : !(this.lo[k] && R.dcmp(this.val[k], this.lo[k]) <= 0);
        if (!ok) continue;
        if (x < 0) { x = k; continue; }
        if (bland) { if (k < x) x = k; continue; }
        const ck = this.cols[k].size, cx = this.cols[x].size; if (ck < cx || (ck === cx && k < x)) x = k;
      }
      if (x < 0) {
        // conflict: the bound of b and, for each k of the row, the bound that stops k
        // (solver analysis report 3.1): with the Farkas multipliers (1 for the bound of b, |a| for that of k): the sum of the
        // bounds times them has no variable left (b - sum a k is 0 over the forms) and a constant below 0 (or 0 with a strict bound)
        const why = [[below ? this.loWhy[b] : this.hiWhy[b], R.ONE]];
        for (const [k, a] of row) why.push([R.sign(a) > 0 === below ? this.hiWhy[k] : this.loWhy[k], R.sign(a) < 0 ? R.neg(a) : a]);
        return farkas(why);
      }
      this.pivotAndUpdate(b, x, below ? this.lo[b] : this.hi[b]);
    }
  }


  impliedRows(x, keep = null) {
    const out = [];
    for (const b of this.cols[x]) { const row = this.rows.get(b); if (!row || (keep && !keep(b, row))) continue;
      for (const upper of [true, false]) { let c = R.dZERO; const why = [];
        for (const [k, a] of row) { const useHi = (R.sign(a) > 0) === upper, bd = useHi ? this.hi[k] : this.lo[k], w = useHi ? this.hiWhy[k] : this.loWhy[k];
          if (!bd || w == null) { c = null; break; } c = R.dadd(c, R.dscale(a, bd)); why.push([w, R.sign(a) < 0 ? R.neg(a) : a]); }
        if (c) out.push({ x: b, upper, c, why }); } }
    return out;
  }

  // the values as rationals (δ fixed so that every bound holds), for the model
  values() {
    const pairs = [];
    for (let x = 0; x < this.n; x++) { if (this.lo[x]) pairs.push([this.lo[x], this.val[x]]); if (this.hi[x]) pairs.push([this.val[x], this.hi[x]]); }
    const d = R.deltaFor(pairs);
    return this.val.map((v) => R.dvalue(v, d));
  }
}

module.exports = { Simplex };
