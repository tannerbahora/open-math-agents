// Read the recipe table and proposed thresholds on standard input.
// Independently verify polynomial identities, exact prefixes and residue covers.
const fs = require('node:fs');
const rows = JSON.parse(fs.readFileSync(0, 'utf8').replace(/^\uFEFF/, ''));
const ensure = (test, message) => { if (!test) throw new Error(message) };

// Generate polygonal numbers by their consecutive differences.
function values(k, limit) {
  const out = [];
  let v = 0, step = 1;
  while (v <= limit) {
    out.push(v);
    v += step;
    step += k - 2;
  }
  return out;
}

function polygon(k, x) {
  let result = 0;
  for (let j = 0; j < x; ++j) result += 1 + (k - 2)*j;
  return result;
}

// Intervals represent exact attainable integer sums. Add each new polygonal
// number to every old interval, then union with a difference array.
function exactIntervals(orders, limit) {
  let spans = [[0, 0]];
  for (const k of orders) {
    const counts = new Int32Array(limit + 2);
    for (const v of values(k, limit)) {
      for (const [lo, hi] of spans) {
        if (lo + v > limit) break;
        ++counts[lo + v];
        --counts[Math.min(limit, hi + v) + 1];
      }
    }
    let active = 0, start = 0;
    spans = [];
    for (let i = 0; i <= limit + 1; ++i) {
      const before = active;
      active += counts[i];
      if (!before && active) start = i;
      if (before && !active) spans.push([start, i - 1]);
    }
  }
  return spans;
}

function verify(row) {
  const {m, scale, weights, groups, threshold} = row;
  const all = Array.from({length:m}, (_, i) => m + 1 + i);
  const free = new Set(all);
  const quadraticTheorems = {
    '1,2,5': [5,[1,2,3,4]],
    '1,2,3': [2,[1]],
    '1,1,1': [8,[1,2,3,5,6]],
    '1,1,1,1': [1,[0]]
  };
  const rule = quadraticTheorems[weights.join(',')];
  ensure(rule && groups.length === weights.length, 'unknown quadratic theorem');
  let constant = 0;
  for (let j = 0; j < groups.length; ++j) {
    const group = groups[j];
    for (const [k, a, b] of group)
      ensure(free.delete(k) && Number.isInteger(a) && a >= 1 && Number.isInteger(b) && b >= 0, 'bad slot');
    const evalAt = x => group.reduce((s, [k,a,b]) => s + polygon(k,a*x+b), 0);
    const c = evalAt(0);
    constant += c;
    for (const x of [1,2])
      ensure(evalAt(x) === c + scale*weights[j]*x*x, 'quadratic interpolation failed');
  }
  const [period, allowed] = rule;
  const modulus = scale*period;
  const seen = new Uint8Array(modulus);
  const right = exactIntervals([...free], threshold-constant);
  for (const [lo,hi] of right)
    for (let value = lo; value <= hi; ++value)
      for (const q of allowed) seen[(constant+value+scale*q) % modulus] = 1;
  ensure(seen.every(Boolean), 'missing eventual residue for m=' + m);
  const base = exactIntervals(all, threshold-1);
  ensure(base.length === 1 && base[0][0] === 0 && base[0][1] === threshold-1, 'missing finite case for m=' + m);
}

ensure(rows.length === 59, '59 dimensions required');
rows.forEach((row, i) => {
  ensure(row.m === 7+i, 'gap in dimension range');
  verify(row);
});
console.log('Independent audit passed for every m from 7 through 65.');
