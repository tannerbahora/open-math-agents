// Exhaustively check the stronger three-term-plus-remainder assertion at m=3..6.
// Usage: node check_small.cjs 1000000000
'use strict';
const limit = Number(process.argv[2]);
if (!Number.isInteger(limit) || limit < 1 || limit > 2000000000)
  throw new Error('Choose an integer limit from 1 through 2000000000.');

function polygon(k,x) { return (k-2)*x*(x-1)/2 + x; }

function sequence(k) {
  const vals = [];
  for (let x=0; polygon(k,x)<=limit; ++x) vals.push(polygon(k,x));
  return vals;
}

function check(m) {
  const first = sequence(m+1), second = sequence(m+2), third = sequence(m+3);
  const pairs = new Uint32Array(Math.floor(limit/32)+1);
  for (const y of second) {
    for (const z of third) {
      const total = y+z;
      if (total > limit) break;
      pairs[total >>> 5] |= 1 << (total & 31);
    }
  }
  // Descending traversal adds exactly one optional unit on every pass.
  for (let r=0; r<m-3; ++r) {
    for (let w=pairs.length-1; w>0; --w)
      pairs[w] |= (pairs[w] << 1) | (pairs[w-1] >>> 31);
    pairs[0] |= pairs[0] << 1;
  }
  let largestX = -1, latestExample = 0;
  const starts = first.map(v => Math.floor(v/32));
  const bits = first.map(v => v%32);
  for (let w=0; w<pairs.length; ++w) {
    const width = Math.min(32, limit-32*w+1);
    let missing = width === 32 ? -1 : (2**width-1)|0;
    for (let x=0; x<first.length && missing; ++x) {
      const source = w - starts[x], shift = bits[x];
      if (source < 0) break;
      let hits = pairs[source] << shift;
      if (shift && source) hits |= pairs[source-1] >>> (32-shift);
      const newHits = missing & hits;
      if (newHits && x>largestX) {
        largestX=x;
        latestExample=32*w + (31-Math.clz32(newHits & -newHits));
      }
      missing &= ~hits;
    }
    if (missing) throw new Error('Missing n='+ (32*w+31-Math.clz32(missing & -missing)) +' at m='+m);
  }
  // Rebuild the reported example, directly from the defining polynomial.
  for (let y=0; y<second.length; ++y) {
    for (let r=0; r<=m-3; ++r) {
      const rem=latestExample-first[largestX]-second[y]-r;
      if (rem<0) break;
      const a=m+1;
      const root=((a-2)+Math.sqrt((a-2)**2+8*a*rem))/(2*a);
      const z=Math.round(root);
      if (polygon(m+3,z)===rem) {
        return {m, checkedThrough:limit, largestLeastFirstIndex:largestX,
                firstExample:latestExample, indices:[largestX,y,z], remainder:r};
      }
    }
  }
  throw new Error('Could not reconstruct extremal witness for m='+m);
}

for (let m=3; m<=6; ++m) console.log(JSON.stringify(check(m)));
