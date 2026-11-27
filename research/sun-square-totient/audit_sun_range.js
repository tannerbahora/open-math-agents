// Verify each even number independently, trying the smaller primes in order.
const limit = 100_000_000;
const composite = new Uint8Array(limit / 2);
composite[0] = 1;
for (let divisor = 3; divisor * divisor <= limit; divisor += 2) {
  if (composite[divisor >> 1]) continue;
  for (let i = (divisor * divisor) >> 1; i < composite.length; i += divisor) {
    composite[i] = 1;
  }
}

const candidates = [];
for (let p = 3; p < 2000; p += 2) {
  if (!composite[p >> 1]) candidates.push(p);
}

let largestLeastPrime = 0;
let firstAt = 0;
let count = 0;
for (let even = 8; even <= limit; even += 2) {
  let found = false;
  for (const p of candidates) {
    const q = even - p;
    if (p >= q) break;
    if ((p <= 128 || 16 * p < even) && !composite[q >> 1]) {
      if (p > largestLeastPrime) {
        largestLeastPrime = p;
        firstAt = even;
      }
      found = true;
      break;
    }
  }
  if (!found) throw new Error("No admissible pair at " + even);
  count++;
}
console.log(count, "even integers checked through", limit);
console.log("Largest least admissible prime", largestLeastPrime, "first at", firstAt);
