"""Generate independently checkable finite prime paths for OEIS A229607."""
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import json
import random

STARTS = (2, 11, 17, 29)
FINAL = 450
BASIS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
cert = {2: {"kind": "two"}}
stream = random.Random(229607)

@cache
def plausible(p):
    if p < 2 or any(p % b == 0 and p != b for b in BASIS):
        return False
    if p in BASIS:
        return True
    odd = p - 1
    while odd % 2 == 0:
        odd //= 2
    for b in BASIS:
        y, t = pow(b, odd, p), odd
        while y not in (1, p-1) and t < p-1:
            y, t = y*y % p, t*2
        if y != p-1 and t != odd:
            return False
    return True

def rho(n):
    for q in range(2, 200):
        if n % q == 0:
            return q
    for _ in range(32):
        y, c = stream.randrange(1, n), stream.randrange(1, n)
        g, r = 1, 1
        while g == 1 and r <= 2**20:
            x = y
            for _ in range(r):
                y = (y*y+c) % n
            k = 0
            while k < r and g == 1:
                v, previous = 1, y
                for _ in range(min(96, r-k)):
                    y = (y*y+c) % n
                    v = v*abs(x-y) % n
                g = gcd(v, n)
                k += 96
            r *= 2
        if g == n:
            for _ in range(96):
                previous = (previous*previous+c) % n
                g = gcd(abs(x-previous),n)
                if g != 1:
                    break
        if 1 < g < n:
            return g
    raise ValueError(f"factorization stalled for {n}")

@cache
def factors(n):
    if n == 1:
        return ()
    if plausible(n):
        return (n,)
    d = rho(n)
    return tuple(sorted((*factors(d), *factors(n//d))))

def certify(p):
    if p in cert:
        return
    assert plausible(p)
    part = factors(p-1)
    for q in sorted(set(part)):
        certify(q)
    for g in range(2,p):
        if pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q in set(part)):
            cert[p] = {"kind":"lucas", "g":g, "factors":part}
            return
    raise ValueError(p)


SMALL_PRIMES = [i for i in range(3, 1000, 2) if all(i % d for d in range(3,isqrt(i)+1,2))]

def next_lower(previous,k):
    bound = 2*previous
    if k <= 85:
        candidate = bound-1
        while not plausible(candidate):
            candidate -= 2
        certify(candidate)
        return candidate
    two_power = 1 << ((bound.bit_length()+1)//2)
    odd_part = (bound-2)//two_power
    odd_part -= (odd_part+1)%2
    while odd_part>0:
        candidate=odd_part*two_power+1
        if all(candidate%q for q in SMALL_PRIMES):
            for g in BASIS:
                y=pow(g,(candidate-1)//2,candidate)
                if y==candidate-1:
                    assert 0<odd_part<two_power and odd_part%2
                    cert[candidate]={"kind":"proth","g":g,"power":two_power}
                    return candidate
                if y!=1:
                    break
        odd_part-=2
    raise ValueError((previous,k))

def main():
    rows=[]
    for start in STARTS:
        path=[start]
        certify(start)
        for k in range(1,FINAL+1):
            path.append(next_lower(path[-1],k))
        rows.append(path)
        print(f"row starting at {start} certified to step {FINAL}",flush=True)
    file=Path(__file__).with_name("lower_prime_paths.json")
    file.write_text(json.dumps({"rows":rows,"certificates":cert},separators=(",",":"))+"\n",encoding="utf8")

if __name__=="__main__":
    main()
