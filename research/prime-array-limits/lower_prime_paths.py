"""Certify lower prime paths for the first four rows of OEIS A229609.

Miller-Rabin only finds candidates. Each accepted integer has a separately
checked Lucas or Proth certificate. A lower path only requires its next prime
to be at most three times the previous prime, with strict inequality.
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import random

LOW = [431270, 636059, 3229697, 5015914]
START = [2, 3, 11, 17]
LIMIT = 75
BASIS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
cert = {2: {"kind": "two"}}
stream = random.Random(229609)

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

def next_lower(p,k):
    hi = 3*p
    if k <= 48:
        a = hi-1
        while not plausible(a):
            a -= 1
        certify(a)
        return a
    power = 1 << ((hi.bit_length()+1)//2)
    coefficient = (hi-2)//power
    coefficient -= (coefficient+1) % 2
    while coefficient > 0:
        a = coefficient*power+1
        if plausible(a):
            for g in range(2,1000):
                if pow(g,(a-1)//2,a)==a-1:
                    assert coefficient < power
                    cert[a] = {"kind":"proth","g":g,"power":power}
                    return a
        coefficient -= 2
    raise ValueError((p,k))

def verify(data):
    cs = {int(k):v for k,v in data["certificates"].items()}
    proven = set()
    for p in sorted(cs):
        v = cs[p]
        if v["kind"]=="two":
            assert p==2
        elif v["kind"]=="lucas":
            fac, g = v["factors"], v["g"]
            assert prod(fac)==p-1 and set(fac)<=proven
            assert pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q in set(fac))
        else:
            h, g = v["power"], v["g"]
            assert v["kind"]=="proth" and h>=2 and h&(h-1)==0
            c, rem=divmod(p-1,h)
            assert rem==0 and c%2==1 and 0<c<h
            assert pow(g,(p-1)//2,p)==p-1
        proven.add(p)
    for ri,row in enumerate(data["rows"]):
        assert row[0]==START[ri] and len(row)==LIMIT+1 and set(row)<=proven
        assert all(b<3*a for a,b in zip(row,row[1:]))
        ratio=Fraction(row[-1],3**(LIMIT+1))
        assert ratio*Fraction(100_000_000-3,100_000_000)>Fraction(LOW[ri],10**6)
        print(f"row {ri}: final lower prime {row[-1]}, normalized {float(ratio):.14f}")

if __name__=="__main__":
    import sys
    file=Path(__file__).with_name("lower_prime_paths.json")
    if sys.argv[1:]==["--verify"]:
        verify(json.loads(file.read_text()))
    else:
        paths=[]
        for v in START:
            path=[v]
            for k in range(1,LIMIT+1):
                path.append(next_lower(path[-1],k))
            paths.append(path)
        data={"rows":paths,"certificates":cert}
        verify(data)
        file.write_text(json.dumps(data,separators=(",",":"))+"\n")
