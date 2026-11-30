"""Produce and exactly verify prime paths for Kimberling's OEIS A229610.

With no arguments, verify the recorded certificates. Use --generate to search
for candidate primes, save independently verifiable Lucas and Proth certificates,
and check the resulting data. The normal verification does not use probability.
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import random

LOW = [928655, 1447047, 2038260, 4753271]
START = [2, 3, 5, 13]
LIMIT = 75
BASIS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
cert = {2: {"kind": "two"}}
stream = random.Random(229610)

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

def next_upper(p, k):
    threshold = 3*p
    if k <= 48:
        q = threshold+1
        while not plausible(q):
            q += 1
        certify(q)
        return q
    power = 1 << ((threshold.bit_length()+1)//2 + 1)
    coefficient = (threshold+power-1)//power
    coefficient += (coefficient+1) % 2
    while coefficient < power:
        q = coefficient*power+1
        if plausible(q):
            for g in range(2,1000):
                if pow(g,(q-1)//2,q)==q-1:
                    cert[q] = {"kind":"proth","g":g,"power":power}
                    return q
        coefficient += 2
    raise ValueError((p,k))

def trial_prime(n):
    return n>=2 and all(n % d for d in range(2,isqrt(n)+1))

def exact_lower(start, k):
    p = start
    for _ in range(k):
        p=3*p+1
        while not trial_prime(p):
            p+=1
    return Fraction(p,3**(k+1))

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
    D = Fraction(2500,170000000000) + Fraction(1,20*2499**2)
    assert D < Fraction(23,10**9)
    for ri,row in enumerate(data["rows"]):
        assert row[0]==START[ri] and len(row)==LIMIT+1 and set(row)<=proven
        assert all(b>3*a for a,b in zip(row,row[1:]))
        lower=exact_lower(row[0],22)
        end=Fraction(row[-1],3**(LIMIT+1))
        upper=end/(1-D)
        assert Fraction(LOW[ri],10**6)<lower<upper<Fraction(LOW[ri]+1,10**6)
        print(ri,row[0],row[-1],float(lower),float(end),float(upper),lower*10**9//1, -(-upper*10**9//1))
    print(len(proven),"certified primes")

if __name__=="__main__":
    import sys
    file=Path(__file__).with_name("prime_paths.json")
    if sys.argv[1:]==["--generate"]:
        rows=[]
        for s in START:
            certify(s)
            path=[s]
            for k in range(1,LIMIT+1):
                path.append(next_upper(path[-1],k))
            rows.append(path)
        file.write_text(json.dumps({"rows":rows,"certificates":cert},separators=(",",":"))+"\n")
    verify(json.loads(file.read_text()))
