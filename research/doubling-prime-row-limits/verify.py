"""Verify A229607's four finite lower paths, exact initial upper orbits, and tail budget.

Run with Python 3. The verifier uses only deterministic integer/rational arithmetic
and the primality certificates recorded in lower_prime_paths.json.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt,prod
from pathlib import Path
import json

STARTS=(2,11,17,29)
BANDS=(303976,4249137,6857407,12235210)
K=450
M=875
H=3850
LOG_SLOPE=F(69,100)

def verify_certificates(raw):
    prime=set()
    for p,q in sorted((int(k),v) for k,v in raw.items()):
        kind=q["kind"]
        if kind=="two":
            assert p==2
        elif kind=="lucas":
            factors,g=q["factors"],q["g"]
            assert p>2 and prod(factors)==p-1 and set(factors)<=prime
            assert pow(g,p-1,p)==1
            assert all(gcd(pow(g,(p-1)//f,p)-1,p)==1 for f in factors)
        else:
            assert kind=="proth"
            power,g=q["power"],q["g"]
            assert power>=2 and power & (power-1)==0
            c,r=divmod(p-1,power)
            assert not r and c%2 and 0<c<power
            assert pow(g,(p-1)//2,p)==p-1
        prime.add(p)
    return prime

def sieve(limit):
    flags=bytearray([1])*(limit+1)
    flags[0:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if flags[p]]

def upper_orbits():
    upper_step=36
    primes=sieve(isqrt(max(STARTS)*2**upper_step)+1)
    def isprime(n):
        if n<2:
            return False
        for p in primes:
            if p*p>n:
                return True
            if n%p==0:
                return False
        return True
    rows=[]
    for start in STARTS:
        assert isprime(start)
        assert all(prev[-1]>start and start not in prev for prev in rows)
        assert all(not isprime(p) or any(p in prev for prev in rows) for p in range(2,start))
        row=[start]
        for _ in range(upper_step):
            candidate=2*row[-1]-1
            while not isprime(candidate):
                candidate-=2
            row.append(candidate)
        rows.append(row)
    return rows

def main():
    data=json.loads(Path(__file__).with_name("lower_prime_paths.json").read_text())
    proven=verify_certificates(data["certificates"])
    assert len(data["rows"])==4
    early=upper_orbits()
    # Bounding 1/k^4 by the integral from H-1 to infinity.
    D=F(M-K,230_000_000_000)+F(H-M,250_000_000_000)+F(200,3*(H-1)**3)/LOG_SLOPE**4
    assert D<F(19,10**9)
    print("certificates:",Counter(q["kind"] for q in data["certificates"].values()))
    print("relative tail budget:",D,float(D))
    for row,upper,start,band in zip(data["rows"],early,STARTS,BANDS):
        assert len(row)==K+1 and row[0]==start and all(n in proven for n in row)
        assert all(1<b<2*a for a,b in zip(row,row[1:]))
        low=F(row[-1],2**(K+1))*(1-D)
        assert F(band,10**6) <= F(row[-1],2**(K+1))*(1-F(201,10**10))
        ceiling=F(upper[-1],2**len(upper))
        lo9=low*10**9
        hi9=ceiling*10**9
        lo=lo9.numerator//lo9.denominator
        hi=-(-hi9.numerator//hi9.denominator)
        assert F(3,10)<F(lo,10**9)<low<=ceiling<F(hi,10**9)
        assert F(band,10**6)<=F(lo,10**9) and F(hi,10**9)<=F(band+1,10**6)
        print(f"start {start}: {lo}/10^9 < limit < {hi}/10^9; upper 36th numerator {upper[-1]}")
        print(f"  450th witness {row[-1]}; approximate normalized {float(F(row[-1],2**(K+1))):.15f}")

if __name__=="__main__":
    main()
