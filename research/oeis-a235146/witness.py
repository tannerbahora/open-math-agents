"""Audit the witness using only the original map and ordinary integer arithmetic."""
from itertools import groupby
from math import prod

def bits(n):
    return format(n, "b")

def factor(n):
    out = []
    trial = 2
    while trial * trial <= n:
        while n % trial == 0:
            out.append(trial)
            n //= trial
        trial = 3 if trial == 2 else trial + 2
    if n > 1:
        out.append(n)
    return out

def F(n):
    if n == 0:
        return 0
    return prod(2 if p == 2 else int(bits(p)[::-1], 2) for p in factor(n))

def A056539(n):
    reverse = bits(n)[::-1]
    if len(list(groupby(bits(n)))) % 2 == 0:
        reverse = reverse.translate(str.maketrans("01", "10"))
    return int(reverse, 2)

def orbit(n):
    seen = {}
    current = n
    while current not in seen:
        seen[current] = len(seen)
        current = F(current)
    return list(seen), seen[current], current

witness = 133819379
path, depth, repeated = orbit(witness)
print("witness:",witness,"binary:",bits(witness),"runs:",len(list(groupby(bits(witness)))))
print("reverse:",int(bits(witness)[::-1],2),"A056539:",A056539(witness))
for i, term in enumerate(path):
    print(i, term, factor(term))
print("repeated:",repeated,"first index:",depth,"period:",len(path)-depth)
assert depth == 9 and A056539(witness) < witness
assert factor(witness) == [witness]
