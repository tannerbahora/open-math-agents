"""Independently check the strict upper endpoints from fourteen steps per row."""
from fractions import Fraction
import json
from pathlib import Path
from math import isqrt

STARTS = [2, 3, 11, 17]
UPPER = [431271, 636060, 3229698, 5015915]
EXPECTED = [6188263, 9126757, 46342633, 71972891]

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def previous(n):
    candidate = n - 1
    while not prime(candidate):
        candidate -= 1
    return candidate

def check():
    tails = []
    for initial, upper, end in zip(STARTS, UPPER, EXPECTED):
        row = [initial]
        for _ in range(14):
            row.append(previous(3*row[-1]))
        assert row[-1] == end
        val = Fraction(end, 3**15)
        assert val < Fraction(upper, 10**6)
        print(f"root {initial}: numerator {end}, upper witness {float(val):.12f}")
        tails.append(row)
    for i, initial in enumerate(STARTS):
        early = {p for row in tails[:i] for p in row if p <= initial}
        assert all(row[-1] > initial for row in tails[:i])
        assert initial not in early and prime(initial)
        assert all(not prime(p) or p in early for p in range(2, initial))
    loss = Fraction(2500, 170_000_000_000) + Fraction(1, 20*2499**2)
    assert loss < Fraction(23, 10**9) < Fraction(3, 10**8)
    print("Unconditional upper bound on accumulated relative loss:", float(loss))
    data = json.loads(Path(__file__).with_name("lower_prime_paths.json").read_text())
    for row, path in zip(tails, data["rows"]):
        for _ in range(14, 23):
            row.append(previous(3*row[-1]))
        floor_bound = Fraction(path[-1], 3**76) * (1-loss)
        ceiling_bound = Fraction(row[-1], 3**24)
        lo = (floor_bound*10**9).__floor__()
        hi = (ceiling_bound*10**9).__ceil__()
        print(f"root {row[0]}: limit between {lo}/10^9 and {hi}/10^9")

if __name__ == "__main__":
    check()
