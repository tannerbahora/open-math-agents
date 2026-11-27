"""Check the prime-pair hypothesis up to a chosen even limit and test the construction."""
from math import gcd, isqrt
from random import Random
import sys


def odd_prime_sieve(limit):
    # Index i represents the odd integer 2*i + 1.
    flags = bytearray(b'\1') * ((limit + 1) // 2)
    flags[0] = 0
    for p in range(3, isqrt(limit) + 1, 2):
        if flags[p // 2]:
            start = p * p // 2
            flags[start::p] = bytes((len(flags) - 1 - start) // p + 1)
    return flags


def checked_prime_pairs(limit, flags):
    # Interleave eight slices into one bit per odd integer, using standard Python.
    prime_bits = 0
    for bit in range(8):
        translate = bytes([0, 1 << bit]) + bytes(254)
        prime_bits |= int.from_bytes(flags[bit::8].translate(translate), 'little')
    # Bit j represents e=2*j. Start at e=8 and include e=limit.
    target = ((1 << (limit // 2 + 1)) - 1) ^ 15
    missing = target
    last_needed = None
    for p in range(3, limit // 2, 2):
        if not flags[p // 2]:
            continue
        a = p // 2
        # If q=2*b+1 then (p+q)/2 = a+b+1. Keep q>p.
        possible = (prime_bits >> (a + 1)) << (2 * (a + 1))
        if p > 128:
            # 16*p < e is equivalent to 8*p < j.
            possible = (possible >> (8 * p + 1)) << (8 * p + 1)
        newly_covered = possible & missing
        if newly_covered:
            last_needed = (p, 2 * ((newly_covered & -newly_covered).bit_length() - 1))
            missing ^= newly_covered
        if not missing:
            return last_needed
    raise ArithmeticError(f'No prime pair at e={2 * ((missing & -missing).bit_length()-1)}')


def prime_by_trial(x):
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    return all(x % d for d in range(3, isqrt(x) + 1, 2))


def check_example(n, limit, flags):
    r = isqrt(n)
    if (n - r * r) % 2 == 0:
        r -= 1
    d = n - r * r
    if d in (1, 3, 5):
        m = {1: 2, 3: 9, 5: 25}[d]
        tot = sum(gcd(m, a) == 1 for a in range(1, m + 1))
    else:
        e = d + 1
        assert 8 <= e <= limit and e % 2 == 0
        p = next(p for p in range(3, e // 2 + 1, 2)
                 if 2 * p < e and (p <= 128 or 16 * p < e)
                 and flags[p // 2] and flags[(e - p) // 2])
        q = e - p
        assert prime_by_trial(p) and prime_by_trial(q) and p < q
        m, tot = p * q, (p - 1) * (q - 1)
    k = n - m
    assert 0 < k < n and k + tot == r * r
    return k, tot, r


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000
    if limit < 4100 or limit % 4:
        raise ValueError('Choose a multiple of 4 of at least 4100.')
    flags = odd_prime_sieve(limit)
    last_prime, example = checked_prime_pairs(limit, flags)
    ceiling = (limit // 4) ** 2
    print('Even integers certified:', limit // 2 - 3, 'through', limit)
    print('Largest least admissible prime:', last_prime, 'first needed at', example)
    print('Derived interval with the finite base: 60 through', ceiling)
    rng = Random(234246)
    values = [2**20, 2**20+1, ceiling-2, ceiling-1]
    values += [rng.randrange(2**20, ceiling) for _ in range(400)]
    for n in values:
        k, tot, r = check_example(n, limit, flags)
        if n == ceiling-1:
            print('Boundary witness:', n, k, tot, r)
    # The upper endpoint is square and takes k = n-1.
    assert ceiling == isqrt(ceiling)**2
    print('Extra witnesses checked independently:', len(values), 'plus the square endpoint')
