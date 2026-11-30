"""Verify the finite examples in ReixMixedSign.md using only the standard library."""

from math import isqrt, prod


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % factor for factor in range(3, isqrt(n) + 1, 2))


def check(q, factors):
    modulus = 2**q - 1
    assert prime(q) and all(prime(p) for p in factors)
    assert prod(factors) == modulus
    exponent = 2 ** (q - 1)
    seed = (9 + pow(9, -1, modulus)) % modulus
    term = seed
    for _ in range(q - 1):
        term = (term * term - 2) % modulus

    reciprocal = {}
    for p in factors:
        cofactor = modulus // p
        powers = pow(3, cofactor - 1, p), pow(3, cofactor + 3, p)
        assert powers == (pow(9, exponent - 1, p), pow(9, exponent + 1, p))
        reciprocal[p] = powers
    assert term != seed
    return reciprocal


if __name__ == "__main__":
    examples = {
        11: (23, 89),
        23: (47, 178481),
        29: (233, 1103, 2089),
        37: (223, 616318177),
    }
    checked = {q: check(q, factors) for q, factors in examples.items()}
    assert 89 % 12 == 178481 % 12 == 5
    assert 2089 % 24 == 1 and pow(9, 261, 2089) == 2088
    assert (223 % 24, 616318177 % 24) == (7, 1)
    assert checked[37][616318177] == (346955057, 369041652)
    print("Verified four factorizations, the direct trace outcomes and all local congruences.")
