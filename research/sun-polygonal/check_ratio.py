"""Reproduce the finite example and the local counts in ratio.md using integer arithmetic."""
from math import isqrt


def pentagonal(y):
    return y * (3*y - 1) // 2


def hexagonal(z):
    return z * (2*z - 1)


def ordinary_count(n):
    """Enumerate each ordinary (pentagonal,hexagonal) pair exactly once."""
    pent = []
    y = 0
    while pentagonal(y) <= n:
        pent.append(pentagonal(y))
        y += 1
    # square membership, with one nonnegative square index per square
    square = bytearray(n + 1)
    for x in range(isqrt(n) + 1):
        square[x*x] = 1
    total = 0
    z = 0
    while hexagonal(z) <= n:
        remaining = n - hexagonal(z)
        for value in pent:
            if value > remaining:
                break
            total += square[remaining-value]
        z += 1
    return total


def local_count(modulus):
    """Count the original polygonal triples modulo an odd modulus, using two partial sums."""
    pair = [0]*modulus
    for x in range(modulus):
        for y in range(modulus):
            pair[(x*x + pentagonal(y)) % modulus] += 1
    target = -pow(4, -1, modulus)
    return sum(pair[(target - hexagonal(z)) % modulus] for z in range(modulus))


def check():
    # A composite squarefree modulus tests the Chinese remainder argument as well.
    for primes in [(5,), (7,), (11,), (13,), (17,), (19,), (23,), (47,), (97,),
                   (5, 7), (5, 11), (5, 7, 11)]:
        modulus, expected = 1, 1
        for p in primes:
            modulus *= p
            expected *= p*(p+1)
        actual = local_count(modulus)
        if actual != expected:
            raise ValueError((modulus, expected, actual))
    for n, expected in [(10_143_892, 3_363), (56_971_406, 8_254)]:
        k = ordinary_count(n)
        if k != expected or 10*n >= 9*k*k:
            raise ValueError((n,k))
        print(f"a({n}) = {k}; s({k})/{k}^2 <= {n}/{k*k} = {n/(k*k):.9f}")
    print("All local counts matched the product formula.")


if __name__ == "__main__":
    check()
