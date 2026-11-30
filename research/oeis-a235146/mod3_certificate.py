"""Exhaustively exclude smaller depth-nine candidates by reverse enumeration."""

from math import isqrt


def is_prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def reverse(n):
    return int(format(n, "b")[::-1], 2)


def mask(n):
    return (1 << n.bit_length()) - 1


def find_depth_nine(upper):
    bounds = [upper]
    for _ in range(8):
        bounds.append(mask(bounds[-1]) // 5)
    bounds.reverse()

    # At depth one the prime's reversal must be composite.
    candidates = {p for p in range(3, bounds[0] + 1, 2)
                  if is_prime(p) and not is_prime(reverse(p))}
    print("depth,inclusive_bound,prime_count,least_prime,products_tested")
    print(1, bounds[0], len(candidates), min(candidates, default=0), 0, sep=",")

    # Reversing a binary representation preserves divisibility by 3, as 2 = -1 mod 3.
    # Each composite reversal of a prime therefore has odd prime factors at least 5.
    for depth, bound in enumerate(bounds[1:], 2):
        next_primes = set()
        products_tested = 0
        for child in candidates:
            for cofactor in range(5, mask(bound) // child + 1, 2):
                if cofactor % 3 == 0:
                    continue
                products_tested += 1
                p = reverse(child * cofactor)
                if p <= bound and is_prime(p):
                    next_primes.add(p)
        candidates = next_primes
        print(depth, bound, len(candidates), min(candidates, default=0), products_tested, sep=",")
    return sorted(candidates)


if __name__ == "__main__":
    assert find_depth_nine(133819378) == []
    assert find_depth_nine(133819379) == [133819379]
