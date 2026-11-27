"""Certify digit 2 in powers 4**m with a sparse ternary exponent m, or test 2**n for sparse even n.

Uses only Python integers. For base -2 the modular tests apply to 2**n when n is even.
All exceptional prefixes have positive image. See README.md for the two modular arguments behind the search.
"""
import argparse
from functools import lru_cache

EXCEPTIONS = {4: (0, 1, 4), -2: (0, 2, 8)}


def digits_used(n):
    result = 0
    while n:
        n, d = divmod(n, 3)
        result += d != 0
    return result


def first_two(residue, width):
    for i in range(width):
        residue, d = divmod(residue, 3)
        if d == 2:
            return i
    raise ValueError(f"No witness in {width} places; increase precision or inspect this branch.")


@lru_cache(maxsize=None)
def constant(base, width):
    # The normalized power at precision 3**width, obtained by exact modular division.
    den = 3**width
    return (pow(base, den//3, den**2) - 1)//den


def certify(weight, base=4, precision=192):
    roots = EXCEPTIONS[base]
    modulus = 3**precision
    powers = [3**j for j in range(precision+1)]
    factors = [(pow(base, p, modulus), pow(base, 2*p, modulus)) for p in powers]
    linear_stats = {}
    thresholds = {}
    for r in roots:
        budget = weight - digits_used(r)
        if budget <= 0:
            thresholds[r] = 0
            linear_stats[r] = (0, 0)
            continue
        factor = (base**r * constant(base, precision)) % modulus
        nodes = 0
        width = 0

        def linear(u, last, left):
            nonlocal nodes, width
            nodes += 1
            i = last + first_two((factor*u % modulus)//powers[last], precision-last)
            width = max(width, i+1)
            if left:
                # Changes above i cannot remove this digit; at i they can.
                for j in range(last+1, i+1):
                    for d in (1, 2):
                        linear(u+d*powers[j], j, left-1)

        for d in (1, 2):
            linear(d, 0, budget-1)
        thresholds[r] = max(width-1, (base**r).bit_length(), 1)
        linear_stats[r] = nodes, width

    nodes = 0
    highest = 0
    exceptions_found = set()

    def ordinary(m, last, left, image):
        nonlocal nodes, highest
        nodes += 1
        if m in roots:
            exceptions_found.add(m)
            stop = thresholds[m]
        else:
            start = last + 1
            i = start + first_two(image//powers[start], precision-start)
            highest = max(highest, i)
            # base**(3**j) = 1 mod 3**(j+1); j=i already preserves digit i.
            stop = i
        if left:
            for j in range(last+1, stop):
                for d in (1, 2):
                    ordinary(m+d*powers[j], j, left-1, image*factors[j][d-1] % modulus)

    ordinary(0, -1, weight, 1)
    expected = {r for r in roots if digits_used(r) <= weight}
    if exceptions_found != expected:
        raise AssertionError((expected, exceptions_found))
    return linear_stats, nodes, highest, sorted(exceptions_found)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=(4,-2), default=4)
    parser.add_argument("weights", type=int, nargs="*", default=[4])
    args = parser.parse_args()
    for w in args.weights:
        rows, nodes, hi, exceptions = certify(w, args.base)
        print(f"base {args.base}, weight {w}: linear (nodes, precision) {rows}, "
              f"ordinary nodes {nodes}, highest ordinary witness {hi}, "
              f"exceptions {exceptions}", flush=True)
