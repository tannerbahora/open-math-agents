"""Verify the finite certificates in Sun's OEIS A160324 diagonal conjecture.

Run with Python 3.10+ and no dependencies. Each of the 59 successful rows
covers every nonnegative n, by the progression argument in README.md.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Recipe:
    scale: int
    weights: tuple
    period: int
    good_quotients: tuple
    groups: tuple


def polygon(k, x):
    return (k - 2) * x * (x - 1) // 2 + x


def pair(k, step=1):
    return ((k, step, 1), (k + 4, step, 0))


def recipe(m):
    # Each triple is (polygonal order, slope, offset). A group uses a single
    # square variable x, placing slope*x + offset in the indicated slots.
    if m == 7:
        return Recipe(72, (1, 2, 5), 5, (1, 2, 3, 4),
                      (pair(8, 3), pair(9, 4), pair(10, 6)))
    if m == 8:
        k, groups = 12, (pair(12), ((11, 2, 0), (14, 1, 1)), pair(9, 2))
    elif m == 9:
        k, groups = 24, (((11, 2, 0), (14, 1, 1)), pair(12, 2),
                         ((10, 2, 0), (15, 2, 0), (17, 2, 1)))
    elif m in (10, 11):
        k, groups = 15, (pair(15), ((13, 2, 0), (18, 1, 1)),
                         ((12, 1, 1), (14, 2, 0), (16, 1, 0), (20, 1, 1)))
    elif m == 12:
        k, groups = 20, (pair(20), ((13, 1, 0), (14, 2, 1), (23, 1, 0)), pair(15, 2))
    elif m == 13:
        k, groups = 18, (pair(18), ((16, 1, 1), (20, 1, 1), (21, 1, 0), (23, 1, 0)),
                         ((14, 2, 0), (15, 1, 1), (25, 1, 0), (26, 1, 1)))
    elif 14 <= m <= 18:
        groups = tuple(pair(m+i) + pair(m+11-i) for i in range(1, 4))
        return Recipe(2*m + 11, (1, 1, 1), 4, (1, 2), groups)
    elif 19 <= m <= 65:
        groups = tuple(pair(m+i) + pair(m+13-i) for i in range(1, 5))
        return Recipe(2*m + 13, (1, 1, 1, 1), 1, (0,), groups)
    else:
        raise ValueError(f"unsupported order count {m}")
    return Recipe(k, (1, 2, 3), 2, (1,), groups)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_identities(m, rec):
    available = set(range(m+1, 2*m+1))
    constant = 0
    require(len(rec.weights) == len(rec.groups), "wrong number of square variables")
    for weight, group in zip(rec.weights, rec.groups):
        quadratic = linear = 0
        for k, a, b in group:
            require(k in available and a > 0 and b >= 0, "invalid or repeated slot")
            available.remove(k)
            quadratic += (k-2) * a*a
            linear += a * ((k-2) * (2*b-1) + 2)
            constant += polygon(k, b)
        require(quadratic == 2*rec.scale*weight and linear == 0, "incorrect polynomial identity")
    return constant, sorted(available)


def minimum_residue_sums(orders, modulus):
    # P_k(x+2M) - P_k(x) is divisible by M. P_k(x) increases for x >= 0.
    best = {0: 0}
    for k in orders:
        choices = {}
        for x in range(2*modulus):
            value = polygon(k, x)
            choices.setdefault(value % modulus, value)
        new = {}
        for r, subtotal in best.items():
            for s, value in choices.items():
                residue = (r+s) % modulus
                cost = subtotal+value
                if residue not in new or cost < new[residue]:
                    new[residue] = cost
        best = new
    return best


def progression_threshold(m):
    rec = recipe(m)
    constant, unused = verify_identities(m, rec)
    modulus = rec.scale * rec.period
    bounds = {}
    for r, subtotal in minimum_residue_sums(unused, modulus).items():
        base = constant+subtotal
        for q in rec.good_quotients:
            residue = (constant+r+rec.scale*q) % modulus
            if residue not in bounds or base < bounds[residue]:
                bounds[residue] = base
    require(len(bounds) == modulus, f"some residues are missing at m={m}")
    return modulus, max(bounds.values())


def verify_prefix(m, stop):
    # Bit n is set exactly when the processed polygonal orders can sum to n.
    # Only shifts of the previous row may contribute to the next row.
    limit = (1 << stop) - 1
    reachable = 1
    for order in range(m+1, 2*m+1):
        new = 0
        x = 0
        while (v := polygon(order, x)) < stop:
            new |= (reachable << v) & limit
            x += 1
        reachable = new
    require(reachable == limit, f"missing prefix value for m={m}")


if __name__ == "__main__":
    import json
    import sys
    export = sys.argv[1:] == ["--json"]
    if not export:
        print("m  modulus  threshold (all smaller n separately verified)")
    rows = []
    for m in range(7, 66):
        modulus, stop = progression_threshold(m)
        verify_prefix(m, stop)
        if export:
            r = recipe(m)
            rows.append(dict(m=m, scale=r.scale, weights=r.weights, groups=r.groups, threshold=stop))
        else:
            print(f"{m:2} {modulus:7} {stop:10}")
    if export:
        print(json.dumps(rows))
