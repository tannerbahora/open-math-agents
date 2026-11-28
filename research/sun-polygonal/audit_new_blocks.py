"""Independently check the new seven- and eleven-order polygonal blocks."""

def polygon(order, index):
    return (order - 2) * index * (index - 1) // 2 + index


def check_block(variables, constant, scale, quadratic, triangular=False):
    # The variables occupy disjoint slots. Three values determine each quadratic.
    baseline = 0
    for weight, slots in zip(quadratic, variables):
        def subtotal(value):
            return sum(polygon(order, slope * value + shift)
                       for order, slope, shift in slots)
        first = subtotal(0)
        baseline += first
        for value in (1, 2):
            term = value * (value + 1) // 2 if triangular else value * value
            assert subtotal(value) == first + scale * weight * term
    assert baseline == constant


def check_cover(orders, variables, free, constant, scale, index_limit, choices):
    occupied = [s for group in variables for s, _, _ in group]
    assert sorted(occupied + [free]) == list(orders)
    bases = {}
    for h in range(index_limit):
        b = constant + polygon(free, h)
        bases.setdefault(b % scale, b)
    assert len(bases) == scale
    cap = max(bases.values()) + 1

    # Compute exact attainable sums for all the positions in ascending order.
    bits, mask = 1, (1 << cap) - 1
    for order in orders:
        previous, bits = bits, 0
        for index in range(choices):
            bits |= previous << polygon(order, index)
        bits &= mask
    assert bits == mask
    return cap


seven = [
    [(8, 5, 2), (14, 1, 3)],
    [(10, 3, 3), (12, 3, 1)],
    [(9, 6, 4), (13, 6, 3)],
]
eleven = [
    [(18, 6, 1), (22, 6, 0)],
    [(13, 8, 0), (15, 3, 0), (21, 5, 1)],
    [(16, 9, 1), (20, 9, 0)],
    [(12, 2, 5), (17, 13, 0), (19, 1, 0)],
]

if __name__ == "__main__":
    check_block(seven, 157, 162, (1, 1, 4), triangular=True)
    assert check_cover(range(8, 15), seven, 11, 157, 162, 242, 128) == 260_679
    check_block(eleven, 108, 648, (1, 1, 2, 2))
    assert check_cover(range(12, 23), eleven, 14, 108, 648, 648, 180) == 2_508_528
    print("Verified both identities, every residue, and both complete finite ranges.")
