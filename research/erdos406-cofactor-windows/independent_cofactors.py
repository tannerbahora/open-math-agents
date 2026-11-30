"""Independent prefix-tree cross-check for the exact cofactor classification."""
from itertools import product


def allowed_blocks(radix):
    result = {0}
    unit = 1
    for _ in range(radix):
        result |= {v+unit for v in result.copy()}
        unit *= 3
    return result


def independent(limit=10**6, depth=35, output_digits=96):
    assert output_digits % 6 == 0
    output_mod = 3**output_digits
    clean_six = allowed_blocks(6)
    census = []
    survivors = []
    checked = 0
    ex = 2
    normalization_mod = 2 * 3**(2*depth)
    residues = [0]
    old_mod = 1
    for j in range(depth):
        p = old_mod * 3
        assert (ex+1) % p == 0
        u = ((ex+1)//p) % (2*p)
        assert u % 2 == 1
        base = (u-1)//2
        candidates = []
        for r in residues:
            for digit in range(3):
                lifted = r + digit*old_mod
                if lifted >= limit or (2*lifted+1)%3 == 0:
                    continue
                if ((base+u*lifted)//old_mod)%3 != 2:
                    candidates.append(lifted)
        residues = sorted(candidates)
        occurrences = sum((limit-1-r)//p+1 for r in residues)
        census.append(occurrences)
        if not residues:
            assert j == depth-1
            break
        # The exponents within a residue class form an ordinary arithmetic progression.
        step = pow(4, old_mod*p, output_mod)
        for r in residues:
            power = pow(4, (old_mod-1)//2+old_mod*r, output_mod)
            for k in range(r,limit,p):
                v = power
                for _ in range(output_digits//6):
                    v, block = divmod(v, 729)
                    if block not in clean_six:
                        break
                else:
                    survivors.append(((old_mod-1)//2+old_mod*k,j,k))
                power = power*step % output_mod
                checked += 1
        ex = ex**3 % normalization_mod
        old_mod = p
    assert census[-1] == 0
    assert sorted(survivors) == [(0,0,0),(1,1,0),(4,2,0)]
    print("Independent recurrence and prefix tree:", checked, "finite pairs,", survivors)
    print("Counts surviving each width:", census)


if __name__ == "__main__":
    independent()
