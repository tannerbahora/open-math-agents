"""Exact finite checks complementing the all-valuation cofactor congruence."""
from collections import Counter
from time import monotonic


def first_two(residue, width):
    for i in range(width):
        residue, digit = divmod(residue, 3)
        if digit == 2:
            return i
    return None


def classify(limit=10**6, audited_width=96):
    small = [k for k in range(limit) if (2*k+1)%3]
    modulus = 3**audited_width
    potential_solutions = []
    last_witness = (-1, None)
    checked = 0
    widths = []
    for j in range(130):
        T = 3**j
        P = 3*T
        b = pow(2,T-1,P*P)//P
        a = 2*b+1
        # Survivors from the preceding width already pass its lower digits by stability.
        small = [k for k in small if (b+a*k)%P < 2*T]
        widths.append(len(small))
        if not small:
            all_j_ge = j
            break
        for k in small:
            m = (T-1)//2 + T*k
            boundary = first_two(pow(4,m,modulus), audited_width)
            checked += 1
            if boundary is None:
                potential_solutions.append((m,j,k))
            elif boundary > last_witness[0]:
                last_witness = (boundary,(m,j,k))
    else:
        raise AssertionError("The large-valuation sieve did not close")
    assert sorted(potential_solutions) == [(0,0,0),(1,1,0),(4,2,0)]
    for m,_,_ in potential_solutions:
        assert first_two(4**m, 2*m+2) is None
    print("All j >=", all_j_ge, "eliminated by the uniform window")
    print("Surviving pairs for j <", all_j_ge, "checked directly:", checked)
    print("Largest index of first forbidden digit:", last_witness)
    print("Exact surviving (m,j,k):", potential_solutions)
    print("Counts surviving each stable prefix:", widths)


if __name__ == "__main__":
    started = monotonic()
    classify()
    print("seconds", round(monotonic()-started, 3))
