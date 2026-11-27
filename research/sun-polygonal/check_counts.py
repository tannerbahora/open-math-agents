"""Directly compare the two representation counts in the dimension-three identity."""
from math import isqrt
import sys


def polygon(k, x):
    return (k-2)*x*(x-1)//2+x


def signed_values(k, limit):
    # For k >= 4, both P_k(x) and P_k(-x) grow at least as fast as x*x
    # when x >= 1. Keep both if their values coincide, since order matters.
    r = isqrt(limit)
    return sorted(v for x in range(-r, r+1) if (v := polygon(k,x)) <= limit)


def pair_counts(first, second, limit):
    counts = [0]*(limit+1)
    for a in first:
        for b in second:
            if a+b > limit:
                break
            counts[a+b] += 1
    return counts


def main(limit):
    target = 12*limit+2
    signed_pairs = pair_counts(signed_values(5,limit), signed_values(6,limit), limit)
    all_squares = signed_values(4,target)
    two_squares = pair_counts(all_squares, all_squares, target)
    for n in range(limit+1):
        p = signed_pairs[n]+2*sum(signed_pairs[n-x*x] for x in range(1,isqrt(n)+1))
        q = 12*n+2
        r3 = two_squares[q]+2*sum(two_squares[q-x*x] for x in range(1,isqrt(q)+1))
        if 12*p != r3:
            raise ValueError((n,p,r3))
    print(f"Signed count identity verified directly for n=0..{limit}.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 20000)
