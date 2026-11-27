"""Independent low-to-high digit audit of the infinite sparse-exponent argument.

The first verifier jumps to the first forbidden digit. This one consumes
exactly one input digit per transition and checks the next output digit.
"""
import argparse


def checked(condition, message):
    if not condition:
        raise ArithmeticError(message)


def coeff(base, width):
    # Independent construction by successively cubing and dividing as a polynomial.
    q = 3**width
    a, power = (base-1)//3, 1
    for _ in range(width):
        a = (a + 3*power*a*a*(1+power*a)) % q
        power = power*3 % q
    return a


def linear_width(base, r, budget, cap):
    if budget <= 0:
        return 0
    factor = base**r * coeff(base,cap) % (3**cap)
    frontier = [(factor*d//3, budget-1) for d in (1,2) if factor*d % 3 != 2]
    for pos in range(1,cap+1):
        if not frontier:
            return pos
        following = []
        for carry,left in frontier:
            for d in ((0,1,2) if left else (0,)):
                value = carry + factor*d
                if value % 3 != 2:
                    following.append((value//3, left-(d!=0)))
        frontier = following
    raise ArithmeticError("linear test used all positions")


def audit(weight, base=4, cap=192):
    # Each root's second component is its number of nonzero ternary digits.
    cut = {}
    linear = {}
    roots = ((0,0),(1,1),(4,2)) if base == 4 else ((0,0),(2,1),(8,2))
    for r, used in roots:
        width = linear_width(base,r,weight-used,cap)
        linear[r] = width
        # base**r < 3**(j+1); j >= width suffices for the linearization.
        cut[r] = max((base**r).bit_length(), width, 1)
    cap_power = 3**(cap+1)
    weights = [1]
    factors = [base % cap_power]
    for _ in range(cap):
        weights.append(3*weights[-1])
        factors.append(pow(factors[-1],3,cap_power))
    squared = [v*v % cap_power for v in factors]
    # Beyond the largest exceptional prefix, only the weight and the image matter.
    frontier = [(0, 1, weight)]
    limit = 1+max(cut)
    seen = 0
    for i in range(cap):
        if not frontier:
            return linear, seen, i
        scale = weights[i]
        following = []
        for prefix,value,left in frontier:
            seen += 1
            if prefix in cut and (left == 0 or i >= cut[prefix]):
                continue
            if value//weights[i+1] % 3 != 2:
                following.append((prefix, value, left))
            if left:
                for d,f in ((1, factors[i]), (2, squared[i])):
                    v = value*f % cap_power
                    if v//weights[i+1] % 3 != 2:
                        following.append((min(limit,prefix+d*scale),v,left-1))
        frontier = following
    checked(not frontier, "ordinary test used every position")
    return linear, seen, cap


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=(4,-2), default=4)
    parser.add_argument("weights", type=int, nargs="*", default=[4])
    args = parser.parse_args()
    for w in args.weights:
        linear, states, depth = audit(w,args.base)
        print(f"base {args.base}, weight {w}: linear widths {linear}, ordinary states {states}, "
              f"all branches closed by exponent position {depth}",flush=True)
