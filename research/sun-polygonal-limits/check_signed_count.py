"""Check Sun's count-preserving chart description for all triples within a bound."""

from argparse import ArgumentParser
from collections import defaultdict
from math import gcd, isqrt


def split(h, k):
    assert (h*h + 2*k*k) % 3 == 0
    sign = 1 if (h-k) % 3 == 0 else -1
    k *= sign
    return (h+2*k)//3, (h-k)//3, sign


def transfer(n, a, b, c):
    m = 6*n+1
    assert a*a+b*b+c*c == 2*m and a % 2 == 0 and b % 2 == c % 2 == 1
    r, u, v = a//2, (b+c)//2, (b-c)//2
    swap = v % 3 == 0
    if swap:
        u, v = v, u
    assert v % 3 and (u*u+2*r*r) % 3 == 0
    if u == r == 0:
        return None

    normalize = v % 2 == n % 2
    depth = 0
    first = 0
    if normalize:
        d = r
        h = u
        while h % 3 == d % 3 == 0:
            h //= 3
            d //= 3
            depth += 1
        for j in range(depth):
            sign = (1 if (h+4*d) % 3 else -1) if j == 0 else -1
            if j == 0:
                first = sign
            h, d = h+sign*4*d, 2*h-sign*d
            assert h % 3 != 0 and (h+d) % 3 == 0
        assert h*h+2*d*d == u*u+2*r*r
        X = h
        Y, Z, split_sign = split(v, d)
    else:
        X = v
        Y, Z, split_sign = split(u, r)
    assert m == X*X+3*Y*Y+6*Z*Z and Z % 2 == 0
    f, g = X+3*Y, X-Y
    fs = 1 if f % 6 == 5 else -1
    gs = 1 if g % 4 == 3 else -1
    f *= fs
    g *= gs
    assert f % 6 == 5 and g % 4 == 3 and 24*Z*Z+f*f+3*g*g == 4*m
    if gcd(a, gcd(b, c)) == 1:
        assert gcd(12*Z, gcd(2*f, 3*g)) == 1
    return (Z,f,g), (swap,normalize,depth,first,split_sign,fs,gs)


def check_n(n):
    total = 12*n+2
    origins = defaultdict(set)
    axial = inputs = largest_depth = 0
    for aa in range(0, isqrt(total)+1, 2):
        for bb in range(1, isqrt(total-aa*aa)+1, 2):
            square = total-aa*aa-bb*bb
            cc = isqrt(square)
            if cc*cc != square:
                continue
            for a in ((aa,-aa) if aa else (0,)):
                for b in (bb,-bb):
                    for c in (cc,-cc):
                        inputs += 1
                        result = transfer(n,a,b,c)
                        if result is None:
                            axial += 1
                            continue
                        target, chart = result
                        assert chart not in origins[target]
                        origins[target].add(chart)
                        largest_depth = max(largest_depth,chart[2])
    assert 3*axial <= 12
    return 3*inputs, len(origins), largest_depth


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through',type=int,default=1000)
    args = parser.parse_args()
    input_count = output_count = deepest = 0
    for n in range(args.through+1):
        inputs, outputs, depth = check_n(n)
        input_count += inputs
        output_count += outputs
        deepest = max(deepest,depth)
    for k in range(1,101):
        t = 3**k
        _, chart = transfer(t*t, 2*t, 2*t+1, 2*t-1)
        assert chart[2] == k
    print(f'{args.through+1} norms, {input_count} ordered three-square inputs, '
          f'{output_count} distinct signed outputs, maximum depth {deepest}; '
          'constructed primitive inputs also passed at all depths 1 to 100.')
