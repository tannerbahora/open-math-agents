"""Recheck the extended bound by inverting the stable affine map on ternary blocks."""
from argparse import ArgumentParser
from time import monotonic


def binary_trits(width):
    values=[0]
    for i in range(1,width):
        place=3**i
        values += [n+place for n in values]
    return values


def cross_check(limit, threshold=2*3**45, width=80, split=19):
    # Compute the normalized power independently, keeping the modulus even
    # so that division by 2 in the base offset retains the desired residue.
    P=3**width
    big_modulus=2*P*P
    x=2
    for _ in range(width-1):
        x=x*x*x%big_modulus
    assert (x+1)%P==0
    unit=(x+1)//P % (2*P)
    assert unit%6==1
    base=(unit-1)//2
    prefix=3**split
    inv=pow(unit,-1,prefix)
    first_j=0
    power=1
    while (2*limit-1)*power-1<=threshold:
        first_j+=1
        power*=3
    assert first_j>=split-1
    worst_middle=split-1
    worst_output=(-1,None)
    checked=0
    tested_cofactors=0
    for block in binary_trits(split):
        residue=(block-base)*inv%prefix
        assert residue%3==0
        for k in range(residue,limit,prefix):
            tested_cofactors+=1
            value=(base+unit*k)%P
            assert value%prefix==block
            rest=value//prefix
            for i in range(split,width):
                rest,d=divmod(rest,3)
                if d==2:
                    break
            else:
                raise AssertionError(('Increase stable width',k))
            worst_middle=max(i,worst_middle)
            nplus=power*(2*k+1)
            for j in range(first_j,i):
                n=nplus-1
                nplus*=3
                if n<=threshold:
                    continue
                checked+=1
                digits=pow(2,n,3**144)
                for pos in range(144):
                    digits,d=divmod(digits,3)
                    if d==2:
                        if pos>worst_output[0]:
                            worst_output=(pos,(j,k,n//2))
                        break
                else:
                    raise AssertionError(('Increase audit width',j,k,n))
    return worst_middle,checked,worst_output,tested_cofactors


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=10**10)
    args=parser.parse_args()
    start=monotonic()
    print('Valuation bound, checked exponents, latest output witness, eligible cofactors:',cross_check(args.limit))
    print('Seconds',round(monotonic()-start,3))
