"""Exact cofactor sieve beyond the finite exponent bound verified by Saye (2022)."""
from argparse import ArgumentParser
from array import array
from time import monotonic


def first_two(n, width):
    for index in range(width):
        n, digit = divmod(n, 3)
        if digit == 2:
            return index
    return None


def classify(limit, exponent_limit, audit_digits=144):
    candidates = array('Q', [0])
    checked = 0
    largest_witness = (-1, None)
    finite_exceptions = []
    output_modulus = 3**audit_digits
    previous = 1
    for j in range(180):
        modulus = 3 * previous
        offset = pow(2,previous-1,modulus**2) // modulus
        slope = 2*offset+1
        assert slope%3 == 1
        next_candidates = array('Q')
        for root in candidates:
            # The slope is 1 modulo 3, so these are exactly the two lifts
            # that yield digit 0 or 1 in the next window position.
            middle = (offset+slope*root)//previous % 3
            for lift in ((-middle)%3, (1-middle)%3):
                r = root + lift*previous
                if r < limit and (2*r+1)%3:
                    next_candidates.append(r)
        candidates = next_candidates
        above = 0
        if previous*(2*limit-1)-1 > exponent_limit:
            for r in candidates:
                first = max(0,(exponent_limit+1-previous*(2*r+1))//(2*previous*modulus)+1)
                for k in range(r+first*modulus,limit,modulus):
                    m = (previous*(2*k+1)-1)//2
                    assert 2*m > exponent_limit
                    above += 1
                    d = first_two(pow(4,m,output_modulus),audit_digits)
                    if d is None:
                        finite_exceptions.append((j,k,m))
                    elif d > largest_witness[0]:
                        largest_witness = (d,(j,k,m))
        checked += above
        if above or not candidates:
            print(f'j={j:2}, residue classes={len(candidates):8}, finite checks={above:8}',flush=True)
        if not candidates:
            break
        previous = modulus
    else:
        raise AssertionError('Cofactor sieve failed to close')
    print('No passing cofactor at any j >=',j)
    print('Cases above published exponent threshold checked:',checked)
    print('Largest index of the first forbidden digit:',largest_witness)
    print('Candidates omitting two in the scanned digits:',finite_exceptions)
    return j,checked,largest_witness,finite_exceptions


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit',type=int,default=10**10)
    args=parser.parse_args()
    start=monotonic()
    assert classify(args.limit,2*3**45)[-1] == []
    print('Seconds',round(monotonic()-start,3))
