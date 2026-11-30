"""Verify the 20,000,000,000 cofactor bound using a 3-adic power series.

Run with Python 3.8 or later. Saye's published computation covers exponents
16 through 2*3**45 inclusive. This program checks the smaller exponents, and
checks the cases above Saye's range for every k < 10**10, where
n = 3**j * (2*k+1) - 1 and 3 does not divide 2*k+1.
"""

from collections import Counter
from time import monotonic


COFACTOR_LIMIT = 20_000_000_000
SAYE_BOUND = 2 * 3**45
PREFIX_WIDTH = 17
STABLE_WIDTH = 63
OUTPUT_WIDTH = 120
CHUNK_WIDTH = 5
CHUNK_MODULUS = 3**CHUNK_WIDTH


def chunk_witness(chunk):
    for index in range(CHUNK_WIDTH):
        chunk, digit = divmod(chunk, 3)
        if digit == 2:
            return index
    return None


CHUNK_WITNESSES = tuple(chunk_witness(chunk) for chunk in range(CHUNK_MODULUS))


def first_two(value, width):
    """Find the first 2 in the padded ternary digits of 0 <= value < 3**width."""
    for offset in range(0, width, CHUNK_WIDTH):
        value, chunk = divmod(value, CHUNK_MODULUS)
        witness = CHUNK_WITNESSES[chunk]
        if witness is not None:
            return offset + witness
    return None


def stable_unit(width):
    """Compute the limit of U_j = (2**(3**j) + 1) / 3**(j+1) modulo 3**width.

    Binomial expansion of (1-3)**(3**j) expresses U_j as a sum with term
    (-1)**(t+1) * 3**(t-1) * binom(3**j-1,t-1) / t. For fixed t the binomial
    coefficient tends 3-adically to binom(-1,t-1) = (-1)**(t-1).
    The resulting limit is sum(3**(t-1)/t for t >= 1). Terms with t > 2*width
    in either expansion vanish modulo 3**width since v_3(t) <= (t-1)/2.

    Also U_(j+1)-U_j = 3**(j+1) * U_j**2 * (3**j * U_j - 1), so the
    limit already agrees with U_j modulo 3**(j+1).
    """
    modulus = 3**width
    result = 0
    for t in range(1, 2 * width + 1):
        denominator = t
        valuation = 0
        while denominator % 3 == 0:
            denominator //= 3
            valuation += 1
        result += 3**(t - 1 - valuation) * pow(denominator, -1, modulus)
    return result % modulus


def clean_words(width):
    """Generate all width-trit words with units digit 0 and other digits 0 or 1."""
    words = [0]
    for index in range(1, width):
        place = 3**index
        words += [place + word for word in words]
    return words


def prefix_roots(base, unit, width):
    modulus = 3**width
    inverse = pow(unit, -1, modulus)
    for word in clean_words(width):
        yield (word - base) * inverse % modulus


def verify():
    limit = COFACTOR_LIMIT // 2
    largest_cofactor = 2 * (limit - 1) + 1
    small = [n for n in range(16) if first_two(2**n, 16) is None]
    if small != [0, 2, 8] or largest_cofactor % 3 == 0:
        raise AssertionError((small, largest_cofactor))
    first_j = 0
    while 3**first_j * largest_cofactor - 1 <= SAYE_BOUND:
        first_j += 1
    last_covered = 3**(first_j - 1) * largest_cofactor - 1
    if first_j != 25 or last_covered != 5_648_590_729_337_570_463_518:
        raise AssertionError((first_j, last_covered))

    modulus = 3**STABLE_WIDTH
    unit = stable_unit(STABLE_WIDTH)
    base = (unit - 1) * pow(2, -1, modulus) % modulus
    if unit % 3 != 1 or base % 3 != 0 or first_j + 1 < PREFIX_WIDTH:
        raise AssertionError("The prefix filter would omit admissible cofactors")

    # At the exact valuation, k mod 3 is 0 or 2. The middle block starts
    # with k mod 3, so any clean block has units digit 0.
    survivors_19 = sum(
        1 + (limit - 1 - r) // 3**19 for r in prefix_roots(base, unit, 19)
    )
    stride = 3**PREFIX_WIDTH
    output_modulus = 3**OUTPUT_WIDTH
    start_power = 3**first_j
    survivors = 0
    checked = Counter()
    max_middle = -1
    max_output = (-1, None)
    for root in prefix_roots(base, unit, PREFIX_WIDTH):
        if root % 3 != 0:
            raise AssertionError(root)
        for k in range(root, limit, stride):
            survivors += 1
            block_tail = ((base + unit * k) % modulus) // stride
            witness = first_two(block_tail, STABLE_WIDTH - PREFIX_WIDTH)
            if witness is None:
                raise AssertionError(("Increase stable width", k))
            middle_index = PREFIX_WIDTH + witness
            max_middle = max(max_middle, middle_index)
            # The first j+1 digits of the stable block are the actual middle
            # block. Its first 2 rules out all j >= middle_index at once.
            n_plus_one = (2*k + 1) * start_power
            for j in range(first_j, middle_index):
                n = n_plus_one - 1
                n_plus_one *= 3
                if n <= SAYE_BOUND:
                    continue
                checked[j] += 1
                digit = first_two(pow(2, n, output_modulus), OUTPUT_WIDTH)
                if digit is None:
                    raise AssertionError(("Increase output width", j, k, n))
                if digit > max_output[0]:
                    max_output = digit, (j, k, n, n // 2)

    print("Exceptional n below 16:", small)
    print("Largest normalized odd cofactor:", largest_cofactor)
    print("Maximum n at j=24:", last_covered, "Saye bound:", SAYE_BOUND)
    print("17-digit and 19-digit cofactor counts:", survivors, survivors_19)
    print("Largest first 2 in a stable middle block:", max_middle)
    print("Pairs above Saye's bound:", sum(checked.values()))
    print("Range of directly tested j:", min(checked), max(checked))
    print("Latest first 2, and (j, k, n, m):", max_output)


if __name__ == "__main__":
    start = monotonic()
    verify()
    print("Seconds:", round(monotonic() - start, 2))
