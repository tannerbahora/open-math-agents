from math import factorial

def valuation_two(value):
    value = abs(value)
    if not value:
        raise ValueError("zero has no finite valuation")
    return (value & -value).bit_length() - 1

def polynomial_values(x, degree):
    left, right = 1, x
    yield left
    for n in range(1, degree + 1):
        yield right
        left, right = right, (x + 2*n*(n+1))*right - n**4*left

def main():
    roots = []
    total = odd = even_degree = dyadic_degree = 0
    for x in range(-257, 258):
        for n, value in enumerate(polynomial_values(x, 64)):
            total += 1
            if value == 0:
                roots.append((n, x))
            if x % 2:
                assert valuation_two(value) == 2*valuation_two(factorial(n))
                odd += 1
            if n % 2 == 0:
                assert value != 0
                even_degree += 1
            if n >= 5 and ((n-1) & (n-2)) == 0:
                assert value != 0
                dyadic_degree += 1
    assert (total, odd, even_degree, dyadic_degree) == (33475, 16770, 16995, 2060)
    assert roots == [(1, 0)]
    print(f"{total} evaluations, {odd} odd inputs, {even_degree} even degrees, {dyadic_degree} power-of-two-plus-one degrees; zeros {roots}")

if __name__ == "__main__":
    main()
