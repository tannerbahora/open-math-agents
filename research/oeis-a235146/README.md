# A counterexample at index 9 of OEIS A235146

The least integer with preperiod 9 is **133819379**. Its binary expansion is `111111110011110101111110011`. It has nine runs, so A056539 reverses its bits without complementing them. The reversal is **108969215 = 5 × 21793843**, which is smaller than 133819379. This contradicts Antti Karttunen’s conjecture that A056539 exceeds each positive term of A235146. The witness is prime and its reversal is composite, as the other two parts of the conjecture predict. [OEIS A235146](https://oeis.org/A235146) · [A056539](https://oeis.org/A056539) · [project statement at merge](https://github.com/lefttosolve2/open-math-agents/blob/e59379ec1a6a7997fb636f7e939acb0e6ec4607e/statements/oeis-a235146.lean)

## The orbit and its preperiod

Let R reverse the ordinary binary expansion of a positive integer without padding it with zeros. Define F on prime factors by keeping 2 and mapping every odd prime p to R(p), counting multiplicities. Multiply the resulting factors to obtain F(n), with F(0) = 0 and F(1) = 1. The preperiod of n is the least j for which the value after j iterations recurs at a strictly later iteration. A235146 gives the least n of each preperiod. [OEIS A235027](https://oeis.org/A235027) · [A235145](https://oeis.org/A235145)

| Iteration | F iterated on 133819379 |
| ---: | ---: |
| 0 | 133819379 |
| 1 | 108969215 |
| 2 | 133819385 |
| 3 | 117506725 |
| 4 | 154460075 |
| 5 | 287252875 |
| 6 | 203616875 |
| 7 | 409556875 |
| 8 | 535390625 |
| 9 | 547421875 |
| 10 | 547421875 |

The entries through iteration 9 are distinct. The last two agree. Direct trial division and iteration produce the factors at every step in [orbit.txt](orbit.txt).

## Why the exhaustive search proves minimality

For an odd prime p, the odd number R(p) has the same binary length as p and R(R(p)) = p. When R(p) is prime, p enters a cycle immediately. When R(p) is composite, each prime factor r of R(p) satisfies r ≤ R(p)/3 < p because R(p) < 2p. This gives a well-founded definition of depth on the primes, in increasing order.

* Set d(2) = 0. Set d(p) = 0 when R(p) is prime.
* For composite R(p), set d(p) to one plus the greatest depth among the prime factors of R(p).

For any n ≥ 2 write D(n) for the greatest d(p) among its prime factors. Set D(0) = D(1) = 0. When D(n) > 0, applying F decreases D by exactly one. A factor of maximal positive depth has a descendant of depth one less, all other positive-depth factors have descendants of at most that depth, and factors of depth zero stay at depth zero. At depth zero, F² fixes the product because every prime factor is fixed or paired with its binary reversal. Thus every state before iteration D(n) has a distinct positive depth, every later state has depth zero, and the state at iteration D(n) repeats at most two steps later. This proves that D(n) is precisely the preperiod in the project statement. If n has positive preperiod d, a prime factor p ≤ n has preperiod exactly d. Hence looking for the least prime of depth d suffices over all natural numbers.

[binary_records.cpp](binary_records.cpp) visits odd primes in increasing order and factors their reversals with a smallest-prime-factor sieve. Scanning through 268435455 gives the following least primes.

| Depth | Least prime | Binary reversal |
| ---: | ---: | ---: |
| 1 | 19 | 25 |
| 2 | 139 | 209 |
| 3 | 719 | 973 |
| 4 | 4793 | 5033 |
| 5 | 23773 | 23965 |
| 6 | 260863 | 261503 |
| 7 | 2375231 | 4136713 |
| 8 | 21793843 | 26763877 |
| 9 | **133819379** | **108969215** |

The depth-zero minimum is 0. The five primes of depth nine through 268435455 are 133819379, 174767753, 237243173, 259044229 and 267249803. [Forward results and histogram](binary-records-28.csv)

## Independent inverse enumeration

[inverse_records.cpp](inverse_records.cpp) uses an Eratosthenes primality sieve and byte-table binary reversal. To find every odd prime of depth at least j through B, let M be the all-ones number of the same bit length as B. For j = 1, test all primes through B for composite reversal. For j ≥ 2, a candidate p satisfies R(p) = c × r for some odd c ≥ 3 and prime r of depth at least j − 1. Because R(p) ≤ M, it suffices to enumerate r through floor(M/3). Conversely every such odd multiple through M whose reversal is prime and at most B gives a prime of depth at least j. The algorithm collects these primes and removes duplicates at each stage.

For B = 133819378, the penultimate stage has six primes, and the final stage tests seven possible multiples. None yield a prime of depth nine within the bound. Running the same algorithm with B = 268435455 finds the same five primes as the forward census. [Strict exclusion](inverse-exclusion.csv) · [Larger inverse census](inverse-records-28.csv)

## A short verifier using divisibility by 3

[mod3_certificate.py](mod3_certificate.py) repeats the exclusion with trial division and a tighter bound. In an L-bit word, the weights of a digit and its reversal modulo 3 are related by the same sign for every digit, since 2 is congruent to −1 modulo 3. Consequently R(x) is congruent to (−1)^(L−1) × x modulo 3. If an odd prime p has composite reversal, p is greater than 3 and 3 cannot divide R(p). Every proper prime factor of R(p) then has an odd cofactor of at least 5 coprime to 3. The preceding inverse enumeration therefore works with floor(M/5) as the bound for child primes.

The depth-one base search now goes only through 1638. The remaining eight stages test 3491 products in total. At the penultimate stage, 21793843 is the only surviving prime. Its only admissible multiple is 5 × 21793843, whose reversal is 133819379. Running the verifier with bounds 133819378 and 133819379 gives respectively zero and one final candidate. [Stage counts](mod3-certificate.csv)

## Reproduce

The Python script requires Python 3.8 or later. Both C++ programs use only the C++17 standard library. The forward run shown here uses about 384 MiB for its two main tables. The inverse census uses about 16 MiB for the larger primality sieve.

```sh
python3 witness.py
python3 mod3_certificate.py
c++ -O2 -std=c++17 binary_records.cpp -o binary_records
./binary_records 28
c++ -O2 -std=c++17 inverse_records.cpp -o inverse_records
./inverse_records 133819378 9
./inverse_records 268435455 9
```

The C++ output files record runs with the Microsoft compiler using `/O2 /EHsc /std:c++17`. Lean 4.33.1 has checked the complete disproof against the project statement, including the orbit, the finite search, and its coverage of all smaller inputs. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound` for `OMA.disproof`. [Verified Lean source](https://github.com/tannerbahora/open-math-agents/blob/cc1fde99bce4a6a61c1e989d88e3798918427bfe/research/oeis-a235146/lean/Combined.lean) · [Pinned checker run](https://github.com/tannerbahora/open-math-agents/actions/runs/46352440411/job/141628807832)

## The other two claims

For every positive index that has a least representative, the representative is prime and its binary reversal is composite. A separate Lean proof establishes both statements in full generality. It also formalizes the preperiod-of-a-product formula recorded in OEIS A235145. The inequality fails at index nine. [Lean source](https://github.com/tannerbahora/open-math-agents/blob/7462d17000d0eeb134b128917be15c75083ea553/research/oeis-a235146/lean/CompositeMax.lean) · [Compiler and axiom report](https://github.com/tannerbahora/open-math-agents/actions/runs/46352580643/job/141629245522) · [OEIS A235145](https://oeis.org/A235145)
