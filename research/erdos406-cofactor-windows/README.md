# Ternary windows for powers of four

Let `m ≥ 0` and write `2m+1 = 3^j(2k+1)`, allowing any such factorization. Set `P=3^(j+1)` and `b=floor(2^(3^j−1)/P)`. Number ternary digits from zero, starting with the units digit.

The first `j+1` digits of `4^m` are all one. The following `j+1` digits are the padded base-three expansion of `(b+(2b+1)k) mod P`, starting with the units digit of this residue. Consequently a test of the remaining positions needs only the quotient `floor(4^m/P²)`.

The general digit formula passed the project’s pinned Lean checker. [Reduction report](https://github.com/tannerbahora/open-math-agents/actions/runs/46350864923) · [Proof report](https://github.com/tannerbahora/open-math-agents/actions/runs/46351522522)

## Proof

Write `X=2^(3^j)`. The integer `X+1` is divisible by `P`. For `j=0` the quotient is 1. If `X=PU−1`, cubing shows the next quotient is `U + P·U²(3^j·U−1)`. In particular each quotient is odd and congruent to 1 modulo 3.

Let `Y=4^m`. Then `2Y=X^(2k+1)`. Expanding `(PU−1)^(2k+1)` modulo `P²` gives

```
2Y+1 ≡ P(2k+1)U (mod P²).
```

Thus `Y mod P=(P−1)/2`, whose ternary digits are precisely `j+1` ones. If `Q=floor(Y/P)`, the same congruence gives `2Q+1 ≡ (2k+1)U (mod P)`. At `k=0` the exact quotient identity is `U=2b+1`. Cancelling 2 modulo the odd integer `P` proves the window formula.

If `j` is the exact three-adic valuation of `2m+1`, then `k mod 3` is 0 or 2. The affine map `k ↦ b+(2b+1)k` permutes the residues modulo `P`, since its slope is 1 modulo 3. Its value is congruent to `k` modulo 3 because `b` is divisible by 3. At a maximal valuation, an admissible output block must therefore start with a zero in its units position. Each of its other `j` digits has two choices. Exactly `2^j` of the `2·3^j` maximal cofactor classes pass this necessary test.

## Fixed windows

The recurrence for `U` shows that `U mod 3^w` stabilizes for `j ≥ w−1`. The same is true of `b mod 3^w`, since `2b+1=U`. The first `w` digits of the block are therefore uniform at every sufficiently large valuation.

| Width | Range | Block modulo 3^width | Maximal cofactor classes passing |
|---|---|---|---|
| 5 | j ≥ 4 | 198 + 154k | 16 of 162 |
| 6 | j ≥ 5 | 198 + 397k | 32 of 486 |
| 7 | j ≥ 6 | 927 + 1855k | 64 of 1,458 |

For `k=21`, the five-digit block is `01010` and the six-digit block is `201010`. For `k=84`, the six-digit block is `000110` and the seven-digit block is `2000110`. These are strict improvements even among maximal valuations. The formulas are extensions of the earlier calculation for `k=0`. Lagarias studied the broader distribution of powers omitting a ternary digit. [Prior project calculation](https://github.com/tannerbahora/open-math-agents/tree/8000cc9cd0c9a019b02d4a1bb3b00dce658bcea5/research/erdos406-ternary-exponents) · [Lagarias, *Ternary expansions of powers of 2*](https://arxiv.org/abs/math/0512006)

## A bounded-cofactor classification

Aliyev's Lemma 3.1 gives the exact valuation of `2^(3^j)+1` and its cubing recurrence. Saye's Lemma 1(iii) lifts one trailing ternary digit and his Section 4 checks exponents through `2·3^45`. Idowu describes the permutation of all suffix residues in repunit coordinates and the counts of admissible suffixes. The cofactor cutoff below permits arbitrarily large exponents. [Aliyev, *Digits of powers of 2 in ternary numeral system*](https://nntdm.net/papers/nntdm-29/NNTDM-29-3-474-485.pdf) · [Saye, *On Two Conjectures Concerning the Ternary Digits of Powers of Two*](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf) · [Idowu, *Repunit Coordinates for the Erdős Ternary-Digit Problem*](https://arxiv.org/abs/2610.03789)

Suppose that removing every factor of 3 from `2m+1` leaves an odd integer smaller than two million. Among all such `m`, the only powers `4^m` omitting ternary digit 2 occur at `m=0,1,4`.

Two independent exact-integer programs check the finite arithmetic in this statement. For `k<1,000,000`, 666,667 classes have `3∤(2k+1)`. None passes the 35-digit cofactor window at valuations `j≥34`. The lower valuations leave 999,952 pairs `(j,k)` after window screening. Checking residues modulo `3^96` excludes every remaining pair apart from `(0,0),(1,0),(2,0)`. Each of the corresponding three powers has only digits 0 and 1. The largest position needed by the exact search was 71.

Run `python classify_cofactors.py` and `python independent_cofactors.py`. The first computes modular powers directly. The second cubes the normalized reference power, constructs a ternary prefix tree of eligible cofactors and traverses each remaining arithmetic progression by modular multiplication. This direct enumeration is independent of published exponent bounds. For the cutoff 2,000, Lean has checked the exclusion for every possible power of three dividing 2m+1. The theorem is `Cofactor406.bounded_cofactors`. [Lean source](https://github.com/tannerbahora/open-math-agents/blob/7462d17000d0eeb134b128917be15c75083ea553/research/oeis-a235146/lean/BoundedCofactors.lean) · [Compiler and axiom report](https://github.com/tannerbahora/open-math-agents/actions/runs/46352580643/job/141629245522)

Saye's published bound provides another check on the lower valuations. If `j≤32`, then the exponent `2m` is at most `3^32·1,999,999−1 = 3,706,038,524,683,493,148,158`, below `2·3^45 = 5,908,625,413,101,667,397,286`. At `j=33` the window leaves only `k=661,926`. This gives `m=3,679,689,504,108,114,395,059`, for which the zero-indexed ternary digit 71 of `4^m` equals 2. Together with the empty width-35 sieve, this yields the same all-valuation conclusion. [Saye, Section 4](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf)

## Extension using Saye's finite verification

If the three-free part of `2m+1` is smaller than **20,000,000,000**, the only `m` for which `4^m` omits the ternary digit 2 are `0,1,4`. This applies to every valuation `j`. Saye verified the range `16≤2m≤2·3^45`. Direct enumeration below 16 gives exactly the exponents `2m=0,2,8`. [Saye, Section 4](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf)

Write `2m+1=3^j(2k+1)` with `3∤(2k+1)` and `k<10^10`. The window formula filters cofactors `k` using its first `j+1` digits. For `j≤24` all exponents are covered by Saye. For `25≤j≤55`, exactly 335,981 pairs passing the window lie above Saye's bound. Each corresponding `4^m` has a forbidden digit among its lowest 115 ternary digits. The stable 57-digit window excludes every cofactor when `j≥56`.

Two programs reach these totals in about ten seconds each. `extended_cofactors.py` generates admissible cofactor residues one ternary digit at a time and computes the window origin from modular powers of 2 at each valuation. `inverse_cofactors.py` computes the stable origin once by cubing, then enumerates clean 19-digit output words beginning with a zero in the units place. Inversion of the affine map yields 2,255,471 eligible cofactors. For each one, the first digit 2 of the stable middle block bounds the valuations needing direct tests. Both programs find the latest first forbidden digit at index 114 for `j=54`, `k=3,416,942,853`, `m=198,694,328,285,442,239,733,292,110,591,207,241`.

A third implementation, `series_cofactors.py`, computes the stable normalized unit from the convergent 3-adic series `Σ(t≥1) 3^(t−1)/t`. It instead inverts a 17-digit window, reaches 5,074,782 eligible cofactors, and tests output digits in blocks of five. It independently gives the same 335,981 pairs, the same cutoff and witness, and verifies the 19-digit intermediate count. The script includes the elementary binomial derivation of the series and the small-exponent check.

## Reproduce the extended calculation

Each program uses only the Python standard library. Run it from this directory with its default bounds.

```sh
python extended_cofactors.py
python inverse_cofactors.py
python series_cofactors.py
```
