# Limits of the least-prime rows in A229610

Clark Kimberling defined a prime array by starting each row at the least prime absent from previous rows and following each term $p$ by the least prime strictly greater than $3p$. His 2013 conjecture gives the first six decimals of the first four row limits. With the first index equal to zero, let $p_k$ be the $k$th entry and let $c=\lim p_k/3^{k+1}$. Every row has this finite limit, and the following bounds are strict. [OEIS A229610](https://oeis.org/A229610)

| Start | Lower bound for $c$ | Upper bound for $c$ |
| ---: | ---: | ---: |
| 2 | 0.928655343 | 0.928655366 |
| 3 | 1.447047193 | 1.447047227 |
| 5 | 2.038260087 | 2.038260135 |
| 13 | 4.753271825 | 4.753271936 |

## All rows converge

Write $F(p)$ for the next prime above $3p$. Each row grows by a factor greater than three. Its reciprocals have finite sum, so Euler’s divergence theorem for the sum of reciprocals of primes leaves infinitely many primes outside every finite family of rows. This ensures each least unused prime exists. The first three rows begin $2,7,23$, $3,11,37$, and $5,17,53$. These increasing prefixes show that the first four starts are $2,3,5,13$.

The normalized terms $r_k=p_k/3^{k+1}$ increase. Set

$$
d_k=
\begin{cases}
1/170000000000,&75\le k<2500,\\
1/(10k^3),& k\ge 2500.
\end{cases}
$$

We show $F(p_k)\le3p_k(1+d_k)$ for $k\ge75$. Write $X=3p_k$. Since $p_0\ge2$ and $p_k\ge2\cdot 3^k$, we have $X>e^k$.

- For $75\le k<2500$, put $Y=X(1+d_k)$. Cully-Hugill and Lee’s Theorem 1 and corrected Table 2 at $\log x_0=75$ guarantee a prime in $(Y(1-1/\Delta),Y]$, with $\Delta=174043000000$. The inequality $\Delta-1>170000000000$ gives $Y(1-1/\Delta)>X$. The least prime above $X$ is therefore at most $Y$. [Cully-Hugill and Lee](https://arxiv.org/pdf/2103.05986v3)
- For $k\ge2500$, Axler’s Theorem 4 gives a prime in $(X,X(1+0.087/(\log X)^3)]$. Since $X>e^k$ and $0.087<0.1$, the upper endpoint is below $X(1+d_k)$. [Axler, Integers 18, A52](https://math.colgate.edu/~integers/s52/s52.pdf)

The integral estimate for the decreasing function $t^{-3}$ gives

$$
\sum_{k=75}^{\infty}d_k\le
D:=\frac{2500}{170000000000}+\frac{1}{20\cdot2499^2}
<2.3\cdot10^{-8}.
$$

For a finite product, $(1+d_i)\le(1-d_i)^{-1}$ and $\prod_i(1-d_i)\ge 1-\sum_i d_i$. Thus $r_k\le r_{75}/(1-D)$ for every $k\ge75$. Every row converges by monotonicity and boundedness.

## Computing the four intervals

Deterministic trial division calculates each true $p_{22}$. Hence $r_{22}\le c$. For the upper bound, choose any prime path $v_0=p_0$, $v_{k+1}>3v_k$ through step 75. Since $F$ is increasing in the weak sense, $p_k\le v_k$ follows by induction. The proof above gives $c\le v_{75}/(3^{76}(1-D))$.

| Start | Certified $v_{75}$ |
| ---: | ---: |
| 2 | 1694610609069473207420119933436035073 |
| 3 | 2640572244514253243878687059830898689 |
| 5 | 3719417748768050960930092234768908289 |
| 13 | 8673772156715390077953368409631621121 |

The verifier checks all 959 prime certificates using exact arithmetic. Lucas certificates supply complete factorizations of $p-1$. The remaining primes have Proth certificates. Each prime used as a factor is itself certified, down to 2. The program checks the strict inequalities for all 300 transitions and computes both ends of the displayed intervals as rational numbers. Run `python verify_prime_rows.py` next to the data file. [Verification program](verify_prime_rows.py) · [Certificate data](prime_paths.json)

## Formal verification

The pinned Lean kernel has checked both finite bounds for all four rows and the implication from the two published prime-interval estimates to the claimed limits. Each audited theorem uses only the project’s allowed axioms. The two published analytic estimates still need formal proofs in the pinned library. [Finite lower bounds and analytic implication](https://github.com/tannerbahora/open-math-agents/actions/runs/46358578724/job/141648504009) · [Finite upper bounds and analytic implication](https://github.com/tannerbahora/open-math-agents/actions/runs/46358578724/job/141648503957)

## Positivity and growth across rows

Let \(s_r\) be the first prime in row \(r\), let \(F\) denote the successor rule above, and set \(d=3\). Passing to the next row removes \(s_r\) from the unused primes and cannot add any primes back. Each finite set of rows leaves infinitely many primes unused by the reciprocal-sum argument above. Thus the starts \(s_r\) strictly increase and tend to infinity.

The successor rule is nondecreasing. For a fixed \(m\), eventually \(s_r\ge F^m(2)\), so \(F^k(s_r)\ge F^{k+m}(2)\) for every \(k\). Divide by \(d^{k+1}\) and take the limit in \(k\). We obtain \(c_r\ge d^m c_0\) for all sufficiently large \(r\). The certified first-row bound gives \(c_0>0\). Taking \(m=0\) gives positivity in every row, and taking \(m\) arbitrarily large proves \(c_r\to+\infty\) across the rows. This is an ordinary proof using the bounds above.
