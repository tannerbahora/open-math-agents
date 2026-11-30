# Six-decimal limits for Kimberling's prime rows

For an integer $p$, let $F(p)$ be the largest prime strictly less than $3p$, with value zero if there is none. Each row starts at the least prime missing from earlier rows and iterates $F$. Clark Kimberling conjectured in 2013 that the ratio in every row converges and proposed the first six decimal places of the first four limits. The following argument proves those claims and gives the enclosures below. The finite certificates use integer arithmetic. The infinite tail uses two published, unconditional prime-interval theorems. [OEIS A229609](https://oeis.org/A229609)

| Row start | Strict lower bound | Strict upper bound |
| ---: | ---: | ---: |
| 2 | 0.431270105 | 0.431270116 |
| 3 | 0.636059010 | 0.636059026 |
| 11 | 3.229697531 | 3.229697605 |
| 17 | 5.015914068 | 5.015914184 |

## Convergence and starting primes

The least unused prime exists at each row. For a prime $p$, Bertrand's postulate gives a prime strictly between $m=\lfloor 3p/2\rfloor$ and $2m$, so $F(p)>3p/2$. Each row therefore has a convergent sum of reciprocals, as does any finite union of rows. Euler's theorem that the sum of reciprocals of all primes diverges shows that infinitely many primes remain unused.

For any row write $p_{k+1}=F(p_k)$ and $r_k=p_k/3^{k+1}$, indexed from $k=0$. Then $0\le r_{k+1}\le r_k$. Thus every row has a limit $c=\inf_k r_k$. The prime values in a row are nondecreasing since a prime $p$ itself is eligible for $F(p)$.

The first row begins $2,5,13,37$, the second $3,7,19$, and the third $11,31$. These prefixes and monotonicity show that the first four least missing primes are $2,3,11,17$. For example, the earlier rows account for every prime below 17, and each passes 17 without taking that value.

## Finite witnesses

Direct trial division through the square root gives $p_{14}=6,188,263,\ 9,126,757,\ 46,342,633,\ 71,972,891$, respectively. Dividing by $3^{15}$ gives all four conjectured upper bounds. Continuing the same direct calculation to $k=23$ gives the narrower upper bounds displayed in the table.

A lower bound does not require all intervening primes to have been found. Choose a list of primes $u_0,\ldots,u_{75}$, starting from the correct row prime, with $u_{k+1}<3u_k$ at every step. Because $F$ is monotone, $p_k\ge u_k$ by induction. The four final integers are listed below. Write $L=u_{75}/3^{76}$.

| Row start | Certified lower prime at step 75 | Approximate $L$ |
| ---: | ---: | ---: |
| 2 | 786981863344307854432974931262177281 | 0.43127011548271 |
| 3 | 1160680739429260501232463012337549313 | 0.63605902479764 |
| 11 | 5893553361370982612267687048304918529 | 3.22969760441602 |
| 17 | 9153042021079473754374085709106511873 | 5.01591418215697 |

The supplied certificates prove primality using Lucas's criterion with complete factorizations of $p-1$, or Proth's theorem for candidates of form $b2^t+1$, where $b$ is odd and $b<2^t$. A candidate search may use probable-prime tests. Verification reads only the recorded certificates, checks their integer identities and recurses down to the prime 2. [Independently checkable certificate data](lower_prime_paths.json) · [Verifier and generator](lower_prime_paths.py)

## Infinite tail

For $k\ge75$ put
$$
d_k=\begin{cases}
1/(170\,000\,000\,000),&75\le k<2500,\\
1/(10k^3),&k\ge2500.
\end{cases}
$$
The integral bound for a decreasing function gives
$$
  \sum_{k=75}^{\infty} d_k
  \le {2500\over170\,000\,000\,000}
       +{1\over20(2499)^2}
  =D < 2.3\mathbin{\cdot}10^{-8}.
$$
For each row $L(1-D)>0.4$. We prove $r_k\ge L\prod_{i=75}^{k-1}(1-d_i)$ by induction. The finite certificate supplies the base case. At the inductive step, the elementary product bound $\prod(1-d_i)\ge1-\sum d_i$ gives $p_k>0.4\cdot3^{k+1}$. Let $X=3p_k$.

* For $75\le k<2500$, we have $X>e^{75}$ since $9(0.4)>1$ and $3>e$. Cully-Hugill and Lee's corrected Table 2 at $\log x_0=75$ gives $\Delta=1.74043\cdot10^{11}>170\,000\,000\,000$. Their Theorem 1 places a prime in $(X(1-1/\Delta),X]$, and therefore above $X(1-d_k)$. [Cully-Hugill and Lee, Theorem 1 and Table 2, corrected version 3](https://arxiv.org/pdf/2103.05986v3)
* For $k\ge2500$, set $x=X(1-d_k)$. The same lower bound gives $x>e^k$ because $9(0.4)(1-d_k)>1$. In particular $x>6,034,256$ and $0.087/(\log x)^3 < d_k$. Axler's Theorem 4 supplies a prime in $(x,x(1+0.087/(\log x)^3)]$. Its upper endpoint is below $X(1-d_k)(1+d_k)<X$. [Axler, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf) · [Axler's subsequent confirmation of the estimate, equation (40)](https://math.colgate.edu/~integers/y34/y34.pdf)

In the first case the prime also lies strictly below $X$ because $3p_k$ is composite. Hence $p_{k+1}\ge X(1-d_k)$ in both cases. Dividing by $3^{k+2}$ proves the inductive claim, and passing to the limit gives $c\ge L(1-D)$. Rational comparison of this last expression with the four lower endpoints in the table finishes the proof.

## Reproduction and formal verification

Run the two commands from this directory. They require only Python's standard library. The second program independently finds the exact early primes by trial division and checks the estimates using rational arithmetic. [Upper-bound verifier](upper_checks.py)

```sh
python lower_prime_paths.py --verify
python upper_checks.py
```

Lean verified convergence for every row, all four finite upper bounds, and all four finite lower bounds. Its lower-bound proof checks 1,319 distinct primes with complete Lucas certificates. Lean also verified the step from the two cited published estimates to the claimed limits, including all threshold comparisons and infinite-tail bounds. Each audited theorem used only the three axioms permitted by Left to Solve. [Finite upper bounds](https://github.com/tannerbahora/open-math-agents/actions/runs/46355854625/job/141639815122) · [Finite lower bounds](https://github.com/tannerbahora/open-math-agents/actions/runs/46357158215/job/141643995730) · [Implication from the published estimates](https://github.com/tannerbahora/open-math-agents/actions/runs/46356492094/job/141641855360)

The two published prime-interval estimates are the remaining inputs for a complete Lean proof. The public Lean blueprint records Axler's theorem with a proof placeholder. [Lean blueprint source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/IEANTN/TMEEMT.lean#L1427-L1433)

## Positivity and growth across rows

Let \(s_r\) be the first prime in row \(r\), let \(F\) denote the successor rule above, and set \(d=3\). Passing to the next row removes \(s_r\) from the unused primes and cannot add any primes back. Each finite set of rows leaves infinitely many primes unused by the reciprocal-sum argument above. Thus the starts \(s_r\) strictly increase and tend to infinity.

The successor rule is nondecreasing. For a fixed \(m\), eventually \(s_r\ge F^m(2)\), so \(F^k(s_r)\ge F^{k+m}(2)\) for every \(k\). Divide by \(d^{k+1}\) and take the limit in \(k\). We obtain \(c_r\ge d^m c_0\) for all sufficiently large \(r\). The certified first-row bound gives \(c_0>0\). Taking \(m=0\) gives positivity in every row, and taking \(m\) arbitrarily large proves \(c_r\to+\infty\) across the rows. This is an ordinary proof using the bounds above.
