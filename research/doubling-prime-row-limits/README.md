# Six-decimal limits for Kimberling’s doubling rows

For each prime \(p\), let \(F(p)\) be the greatest prime strictly less than \(2p\). Clark Kimberling’s array starts each row at the smallest prime omitted by the earlier rows and iterates \(F\). The following strict enclosures prove the four six-decimal predictions in OEIS A229607. The first row is the sequence of Bertrand primes A006992, whose entry already records a more precise numerical value attributed to Thomas Ordowski in 2015. [A229607](https://oeis.org/A229607) · [A006992](https://oeis.org/A006992)

| Row start | Strict lower bound | Strict upper bound |
| ---: | ---: | ---: |
| 2 | 0.303976442 | 0.303976449 |
| 11 | 4.249137653 | 4.249137735 |
| 17 | 6.857407008 | 6.857407139 |
| 29 | 12.235210105 | 12.235210338 |

## Rows and convergence

Write \(p_0\) for the start of a row, \(p_{k+1}=F(p_k)\), and \(r_k=p_k/2^{k+1}\). The sequence \(r_k\) decreases and is nonnegative, so it converges to \(c=\inf_k r_k\). Bertrand’s postulate gives \(F(p)>p\) for every prime \(p\). For sufficiently large \(p\), Axler’s quartic prime-interval theorem, applied at \(3p/2\), places a prime above \(3p/2\) and below \(2p\). Each row therefore has a geometrically increasing tail and a convergent sum of prime reciprocals. Since the reciprocals of all primes have a divergent sum, infinitely many primes remain outside every finite union of rows. This justifies the recursive selection of each new start. [Axler, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf)

The first row begins \(2,3,5,7,13,23,43\), the second begins \(11,19,37\), and the third begins \(17,31\). Primality, these prefixes, and strict growth verify that the first four starts are \(2,11,17,29\).

## Finite bounds

Trial division through the square root checks the exact values of \(p_{36}\) shown below. Thus \(c\le p_{36}/2^{37}\). For a lower bound it suffices to choose a prime path \(u_0,\ldots,u_{450}\) starting at \(u_0=p_0\) with \(u_{k+1}<2u_k\) at each step. Monotonicity of \(F\) gives \(p_k\ge u_k\). Put \(L=u_{450}/2^{451}\).

| Start | Exact \(p_{36}\) | Approximate certified \(L\) |
| ---: | ---: | ---: |
| 2 | 41,778,204,911 | 0.303976447908050 |
| 11 | 583,997,043,373 | 4.249137734094074 |
| 17 | 942,474,860,693 | 6.857407138531723 |
| 29 | 1,681,594,504,267 | 12.235210337050173 |

The certificate file contains 1,474 Lucas certificates with complete factorizations of \(p-1\), 1,460 Proth certificates, and the base prime 2. For a Lucas witness the verifier checks \(g^{p-1}\equiv1\pmod p\) and \(\gcd(g^{(p-1)/q}-1,p)=1\) for every certified prime factor \(q\) of \(p-1\). For a Proth witness it verifies \(p=b2^t+1\) with odd \(0<b<2^t\) and \(g^{(p-1)/2}\equiv-1\pmod p\). The certificates and every path inequality can be checked independently of the procedure that selected the primes. [Certificate data](lower_prime_paths.json) · [Verifier](verify.py) · [Generator](make_paths.py)

## Bounding the infinite tail

Let \(s=69/100\). The inequality \(\log 2>s\) follows, for example, by bounding \(2\int_0^{1/3}(1-u^2)^{-1}du\) below by \(2\int_0^{1/3}(1+u^2)du=56/81\). For \(k\ge450\), set
\[
d_k=
\begin{cases}
1/(230\cdot10^9),&450\le k<875,\\
1/(250\cdot10^9),&875\le k<3850,\\
200/(sk)^4,&3850\le k .
\end{cases}
\]
Since \(t^{-4}\) is decreasing,
\[
\sum_{k=450}^{\infty}d_k\le
D=\frac{425}{230\cdot10^9}+\frac{2975}{250\cdot10^9}
 +\frac{200}{3s^4(3849)^3}
=\frac{366541835972306182489}{19387926082742068935000000000}
<1.9\cdot10^{-8}.
\]
For each of the four displayed rows, its finite certificate gives \(L(1-D)>0.3\).

We prove by induction that \(r_k\ge L\prod_{j=450}^{k-1}(1-d_j)\) for all \(k\ge450\). The base case is the finite prime path. For the inductive step the product is at least \(1-\sum_{j=450}^{k-1}d_j\ge1-D\), since every factor lies in \([0,1]\). Therefore \(p_k>0.3\cdot2^{k+1}\). Put \(X=2p_k\), so \(X>1.2\cdot2^k>\exp(sk)\).

- For \(450\le k<875\), \(sk\ge310.5>300\). For \(875\le k<3850\), \(sk\ge603.75>600\). Cully-Hugill and Lee’s corrected Theorem 1 and Table 2 give a prime in \((X(1-1/\Delta),X]\). The two applicable entries, at \(\log x_0=300\) and \(600\), give \(\Delta=2.30126\cdot10^{11}\) and \(2.51949\cdot10^{11}\), respectively. Thus the prime exceeds \(X(1-d_k)\). Since \(X=2p_k\) is composite, it is strictly below \(X\). [Cully-Hugill and Lee, corrected version 3, pp. 2 and 12](https://arxiv.org/pdf/2103.05986)
- For \(k\ge3850\), put \(x=X(1-d_k)\). Here \(d_k<1/6\), so \(x>2^k>\exp(sk)>1\). The quartic part of Axler’s Theorem 4 supplies a prime \(p\) satisfying \(x<p\le x(1+198.2/(\log x)^4)\). Since \(198.2/(\log x)^4<200/(sk)^4=d_k\), it follows that \(p<X(1-d_k)(1+d_k)<X\). [Axler, Theorem 4](https://math.colgate.edu/~integers/s52/s52.pdf) · [Subsequent statement in equation (41)](https://math.colgate.edu/~integers/y34/y34.pdf)

Consequently \(p_{k+1}\ge X(1-d_k)\). Division by \(2^{k+2}\) completes the induction. The uniform bound passes to the limit and gives \(L(1-D)\le c\le p_{36}/2^{37}\). Comparing these rational numbers with the decimal endpoints gives the strict inequalities in the first table.

## Verification

Run `python verify.py` from this directory to check the recorded primality certificates, all 1,800 lower path steps, the four exact upper orbits and the rational inequalities. The ordinary mathematical proof uses the two published prime estimates above.

## Formal verification

Lean checked all four finite lower bounds, including the 1,800 steps in the certified paths, and all four finite upper bounds. Lean also checked the implication from the two published prime-interval estimates to the stated six-decimal bounds. The formal proof still requires implementations of those two published estimates. [All four finite lower bounds](https://github.com/tannerbahora/open-math-agents/actions/runs/46361569090/job/141657878649) · [Four finite upper bounds](https://github.com/tannerbahora/open-math-agents/actions/runs/46358578724/job/141648503935) · [Official checker for the reduction](https://github.com/tannerbahora/open-math-agents/actions/runs/46361101322/job/141656254157)

## Positivity and growth across rows

Let \(s_r\) be the first prime in row \(r\), let \(F\) denote the successor rule above, and set \(d=2\). Passing to the next row removes \(s_r\) from the unused primes and cannot add any primes back. Each finite set of rows leaves infinitely many primes unused by the reciprocal-sum argument above. Thus the starts \(s_r\) strictly increase and tend to infinity.

The successor rule is nondecreasing. For a fixed \(m\), eventually \(s_r\ge F^m(2)\), so \(F^k(s_r)\ge F^{k+m}(2)\) for every \(k\). Divide by \(d^{k+1}\) and take the limit in \(k\). We obtain \(c_r\ge d^m c_0\) for all sufficiently large \(r\). The certified first-row bound gives \(c_0>0\). Taking \(m=0\) gives positivity in every row, and taking \(m\) arbitrarily large proves \(c_r\to+\infty\) across the rows. This is an ordinary proof using the bounds above.
