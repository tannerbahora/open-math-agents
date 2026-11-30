# Necessary factor tests for a mixed-sign Reix return

Let $q>2$ be prime, $M=2^q-1$, and $E=2^{q-1}$. Reix's proposed test iterates $s_0=9+9^{-1}$ and $s_{j+1}=s_j^2-2$ modulo $M$. The open mixed-sign branch asks whether a composite $M$ can return to $s_0$ at index $q-1$ while failing the base-three Fermat congruence. The earlier prime-power criterion states that a return occurs exactly when, for every prime power $p^e\mid M$, the order of 9 modulo $p^e$ divides $E-1$ or $E+1$. The sign may vary with the prime power. [Reix's question](https://math.stackexchange.com/questions/1416221) · [Merged prime-power criterion](https://github.com/lefttosolve2/open-math-agents/pull/35535)

## Constraints at each prime divisor

Suppose the trace returns to the seed. At every prime divisor $p$ of $M$, the order of 9 is odd because both $E-1$ and $E+1$ are odd. Fermat's theorem therefore gives $9^{(p-1)/2^j}=1\pmod p$ for every $2^j\mid p-1$.

If $p\equiv1\pmod4$, the return also makes 3 a square modulo $p$. Indeed, $9^L=1$ for an odd $L$, so $3^L=1$ or $3^L=-1$. Then $3^{L+1}$ equals either 3 or $-3$ and is a square. Because $-1$ is a square in this case, 3 is a square in either event. Quadratic reciprocity excludes $p\equiv5\pmod{12}$. Also $2^q=1\pmod p$ with $q$ odd, so 2 is a square modulo $p$ and $p\equiv1,7\pmod 8$. Since $M\equiv7\pmod{24}$, any passing semiprime $M=pr$ must have one factor congruent to 1 and the other to 7 modulo 24.

For each decomposition $M=pc$ with $p$ prime, the two powers from the trace criterion satisfy the exact identities

$$
9^{E-1}=3^{c-1},\qquad 9^{E+1}=3^{c+3}\pmod p.
$$

Here $2E=pc+1$, $3^p=3\pmod p$, and $p\ne3$. The two powers of 3 differ by four in exponent. A return requires at least one of them to equal 1 for each prime divisor. For $M=pr$ these are reciprocal tests involving the other prime as exponent parameter.

## Size of a prime factor in the mixed-sign case

Suppose in addition that $3^{M-1}\ne1\pmod M$. The negative branch cannot hold at every prime power. Some $p^e\mid M$ has order $D$ that divides $E+1$ and does not divide $E-1$. Choose a prime $\ell\mid D$. The prime-power calculation in the earlier criterion gives $\ell\mid p-1$. Also $\ell\mid E+1$, and $\ell\ne q$ by Fermat's theorem modulo $q$.

Write $q-1=2^a t$ for any $a$ with $2^a\mid q-1$. Then $(2^t)^{2^a}=-1\pmod\ell$, so $2^t$ has order exactly $2^{a+1}$ and $2^{a+1}\mid\ell-1$. At $p$, the order of 2 is $q$. As $q$ and $\ell$ are distinct odd primes and $p-1$ is even, $2q\ell\mid p-1$. Consequently the same prime $p$ satisfies

$$
p>2q(2^{a+1}+1)\qquad\text{for every }2^a\mid q-1.
$$

The proposed project reduction isolates this positive-branch witness and leaves separate open questions for semiprimes and the other factorizations. These are necessary conditions on hypothetical counterexamples. The existence of any mixed-sign counterexample remains open.

## Verification

The pinned Lean kernel independently accepted the prime-factor exclusion, the semiprime residue classification, the two cofactor identities, and the cancellation of powers of two from the local group exponent. Each theorem's audit lists only the three axioms allowed by the project. [Compiler report](https://github.com/tannerbahora/open-math-agents/actions/runs/46358578724/job/141648504068)

The complete mixed-sign reduction and its quantitative positive-branch theorem subsequently compiled together. Both final declarations use only `propext`, `Classical.choice` and `Quot.sound`. The two remaining arithmetic branches are open. [Combined proof and axiom audits](https://github.com/tannerbahora/open-math-agents/actions/runs/46360107935/job/141653305703)

## Numerical examples

| $q$ | Factorization of $2^q-1$ | How a factor violates the necessary conditions |
| ---: | --- | --- |
| 11 | $23\cdot89$ | $89\equiv5\pmod{12}$. |
| 23 | $47\cdot178481$ | $178481\equiv5\pmod{12}$. |
| 29 | $233\cdot1103\cdot2089$ | The last factor is 1 modulo 24, but $9^{261}\equiv-1\pmod{2089}$. |
| 37 | $223\cdot616318177$ | Both factors meet the residue test. At $p=616318177$, the complementary-factor powers $3^{222}$ and $3^{226}$ have residues $346955057$ and $369041652$. Neither equals 1. |

The [verification program](verify_reix.py) checks the listed primes, products, powers, both reciprocal identities and direct trace outcomes using integer arithmetic.
