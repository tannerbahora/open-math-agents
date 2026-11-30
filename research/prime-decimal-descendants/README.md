# Prime decimal descendants

A decimal child of $n$ has the form $10n+d$ with $0\le d<10$. A prime descendant is reached by a nonempty chain in which every appended number is prime. Write $a(n)$ for the number of such descendants, allowing an infinite value. Ya-Ping Lu conjectured that every $a(n)$ is at most 83 and that the roots with $a(n)=0$ have natural density one. [OEIS A346979](https://oeis.org/A346979)

## The density is one

Every root with a prime descendant has a prime immediate child. For $n\le N$, that child is at most $10N+9$, and dividing it by ten recovers its parent. Consequently the number of roots with a nonempty prime tree through $N$ is bounded by $\pi(10N+9)$, hence by $\pi(20N)$ for $N\ge1$.

Chebyshev’s upper bound $\pi(x)=O(x/\log x)$ makes the occupied-root count $o(N)$. The interval $0,\ldots,N$ contains $N+1$ roots, so division of the complementary count by $N$ gives a limit of one. The Lean proof uses the pinned Mathlib estimate. [Chebyshev.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Chebyshev.lean)

## The cap has a finite test at each root

Let $W_D(n)$ be the set of prime descendants within the first $D$ levels. Every number in this set is smaller than $(n+1)10^D$. For every natural $C$,

$$
a(n)\le C\quad\Longleftrightarrow\quad |W_{C+1}(n)|\le C.
$$

A chain reaching level $C+1$ contains $C+1$ distinct prime vertices in those first levels. Thus the bound on the right excludes every such chain, and all descendants then lie inside the finite window. The forward implication follows by inclusion.

For $C=83$, each root can therefore be tested through level 84. Root zero is covered by the classical list of 83 right-truncatable primes. Checking the ten possible children of each listed number and of zero proves closure under prime children. Transitivity of descent then gives the same bound at every root belonging to that tree. The universal bound for the other positive roots remains open. [OEIS A024770](https://oeis.org/A024770)

## Congruences and a conditional counterexample

Appending $j$ threes to $n$ gives the affine form

$$
F_j(n)=10^jn+\frac{10^j-1}{3},\qquad 3F_j(n)+1=10^j(3n+1).
$$

For a prime $p\ne3$, choose $n$ with $3n+1\equiv0\pmod p$. Every $F_j(n)$ then equals $-1/3$ modulo $p$. For $p=3$, choose $n\equiv1\pmod3$. The Chinese remainder theorem supplies arbitrarily large roots for which every $F_j(n)$ avoids every prime in any prescribed finite set.

The first 84 forms are therefore admissible in Dickson’s prime-tuples conjecture. If that conjecture holds, a positive root makes all 84 forms prime simultaneously. They then form a chain of 84 distinct prime descendants, contradicting the proposed cap of 83. The simultaneous-prime existence assertion is conditional. The density theorem, the finite-window equivalence, and the congruence calculation are unconditional. [Dickson’s conjecture](https://mathworld.wolfram.com/DicksonsConjecture.html)

The pinned Lean kernel verified all five results and reported their axiom dependencies individually. [Lean source](PrimeDecimalResults.lean) · [Compiler and axiom report](https://github.com/tannerbahora/open-math-agents/actions/runs/46357801246/job/141646050528)
