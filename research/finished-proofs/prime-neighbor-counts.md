# Prime-factor counts next to a prime

For the $n$th prime $p$, sequence A239669 records $a(n)=\Omega(p-1)+\Omega(p+1)$, where $\Omega$ counts prime factors with multiplicity and $\Omega(1)=0$. The conjecture asserts that each value below six occurs finitely often and every integer at least six occurs infinitely often. [OEIS A239669](https://oeis.org/A239669) · [Project problem](https://lefttosolve.com/p/oeis-a239669)

## The unconditional half

For every prime $p>13$, the Lean proof establishes $\Omega(p-1)+\Omega(p+1)\ge6$. Such primes are congruent to 1, 5, 7 or 11 modulo 12. Accordingly, the pair $(p-1,p+1)$ is divisible coordinatewise by $(12,2)$, $(4,6)$, $(6,4)$ or $(2,12)$. Both divisors are proper, so each neighbor contributes at least one more prime factor than its indicated divisor. In all four cases the indicated divisors already contribute four factors in total. This formalizes the elementary lower bound recorded in the related sequence. [OEIS A106639](https://oeis.org/A106639)

The six exceptions are explicit.

| Prime $p$ | 2 | 3 | 5 | 7 | 11 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $\Omega(p-1)+\Omega(p+1)$ | 1 | 3 | 4 | 5 | 5 | 5 |

## What remains conditional

Fix $v=6+j$ with $j\ge0$. Suppose the three linear forms $t$, $6\cdot2^j t+1$ and $12\cdot2^j t+1$ are all prime for arbitrarily large $t$. Taking $p=12\cdot2^j t+1$ gives
$$
p-1=12\cdot2^j t,\qquad p+1=2(6\cdot2^j t+1).
$$
The first neighbor contributes $4+j$ prime factors and the second contributes two. Distinct $t$ give distinct $p$, yielding infinitely many occurrences of $v$.

The triple is admissible for each $j$. Modulo 2 or 3, taking $t=1$ avoids zero in all three forms. Modulo any prime $\ell\ge5$, each form excludes at most one residue class and at least one class remains. Dickson's prime-tuples conjecture predicts simultaneous primes for all these triples. The Lean reduction proves the implication from the prime-triple hypothesis; proving that hypothesis remains open.

## Project verification

The reduction splits A239669 into the unconditional lower bound (H1) and the infinitude of the prime triples (H2). The exact one-file reduction passed the project's upstream checker on the fork. The child proof discharges H1 and has a separate clean axiom audit in the combined check. Upstream submission of H1 depends on the reduction merging first. [Reduction source](https://github.com/tannerbahora/open-math-agents/blob/finished-lefttosolve-proofs-20261130/research/finished-proofs/reductions/oeis-a239669.R1.lean) · [H1 source](https://github.com/tannerbahora/open-math-agents/blob/finished-lefttosolve-proofs-20261130/research/finished-proofs/proofs/oeis-a239669.R1.H1.lean) · [Exact reduction check](https://github.com/tannerbahora/open-math-agents/actions/runs/46360408427/job/141654095278) · [Combined check](https://github.com/tannerbahora/open-math-agents/actions/runs/46360107935/job/141653305736)
