# A square and Euler’s totient in Sun’s A234246

Zhi-Wei Sun conjectured that every integer $n\ge 60$ admits a $k$ with $0<k<n$ for which $k+\varphi(n-k)$ is a perfect square. This is the additive assertion in part (ii) of the OEIS entry. The universal assertion remains open. [Original conjecture](https://oeis.org/A234246)

| Result | Verification |
| --- | --- |
| Every $60\le n<2^{20}$ satisfies the conjecture | Unconditional Lean proof in `OMA.solution` |
| Every $60\le n\le 625{,}000{,}000{,}000{,}000$ satisfies it | The finite Lean theorem and two independent computations of small prime pairs |
| Every $60\le n\le 10^{36}$ satisfies it | Lean proves the implication from the published prime data in Table 4 of Oliveira e Silva, Herzog and Pardi |
| The proportion of possible counterexamples up to $X$ tends to zero | The Lean counting theorem and the published Goldbach mean-square estimate, combined below |

## From a square gap to a witness

Write $n=r^2+d$. For $n\ge 2^{20}$ choose $r$ from $\lfloor\sqrt n\rfloor$ and $\lfloor\sqrt n\rfloor-1$ so that $d$ is odd. Then $r\ge640$, $1\le d\le4r+3$, and $r\le\sqrt n$. If $d=1,3,5$, take $m=2,9,25$, respectively. In each case $m-\varphi(m)=d$ and $m<n$.

For larger gaps set $e=d+1$. Call an even $e\ge8$ admissible if $e=p+q$ for distinct primes and either $p\le128$ or $16p<e$. If $p\le128$, then $5p\le r$ and $q\le5r$. Otherwise $4p\le r$ and $q\le4r$. Both inequalities follow from $e\le4r+4$, $r\ge640$, and the primality and distinctness conditions. Thus $m=pq\le r^2<n$. Multiplicativity gives

$$
m-\varphi(m)=pq-(p-1)(q-1)=p+q-1=d .
$$

Taking $k=n-m$ gives $0<k<n$ and $k+\varphi(n-k)=r^2$. At $n=60$, one explicit witness is $k=25$, since $\varphi(35)=24$ and $25+24=49$.

## Finite verification

In the base range $60\le n<2^{20}$, the odd gap is at most 4095. The Lean file checks 2,045 prime-pair records for the odd gaps from 7 to 4095. It also checks 152 individual cases where that particular pair gives $pq\ge n$. The finite proof uses trial division, factorizations for the exceptional totients, and exact natural-number arithmetic. It uses the three standard Lean axioms listed at the end of the file.

The theorem `transfer` proves that admissibility through $4K$ implies the original claim through $K^2$. For $n<K^2$, the chosen $r$ is at most $K-1$, so $e\le4K$. The endpoint $n=K^2$ takes $k=n-1$.

Both included programs verified all 49,999,997 even integers from 8 through 100,000,000. The Python program shifts a bitset of odd primes. The JavaScript program checks candidates for each even number individually. Both found that the largest least admissible prime was 1,093, first needed at 60,119,912. Setting $K=25{,}000{,}000$ gives the 625-trillion bound. This maximum also matches the corresponding published record. [Table 4, p. 2043](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

For the larger range, let $p(e)$ be the smaller prime in a Goldbach representation with the smallest possible first prime. Table 4 of Oliveira e Silva, Herzog and Pardi gives the following upper bounds on $p(e)$. Only the rows as bounded below are needed. [Published computation, Table 4 and §2.1](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

| Even $e$ | Upper bound used | Consequence |
| --- | ---: | --- |
| $8\le e\le256$ | Direct Lean check | A distinct pair with $p\le128$ |
| $256<e<5{,}372$ | 103 | $p<e/2$ and $p\le128$ |
| $5{,}372\le e\le156{,}496$ | 331 | $16p\le5{,}296<e$ |
| $156{,}496<e\le4\cdot10^{18}$ | 9,781 | $16p\le156{,}496<e$ |

This certifies admissibility through $4\cdot10^{18}$, hence the claim through $(10^{18})^2$. The theorem `through_ten_pow_36` states its published numerical premise explicitly as `PublishedTable`. The original Goldbach computation is an external input.

## Almost all integers

Let $B(Y)$ count even $8\le e\le Y$ without an admissible pair. Let $F(X)$ count counterexamples to Sun’s conjecture through $X$. The choice of square above gives

$$
F(X)\le(\lfloor\sqrt X\rfloor+1)\, B(4\lfloor\sqrt X\rfloor+4).
$$

Indeed, every failure would give an exceptional $e$, and $n=r^2+e-1$ leaves at most $\lfloor\sqrt X\rfloor+1$ possibilities for $n$ per $e$. Lean proves this inequality in `count_failures`.

To estimate $B$, use the mean-square bound in the proof of Theorem 18.4 of Montgomery and Vaughan. For an integer $U$ let $W_U(e)$ be the sum of $\Lambda(a)\Lambda(b)$ over $a+b=e$ with both arguments at most $U$, where $\Lambda$ is the von Mangoldt function. Let $w_U(e)$ count the ordered decompositions with $0\le a,b\le U$. With the usual binary Goldbach singular series $\mathfrak S(e)$, for every fixed $A>0$,

$$
\sum_{1\le e\le2U}|W_U(e)-\mathfrak S(e)w_U(e)|^2
\ll_A U^3(\log U)^{-A}.
$$

The all-index estimate immediately after equation (18.22) gives this bound with the truncated series. Lemma 18.6 applied up to $2U$, together with $w_U(e)\le U+1$, permits replacement by the full series. The series has a uniform positive lower bound on even $e$. [Montgomery and Vaughan, *Multiplicative Number Theory II*, §18.2, pp. 114–118](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf)

Fix a large integer $T$ and consider even $64T\le e\le65T$. Apply the estimate with $U=66T$ and $U=62T$. Their combinatorial main terms differ by $2(e-62T)\mathfrak S(e)$, which is at least a fixed positive constant times $T$. The mean-square bound shows that outside $O_A(T/(\log T)^A)$ values of $e$, the actual weighted difference is also bounded below by a positive constant times $T$.

A term in this difference has one summand greater than $62T$, so its other summand is less than $3T<e/16$. The total contribution at a fixed $e$ from terms containing a proper prime power is $O(\sqrt T(\log T)^3)=o(T)$. This follows by counting proper prime powers up to $66T$ and bounding each weight by $O((\log T)^2)$. There is therefore a pair of genuine, distinct primes with $16p<e$ for every even $e$ outside the stated exceptional set.

A bounded number of intervals of the form $[64T,65T]$ covers each dyadic interval, with at most a bounded number of endpoint integers from rounding. Summing the estimates gives $B(Y)\ll_A Y/(\log Y)^A$. The Lean counting inequality now gives, for each fixed $A>0$,

$$
F(X)\ll_A\frac{X}{(\log X)^A}.
$$

In particular, the conjecture holds for a set of natural density one. A density-zero set can still be infinite, so the conclusion leaves the full conjecture open. The analytic deduction in this section is a written proof that uses the cited mean-square theorem.

## Reproducing the checks

Open [SunBounds.lean](SunBounds.lean) in a Lean project with Mathlib. The standalone file was checked with Lean 4.36.0. Its axiom reports for the finite base, the published-data implication, and the counting inequality list only `propext`, `Classical.choice`, and `Quot.sound`. Run `python verify_sun_range.py` and `node audit_sun_range.js` for the independent 100-million computations.

The [project reduction](https://github.com/tannerbahora/open-math-agents/blob/reduce-totient-square-goldbach/reductions/OeisA234246.conjecture_3.R1.lean) and [finite-step proof](https://github.com/tannerbahora/open-math-agents/blob/prove-totient-square-finite-range/proofs/OeisA234246.conjecture_3.R1.H1.lean) are kept on separate branches for project review.
