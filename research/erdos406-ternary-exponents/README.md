# Erdős 406: how sparse can the exponent be?

Erdős asked whether only finitely many powers of two omit the digit 2 in base three. The known examples are $2^0=1$, $2^2=4=11_3$, and $2^8=256=100111_3$. The stronger conjecture says that these are all the examples. The general problem remains open. [Problem 406](https://www.erdosproblems.com/406) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/406.lean)

Write $w(k)$ for the number of nonzero digits in the ternary expansion of $k$. This counts a digit 2 once, just as it counts a digit 1 once.

**Result.** Suppose $2^n$ omits 2 in base three and $n\notin\{0,2,8\}$. Then $n$ is even and both $w(n)\ge 11$ and $w(n/2)\ge 11$. This excludes infinitely many exponents of arbitrarily large magnitude. The number and positions of digits of the *value* $2^n$ are unrestricted by the hypothesis.

Two exact integer programs below verify the result through weight ten for both $n$ and $n/2$. Lean separately verifies the unbounded statement through weight six for $n/2$ and proves the two-position example and the dense family below. Weight ten is a computational proof using the following argument and the two programs. A Lean proof through weight ten is still outstanding.

## How the unbounded positions are covered

Work with $B=4$ and exponent $m=n/2$, or with $B=-2$ and exponent $n$. Odd $n$ give $2^n\equiv 2\bmod 3$ immediately. For even $n$, $(-2)^n=2^n$. Both bases satisfy $B\equiv1\bmod3$.

Put $P_j=3^{j+1}$ and $u_j=(B^{3^j}-1)/P_j$. Start from $u_0=(B-1)/3$ and cube $1+P_j u_j$ to obtain
$$
u_{j+1}=u_j+P_j u_j^2+(P_j^2/3)u_j^3.
$$
The recurrence proves integrality for every $j$, and $u_j\bmod 3^L$ is constant for $j\ge L-1$ when $L\ge1$.

1. **An ordinary prefix.** If $B^r$ has a 2 at position $i$ (the units position is zero), every completion $r+3^jt$ with $j\ge i$ keeps that digit. Indeed, $B^{3^j}\equiv 1\bmod 3^{j+1}$. For a negative intermediate power the same test uses the least nonnegative residue modulo $3^{i+1}$. Only finitely many earlier positions for the next nonzero digit need to be tested.
2. **An exceptional prefix.** The powers at $r=0,1,4$ for $B=4$, or $r=0,2,8$ for $B=-2$, have no digit 2. If another nonzero input digit starts at $j$, write the new exponent $r+3^jt$ with $3\nmid t$. For $B^r<3^{j+1}$ and $j\ge L-1$, the binomial theorem applied to $B^r(1+P_j u_j)^t$ gives
$$
\left\lfloor B^{r+3^jt}/3^{j+1}\right\rfloor
\equiv B^r u_{L-1}t \pmod{3^L}.
$$
Thus one finite calculation on the possible tails $t$ controls a block of output digits starting at *any* sufficiently high $j$. This covers an arbitrarily long string of zero input digits after an exceptional prefix.
3. **The finite calculation.** For the linear product on the right, changing an input digit above output position $i$ preserves that position modulo $3^{i+1}$. The first program extends a prefix only at positions that can still remove its witnessed 2. The second program processes each next position, propagates the multiplication carry, and discards a prefix as soon as a forbidden digit is fixed. Both exhaust all choices 0, 1, and 2 permitted by the remaining nonzero-digit budget. If a search reaches its chosen precision without a witness or a justification for every omitted extension, the program raises an error.

For a concrete infinite family, take any $a\ge1$ and $b\ge a+2$. Then $4^{3^a+3^b}$ has digit 2 exactly at position $a+2$ (it may also have other 2s). In fact $u_1=7=21_3$ and $u_a\equiv7\bmod9$ for every $a\ge1$. The term $3^b$ in the exponent cannot affect position $a+2$.

## A family with arbitrarily many nonzero digits

There is also a direct result for dense exponents. Fix a positive integer $k$, let $e=\varphi(4^k)$ (Euler's totient), and suppose $3^j\mid m+k$. In $4^m$, **every** digit at position $e-1,2e-1,3e-1,\ldots$ through position $j$ is a 2. This forces at least $\lfloor(j+1)/e\rfloor$ occurrences. The argument applies for every $k$, $j$, and nonnegative $m$ satisfying the divisibility condition. For example, $m=3^j-1$ has $j$ consecutive ternary 2s. Every odd position up to $j$ in the much larger integer $4^m$ is a 2.

To see why, take a listed position $i$, write $D=4^k$ and $M=3^{i+1}$. Euler's theorem gives $M\equiv1\bmod D$. Write $M=1+Dc$ and $x=M-c$. Then $Dx=1+(D-1)M$ and $2M/3\le x<M$, since $D\ge4$. Thus the inverse of $D$ modulo $M$ has a 2 at position $i$. The divisibility $3^i\mid m+k$ also gives $4^{m+k}\equiv1\bmod M$. Cancelling $D$ shows that $4^m\equiv x\bmod M$, which fixes that digit. Lean checks the argument for all parameters in `negative_offset`.

## Verification

Run each command in this directory with Python 3. The programs use only the standard library. A quick check is to substitute 4 for 10.

~~~sh
python check_sparse.py --base 4 10
python audit_sparse.py --base 4 10
python check_sparse.py --base -2 10
python audit_sparse.py --base -2 10
~~~

| Base and exceptional exponents | Widths of the moving digit window, in the same order | Ordinary prefixes in the jumping search | Ordinary states in the single-position audit | Highest ordinary digit position witnessed by the jumping search |
| --- | --- | ---: | ---: | ---: |
| $4$ at $0,1,4$ | 86, 58, 47 | 44,332,963 | 89,760,836 | 175 |
| $-2$ at $0,2,8$ | 75, 62, 53 | 27,309,151 | 55,364,451 | 151 |

Both programs used 192 ternary places for the modular calculations. The moving window can start arbitrarily far beyond position 192. The programs compute its coefficient independently, one by modular exponentiation, the other by the cubing recurrence.

In a Lean 4 environment with Mathlib, run the command below. The proofs were checked with the stable Lean 4.36 environment. The finite checks for the six-digit theorem reduce inside the kernel. The axiom reports for the classification, the two-position example and the dense family contain only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

~~~sh
lake env lean TernarySparse.lean
~~~

The project's first reduction splits the original finiteness question by whether $w(n/2)\le6$. The sparse hypothesis has a complete Lean proof. The remaining hypothesis asks for finiteness among the denser exponents. A fixed bound on weight leaves that hypothesis open. [Reduction](https://github.com/tannerbahora/open-math-agents/blob/c8c0a3ded4307b3e60483bf9f1fa126bd46d0e05/reductions/Erdos406.erdos_406.R1.lean) · [Proof of the sparse hypothesis](https://github.com/tannerbahora/open-math-agents/blob/e9dcfdae4861f7d67dddcbebd12649856c221a43/proofs/Erdos406.erdos_406.R1.H1.lean)

## Related work

Robert I. Saye verified the conjecture for every exponent $n\le2\cdot3^{45}$ using trailing ternary digits. Michael A. Idowu describes the modular lifting of these suffixes and the unresolved passage from local conditions to a global finiteness result. The restrictions here concern the digits of the exponent, and no claim of priority is made. [Saye, *Journal of Integer Sequences* (2022)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.html) · [Idowu, arXiv:2610.03789 (2026)](https://arxiv.org/abs/2610.03789)
