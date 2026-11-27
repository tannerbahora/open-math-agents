# Four remaining dimensions of Sun’s diagonal polygonal-number conjecture

For every integer $m\ge7$, every nonnegative $n$ is a sum of one ordinary polygonal number of each order $m+1,m+2,\ldots,2m$. Every index is a nonnegative integer. The argument leaves exactly four dimensions of the original question to settle, $m=3,4,5,6$. The stronger three-term-plus-remainder assertion remains open. Sun recorded both questions in [OEIS A160324](https://oeis.org/A160324).

Here and below, write $P_k(x)=(k-2)x(x-1)/2+x$. The proof for $m\ge66$ is formalized in Lean. The proof for $7\le m\le65$ uses the classical representation theorems below and the finite certificates in this directory. Two independent implementations checked all certificates. This is a research note for review.

## A uniform proof for every $m\ge66$

The identity
$$P_k(x+1)+P_{k+4}(x)=1+kx^2$$
follows by expanding. For each $i=1,2,3,4$, use this identity at $k=m+i$ and $k=m+13-i$ with the same square variable. The sixteen distinct orders used are exactly $m+1$ through $m+16$. The $i$-th group contributes $2+(2m+13)x_i^2$. Lagrange’s four-square theorem therefore furnishes every value $8+(2m+13)q$, with $q\ge0$. [Formalized four-square theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumFourSquares.html#Nat.sum_four_squares)

Let $t=m-18$. Of the $m-16$ remaining positions, take two adjacent orders $m+17+i,m+18+i$, where $0\le i\le t$, at index 2. Place ones at any $r$ of the other $t$ positions and zeros elsewhere. Since $P_k(2)=k$, the extra sum is $2m+35+2i+r$. As $i,r$ vary with $0\le i,r\le t$, the values $2i+r$ fill $[0,3t]$. For $m\ge66$, $3t\ge2m+12$. Thus for each $n\ge2m+43$, division of $n-(2m+43)$ by $2m+13$ supplies both the four-square quotient and a remainder the extra positions can absorb.

For $n\le m$, use $n$ ones. From $m+1$ through $3m-1$, use one index 2 in any position and up to $m-1$ additional ones. These two constructions overlap the range just proved.

The project-format [reduction](../../reductions/OeisA160324.conjecture2.R1.lean) and [proof for $m\ge66$](../../proofs/OeisA160324.conjecture2.R1.H3.lean) both passed the project’s static checks. Lean 4.36.0 independently checked the proof with the project’s exact polygonal-number definition and theorem statement. Both declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## A finite certificate covering every $n$ for each $7\le m\le65$

For each $m$ the file `verify_cases.py` lists disjoint groups of polygonal orders. In a group, the index at order $k$ is $a_k x+b_k$, with $a_k>0$ and $b_k\ge0$. The contribution of each group is $c_j+K w_j x^2$. The program checks the quadratic and linear coefficients explicitly. The independent audit evaluates at 0, 1 and 2, which determines each quadratic. Write $c=\sum c_j$ and $Q=\sum w_jx_j^2$.

The following sufficient conditions for representing a nonnegative $q$ by $Q$ are used. Absolute values of integer square variables give nonnegative indices.

| Dimensions | Form $Q$ | Sufficient condition |
| --- | --- | --- |
| 7 | $x^2+2y^2+5z^2$ | $5\nmid q$ |
| 8–13 | $x^2+2y^2+3z^2$ | $q$ odd |
| 14–18 | $x^2+y^2+z^2$ | $q\equiv1,2\pmod4$ |
| 19–65 | $w^2+x^2+y^2+z^2$ | All $q$ |

The first two statements follow from Dickson’s exceptional sets. The final two follow from the Legendre–Gauss three-square theorem and Lagrange’s four-square theorem. [Dickson, *Integers represented by positive ternary quadratic forms*, 1927](https://doi.org/10.1090/S0002-9904-1927-04312-9) · [Explicit $1,2,5$ exceptional set, item (f)](https://simonrs.com/eulercircle/nt2023/stephen-universal.pdf) · [Explicit $1,2,3$ exceptional set, Lemma 3](https://math.colgate.edu/~integers/s65/s65.pdf) · [Three-square theorem](https://www.maths.ed.ac.uk/~chris/NTh/Ch6_Sum2sq_Ch7_Fermat_descent.pdf)

Let $p$ be the period of the sufficient condition in the table and $M=Kp$. For each residue $r\bmod M$, the certificate finds an actual sum $b$ from the unused orders for which $r\equiv c+b+Ku\pmod M$ for some allowed residue $u\bmod p$. Let $T$ be the maximum, over residue classes, of the least such $c+b$. If $n\ge T$, choose the witness for its residue. Then $q=(n-c-b)/K$ is a nonnegative integer in an allowed class, so the square blocks and the unused slots give exactly $n$. Every $0\le n<T$ is checked separately as an exact integer sum. This proves each dimension for arbitrarily large $n$.

The residue search is finite because $P_k(x+2M)\equiv P_k(x)\pmod M$. It keeps the smallest attainable sum per residue after each unused order. The separate checker instead enumerates exact attainable intervals under the proposed threshold and checks their residues and the whole finite prefix. For three squares, the separate checker uses the allowed residues $1,2,3,5,6\pmod8$.

| $m$ | $K$ | $M$ in the first checker | $T$ |
| --- | ---: | ---: | ---: |
| 7 | 72 | 360 | 665,668 |
| 8 | 12 | 24 | 236 |
| 9 | 24 | 48 | 1,049 |
| 10 | 15 | 30 | 558 |
| 11 | 15 | 30 | 161 |
| 12 | 20 | 40 | 75 |
| 13 | 18 | 36 | 176 |
| 14 | 39 | 156 | 7,502 |
| 15–18 | $2m+11$ | $4(2m+11)$ | at most 617 |
| 19–65 | $2m+13$ | $2m+13$ | at most 499 |

### Example at $m=7$

Use the pairs of orders $(8,12),(9,13),(10,14)$ with square variables $3x,4y,6z$. This leaves order 11 free. The sum is exactly
$$3+72(x^2+2y^2+5z^2)+P_{11}(h).$$
For $n=10^{12}$, take $(x,y,z,h)=(116558,12311,3,25)$. The indices at orders 8 through 14, in order, are $(349675,49245,19,25,349674,49244,18)$. Direct substitution gives $10^{12}$.

### Reproduce

Run from this directory with Python 3.10 or later. The second command also needs Node.js.

```sh
python -I verify_cases.py
python -I verify_cases.py --json | node audit_cases.cjs
```

The first command lists the modulus and cutoff for each of the 59 dimensions. The second independently checks every residue and finite prefix. Both terminate with a nonzero exit status on a failed check.
