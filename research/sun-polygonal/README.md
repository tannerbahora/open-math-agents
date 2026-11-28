# Four remaining dimensions of Sun’s diagonal polygonal-number conjecture

For every integer $m\ge7$, every nonnegative $n$ is a sum of one ordinary polygonal number of each order $m+1,m+2,\ldots,2m$. Every index is a nonnegative integer. The argument leaves exactly four dimensions of the original question to settle, $m=3,4,5,6$. The stronger three-term-plus-remainder assertion remains open. Sun recorded both questions in [OEIS A160324](https://oeis.org/A160324).

Here and below, write $P_k(x)=(k-2)x(x-1)/2+x$. The complete standalone Lean theorem covers every target for every $m\ge7$. It includes a formal proof of Legendre’s three-square theorem for $7\le m\le10$. The four-square theorem in Mathlib suffices for $m\ge11$. [Standalone Lean proof](Diagonal.lean) · [Project submission for dimensions 7 through 65](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16279)

The four small dimensions also have only finitely many possible exceptions. Every $n$ through one billion was checked in each. The [dimension-three proof](dimension-three.md) derives an asymptotic count of ordinary representations from an exact three-square identity.

A separate prediction in Sun’s paper concerns the first positive integer with exactly $k$ square–pentagonal–hexagonal representations. The [first-occurrence proof](ratio.md) shows that its ratio to $k^2$ has lower limit zero along attained counts. A [complete Lean formalization](FirstOccurrence.lean) verifies the infinite disproof. The note also includes two concrete violations of the earlier empirical lower bound.

## A uniform proof for every $m\ge66$

The identity
$$P_k(x+1)+P_{k+4}(x)=1+kx^2$$
follows by expanding. For each $i=1,2,3,4$, use this identity at $k=m+i$ and $k=m+13-i$ with the same square variable. The sixteen distinct orders used are exactly $m+1$ through $m+16$. The $i$-th group contributes $2+(2m+13)x_i^2$. Lagrange’s four-square theorem therefore furnishes every value $8+(2m+13)q$, with $q\ge0$. [Formalized four-square theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumFourSquares.html#Nat.sum_four_squares)

Let $t=m-18$. Of the $m-16$ remaining positions, take two adjacent orders $m+17+i,m+18+i$, where $0\le i\le t$, at index 2. Place ones at any $r$ of the other $t$ positions and zeros elsewhere. Since $P_k(2)=k$, the extra sum is $2m+35+2i+r$. As $i,r$ vary with $0\le i,r\le t$, the values $2i+r$ fill $[0,3t]$. For $m\ge66$, $3t\ge2m+12$. Thus for each $n\ge2m+43$, division of $n-(2m+43)$ by $2m+13$ supplies both the four-square quotient and a remainder the extra positions can absorb.

For $n\le m$, use $n$ ones. From $m+1$ through $3m-1$, use one index 2 in any position and up to $m-1$ additional ones. These two constructions overlap the range just proved.

The project-format [reduction](../../reductions/OeisA160324.conjecture2.R1.lean) and [proof for $m\ge66$](../../proofs/OeisA160324.conjecture2.R1.H3.lean) both passed the project’s static checks. Lean 4.36.0 independently checked the proof with the project’s exact polygonal-number definition and theorem statement. Both declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

## A Lean proof for every dimension from 11 onward

The theorem `SunPolygonal.universal_from_eleven` uses the catalogue's ordinary polygonal numbers and proves the assertion for every nonnegative target. Lean 4.36.0 with Mathlib checked the entire file, including the finite arithmetic. The theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. [Complete Lean source](Diagonal.lean)

For $19\le m\le65$, the sixteen-order block above supplies $8+(2m+13)q$ for every $q\ge0$. In the remaining orders, indices $0$ through $5$ supply at least one representative below $512$ of every residue modulo $2m+13$. Every target below $520$ also has a direct representation with those six index choices across all $m$ orders. This covers the whole range by adding the appropriate multiple of $2m+13$.

For $m=17,18$, leave the central order $m+9$ free and reflect the other sixteen orders around it. This gives $8+(2m+14)q+P_{m+9}(h)$. At $m=18$ the unused eighteenth slot can be zero. The first $74$ possible values of $h$ cover all required residues with starting value at most $66{,}000$. The kernel checks every smaller target directly.

For $12\le m\le16$, each row uses four disjoint groups and two free orders $s,u$. The groups contribute $c+KQ$. The corresponding quadratic form $Q$ represents every nonnegative integer.

| $m$ | $c$ | $K$ | Coefficients of $Q$ | Free orders $s,u$ |
| --- | ---: | ---: | --- | --- |
| 12 | 24 | 60 | $1,1,2,2$ | 16, 17 |
| 13 | 5 | 72 | $1,1,2,2$ | 24, 25 |
| 14 | 4 | 96 | $1,1,1,1$ | 19, 27 |
| 15 | 7 | 68 | $1,1,1,1$ | 23, 25 |
| 16 | 7 | 74 | $1,1,1,1$ | 26, 31 |

The last three rows use Lagrange’s four-square theorem. In the first two rows, choose two roots of the same parity from a four-square representation. Their half-sum and half-difference convert their two squares into twice a sum of two squares. In all five rows, the first $31$ indices in each free position give a starting value at most $20{,}000$ in every residue class. Indices $0$ through $15$ in all positions cover every smaller target. Each bit used by the certificate comes with a Lean proof that it implies a genuine representation by the specified orders.

### Eleven consecutive orders

Let $a,b,y,z,h$ be nonnegative integers. At orders $12$ through $22$ respectively, use the indices

$2z+5,\ 8b,\ h,\ 3b,\ 9y+1,\ 13z,\ 6a+1,\ z,\ 9y,\ 5b+1,\ 6a.$

Their polygonal numbers sum to

$108+P_{14}(h)+648\bigl(a^2+b^2+2y^2+2z^2\bigr).$

The four-square argument above makes the expression in parentheses equal to any nonnegative integer. Also $P_{14}(h)=6h^2-5h$. The difference $P_{14}(u)-P_{14}(v)=(u-v)(6(u+v)-5)$ has second factor coprime to $648=2^3 3^4$. Thus $h=0,\ldots,647$ hits each residue exactly once. The largest starting value $108+P_{14}(647)$ is $2{,}508{,}527$. Lean certifies that every target up to that value is representable using indices through $179$ in the eleven positions. Larger targets use the residue-matched starting value and the four-square identity.

### Dimensions 7 through 10

For $m=7$ write $T(x)=x(x+1)/2$. Legendre's three-square theorem gives a representation of $8q+6$. Modulo 8, its three squares must have residues $1,1,4$. Their roots are two odd numbers and twice an odd number. Substitution gives $q=T(x)+T(y)+4T(z)$ with nonnegative indices. Use the seven indices

$$5x+2,\quad 6z+4,\quad 3y+3,\quad h,\quad 3y+1,\quad 6z+3,\quad x+3$$

at orders 8 through 14. Their total is $157+P_{11}(h)+162q$. The indices $0\le h\le241$ cover all 162 residues, with largest starting value $260{,}678$. A bitset certificate covers every target from zero through this value using indices at most 127 in all seven positions.

For $m=8,9,10$, the earlier constructions use $x^2+2y^2+3z^2$ on odd targets $q$. Since $6q$ is 2 modulo 4, Legendre gives three squares summing to $6q$. After a permutation and sign changes, their roots $A,B,C$ make all three numerators in

$$x=(A+B+2C)/6,\quad y=(A+B-C)/6,\quad z=(A-B)/6$$

divisible by six. Lean checks the sign choices modulo six. Expansion gives $x^2+2y^2+3z^2=q$, and absolute values give nonnegative indices. Thus the triangular construction and the three-square transfer discharge both classical inputs from the earlier argument.

The standalone file includes the ATLAS formalization of Legendre’s theorem, adapted for Mathlib compatibility and credited separately. Every part of `SunMiddle.universal_from_seven` passed Lean 4.36.0, including the finite arithmetic. Its axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. [ATLAS source and attribution](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean)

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
python -I audit_new_blocks.py
```

The first command lists the modulus and cutoff for each of the 59 dimensions. The second independently checks every residue and finite prefix. The third independently checks the newer triangular and four-square identities in dimensions 7 and 11, every supporting residue, and both finite prefixes. The checks terminate with a nonzero exit status on failure.

## The four remaining dimensions

Two exhaustive programs verified the stronger three-term-plus-remainder claim for every $0\le n\le10^9$ at $m=3,4,5,6$. In each row the three terms have orders $m+1,m+2,m+3$ and the remainder ranges from 0 to $m-3$. At $m=3$ this is precisely the ordinary square, pentagonal and hexagonal problem.

| $m$ | Largest first index ever needed | First $n$ attaining it | Witness $(x,y,z,r)$ |
| --- | ---: | ---: | --- |
| 3 | 80 | 818,399,460 | $(80,10625,18015,0)$ |
| 4 | 42 | 691,691,158 | $(42,8045,14997,1)$ |
| 5 | 32 | 737,306,401 | $(32,6551,14492,1)$ |
| 6 | 26 | 821,046,786 | $(26,10482,11850,2)$ |

The first program enumerates every sum of the second and third terms, incorporates the optional units, and finds the least admissible first index for each target. The second uses a separate implementation, 64-bit tiles, and the four displayed bounds. It applies the optional units together with the first term and checks every integer again. Sun’s published Remark 1.6 reported checks through $3\cdot10^7$ for $m=3$ and $10^6$ for $4\le m\le10$. [Sun, *On universal sums of polygonal numbers*, 2015](https://arxiv.org/abs/0905.0635)

```sh
node check_small.cjs 1000000000
csc /optimize+ /out:AuditSmall.exe AuditSmall.cs
./AuditSmall.exe 1000000000
```

### Two unconditional progressions for square, pentagonal and hexagonal numbers

Every $49t+8$ and every $169t+28$, for $t\ge0$, is a square plus an ordinary pentagonal number and an ordinary hexagonal number. The two progressions together have density $31/1183$ (about $2.62\%$). Equivalently, the conclusion holds whenever $7^2$ or $13^2$ divides $6n+1$. [Lean proof](ThreeOrders.lean)

Start with three squares of norm $12t+2$, which exist by Legendre’s theorem, and sort their nonnegative roots $a\ge b\ge c$. For $D=7$ or $13$, use an integer matrix $M$ satisfying $M^{\mathsf T}M=D^2I$. Write $(u,v,s)=M(a,b,c)$. The residue certificate chooses a family of matrices for which all three quotients

$$w=(u+v+s)/6,\qquad y=(u-v+1)/6,\qquad z=(u+v-2s+3)/12$$

are integers. The cone certificate selects a member such that $u-v\ge0$ and $u+v-2s\ge0$. Thus $y,z$ are nonnegative. Substituting $|w|,y,z$ gives exactly $D^2t+(D^2-1)/6$. At scale 7 the certificate uses 24 matrices in 23 families. At scale 13 it uses 19 matrices, one per family. Lean checks the norm identities, all input residues and the cone inequalities.

For example, the method with $D=7$ and $t=10^{12}$ gives

$$49{,}000{,}000{,}000{,}008=4{,}033{,}729^2+P_5(11{,}864)+P_6(4{,}045{,}295).$$

### Eight unconditional arithmetic progressions for six orders

For $m=6$, Lean proves representability for every target in the following classes, including their smallest members. These are eight infinite sets of targets in the still-open six-dimensional case. [Lean source](SixOrders.lean)

| Modulus | Covered residues |
| ---: | --- |
| 92 | 70 |
| 367 | 153 |
| 369 | 9 |
| 828 | 185, 783 |
| 1,025 | 132, 214, 296 |

Their union has natural density $549758/25956075$, about $2.118\%$. This is coverage by these explicit constructions. Inclusion–exclusion gives the stated density since any compatible collection of congruences has density the reciprocal of the least common multiple of its moduli.

For example, at orders 7 through 12 use $(2x+1,2y+6,5z,3x+2,z+12,4y+1)$. Their total is $714+92(T(x)+2T(y)+2T(z))$. The weighted triangular sum represents every nonnegative integer. Indeed, three squares for $8q+5$ have residues $1,4,0$ modulo 8. Keep the odd root. The two even roots are twice integers of opposite parity, whose sum and absolute difference are odd. The resulting identity represents $q$ by the required triangular form. The other seven progressions use the same theorem with different affine polygonal indices. A separate Lean certificate supplies every target below 20,000.

The follow-up imports the sibling module `Diagonal`. Compile `Diagonal.lean` first and include its output directory on Lean’s module search path. Both theorem bodies were also checked together under one Mathlib import.

### Local solubility for every modulus

In fact the first three terms alone, without a remainder, represent every residue class modulo every modulus for every fixed $m\ge3$. Write $A=k-2$, so $P_k(x)=[Ax^2+(2-A)x]/2$. At the prime 2 one of the three consecutive $A$ is odd. Substitution of $x=2u$ gives $2Au^2+(2-A)u$. Its values at $u,v$ differ by $u-v$ times an odd factor. It permutes the residues modulo every power of 2, and gives a solution over $\mathbb Z_2$.

At an odd prime $p$ dividing one of the three $A$, that summand reduces to $x$ with derivative 1 modulo $p$. Otherwise complete the square in each summand over $\mathbb F_p$. Fix the third translated coordinate at 1, so its derivative is nonzero. The other two squares can attain any needed residual value $b$. Indeed the sets $\{a u^2\}$ and $\{b-a' v^2\}$ both have $(p+1)/2$ elements of $\mathbb F_p$ and must intersect. In both cases the unit derivative lifts the solution to $\mathbb Z_p$ by Hensel’s lemma. Chinese remaindering the coordinates gives nonnegative representatives for any prescribed modulus $M$; fixing coordinates modulo $2M$ always preserves the polygonal values modulo $M$.

### Only finitely many possible exceptions at $m=4,5,6$

Apply the real-and-congruence strong approximation theorem for quadratic forms to these local solutions. For $m=5,6$, let $A_i=m+i-2$ for $1\le i\le m$, $D=\operatorname{lcm}(A_1,\ldots,A_m)$, and $Y_i=2A_i x_i-(A_i-2)$. Completing the squares transforms the representation into
$$\sum_i (D/A_i)Y_i^2=8Dn+\sum_i (D/A_i)(A_i-2)^2.$$
Require $Y_i\equiv 2-A_i\pmod {2A_i}$. The preceding local proof works at every prime using the first three terms and putting the others at index zero.

At $m=4$, the normalized identity
$$5(6x-1)^2+15(4y-1)^2+3(10z-3)^2+40(3w-1)^2=120n+87$$
has an odd target for every $n$, as required by the four-variable version of the theorem. Impose the four indicated congruences modulo $6,4,10,3$. At the bad primes 2, 3 and 5 the congruences respectively force the first coordinate odd, the first coordinate a unit modulo 3, and the third coordinate a unit modulo 5. In particular the gradient at 3 and 5 has a unit component even if the target has high valuation at 3.

In each dimension, take the least common multiple $L$ of the coordinate moduli. For each prime dividing $L$, fix a local solution and its coordinate residues modulo the full prime power dividing $L$. The Chinese remainder theorem combines these into one vector modulo $L$. There are finitely many such vectors. Fix a real ball on the unit quadric contained strictly in the positive orthant. Sardari’s Theorem 1.2 produces an integral point in the required class whose normalized direction lies in this ball for every sufficiently large target. The positive coordinates then recover nonnegative polygonal indices. This proves eventual representation at $m=4,5,6$. The argument gives no numerical cutoff here, so there may still be an untested finite gap above $10^9$. Dimension three is outside the theorem. [Sardari, *Optimal strong approximation for quadratic forms*, Theorem 1.2](https://arxiv.org/pdf/1510.00462)
