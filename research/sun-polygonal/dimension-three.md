# The square, pentagonal and hexagonal case for all sufficiently large integers

Let $a(n)$ count triples of nonnegative indices satisfying $n=x^2+P_5(y)+P_6(z)$, where $P_k(j)=(k-2)j(j-1)/2+j$. Let $r_3(j)$ count ordered, signed representations of $j$ by three squares. Then
$$a(n)\sim \frac{r_3(12n+2)}{96}.$$
In particular $a(n)>0$ for all sufficiently large $n$. The argument supplies no explicit threshold. This is the $m=3$ eventual assertion in [Sun's A160324 conjectures](https://oeis.org/A160324). The argument below is a written proof for review.

## Exact count with unrestricted integer indices

Let $g(n)$ count triples with $x,y,z\in\mathbb Z$. We first prove
$$12g(n)=r_3(12n+2).$$
Write $N=6n+1$ and $H(a,b,w)=a^2+ab+b^2+6w^2$. Completing squares in the polygonal expression gives
$$24n+4=24w^2+U^2+3V^2,\qquad U\equiv-1\pmod6,\quad V\equiv-1\pmod4.$$

For fixed $w$, put $M=N-6w^2$. If positive, $M$ is odd and $M\equiv1\pmod3$. In the representations $a^2+ab+b^2=M$, the three nonzero residue pairs $(a,b)\bmod2$ occur equally often. The invertible norm-preserving transformation $(a,b)\mapsto(-b,a+b)$ cycles these three residues. Thus two thirds of the representations have $b$ odd. The map $U=2a+b,\ V=b$ is a bijection from these onto the odd pairs with $U^2+3V^2=4M$. Every such $U$ is a unit modulo 3. Of the four independent sign choices for the nonzero numbers $U,V$, exactly one fulfills the two displayed congruences. Each choice fulfilling them recovers a unique pair of integer polygonal indices. Neither side has representations for negative $M$, and $M=0$ is impossible. Summing over $w$ gives $g(n)=r_H(N)/6$.

The linear change
$$(a,b,w)\longmapsto (a+b+2w,\,-a+2w,\,-b+2w)=(u,v,s)$$
changes $2H(a,b,w)$ into $u^2+v^2+s^2$. The inverse is $w=(u+v+s)/6,\ a=2w-v,\ b=2w-s$. Every triple representing $2N=12n+2$ has even coordinate sum. Exactly two coordinates are nonzero modulo 3. Among their four sign choices exactly two give coordinate sum zero modulo 3. This proves $r_H(N)=r_3(2N)/2$ and the claimed identity. A [direct count](check_counts.py) checked every $0\le n\le100{,}000$ independently. Sun had already proved the existence of an integer-index representation for every $n$, even with the square index even. [Sun, Theorem 1.7(i)](https://arxiv.org/abs/0905.0635)

There is a second way to verify the factor 12. The affine map
$(w,y,z)\longmapsto (3y+2z-1+2w,\;-3y+2z+2w,\;-4z+1+2w)=(u,v,s)$
has squared norm $12n+2$. Its inverse has coordinates $(u+v+s)/6$, $(u-v+1)/6$, $(u+v-2s+3)/12$. Call a triple admissible if all three quotients are integers. This is a condition on the residues modulo 12. For each residue triple of squared norm $2\bmod12$, exactly four of the 48 signed permutations are admissible, counted with multiplicity. Double count the pairs consisting of a representation and a signed permutation taking it to an admissible representation. Each signed permutation is invertible, so $4r_3(12n+2)=48g(n)$. The [Lean file](SignedCounts.lean) checks the norm, both inverse laws, and the four-out-of-48 calculation on every residue triple.

## Size of the unrestricted count

For $J=12n+2\equiv2\pmod4$, Gauss's formula gives $r_3(J)=12H(4J)$ with $H$ the Hurwitz class number. Write $J=2t f^2$ with $t$ squarefree and odd, and set $D=-8t$. This is a fundamental discriminant. The primitive classes of discriminant $Df^2=-4J$ alone contribute a positive constant multiple of $h(Df^2)$ to $H(4J)$. The quadratic order class-number formula gives $h(Df^2)\ge h(D)\varphi(f)$ here, since the units in discriminant $D$ are just $\pm1$. Siegel's bound gives $h(D)\gg_\epsilon |D|^{1/2-\epsilon}$, and $\varphi(f)\gg_\epsilon f^{1-\epsilon}$. Consequently
$$r_3(12n+2)\gg_\epsilon (n+1)^{1/2-\epsilon}$$
for every fixed $\epsilon>0$, including along sequences with large square factors. [Gauss’s three-square count, Theorem 5.4](https://fsw01.bcc.cuny.edu/cormac.osullivan/Research/topographs-revised.pdf) · [Quadratic order class numbers, Theorem 7.24](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf) · [Siegel’s class-number bound](https://hrj.episciences.org/6488/pdf)

## Recovering ordinary polygonal indices

Apply Duke and Schulze-Pillot’s angular equidistribution theorem with congruence conditions to the diagonal form $Q(v)=24v_1^2+36v_2^2+48v_3^2$, the coset $h+\mathbb Z^3$ with $h=(0,-1/6,-1/4)$, and $T=24n+4$. Indeed,
$$Q(x,y-1/6,z-1/4)=24\big(x^2+P_5(y)+P_6(z)\big)+4.$$
The Gram matrix in their convention is $A=\operatorname{diag}(48,72,96)$. We have $Ah=(0,-12,-24)\in\mathbb Z^3$, $Q(h)=4$, and the level is $\mathrm{lcm}(96,144,192)=576$. The square part of $T$ at the level primes is bounded uniformly since $v_2(T)=2$ and $v_3(T)=0$. Thus the restriction in their Lemma 3 and Theorem 1 holds for this entire sequence. [Duke and Schulze-Pillot, *Representation of integers by positive ternary quadratic forms and equidistribution of lattice points on ellipsoids*, Theorem 1](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

For every fixed admissible angular region $\mathcal F$ the theorem estimates the difference from $\mu(\mathcal F)g(n)$ by
$$O\big(g(n)T^{-1/175}+T^{1/2-1/175+\epsilon}\big).$$
Taking $\epsilon<1/350$ in this estimate and in the lower bound above makes the error $o(g(n))$. The positive octant has measure $1/8$ by sign symmetry. Its interior gives ordinary nonnegative polygonal indices. Conversely every solution with ordinary indices has $v_1\ge0$, $v_2\ge-1/6$ and $v_3\ge-1/4$, so its normalized direction is in any fixed neighborhood of the closed octant once $n$ is large. Neighborhoods bounded by finitely many coordinate cuts suffice, and their measures decrease to $1/8$. The octant boundary has measure zero. This gives $a(n)\sim g(n)/8=r_3(12n+2)/96$.

Together with the [other dimensions](README.md), any possible exception to the diagonal conjecture lies in a finite set of pairs $(m,n)$, with $m\in\{3,4,5,6\}$ and $n>10^9$. The analytic estimates do not identify the last integer that must be checked.
