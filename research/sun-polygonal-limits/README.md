# Almost-universality of the square, pentagonal and hexagonal sum

This is a research argument using published analytic theorems. The elementary transfer and the application of the analytic estimates received an independent proof review. The accompanying executable checks finite arithmetic cases. The full analytic argument has not been formalized in Lean.

Let \(A(n)\) count triples of nonnegative integers satisfying
\(n=x^2+y(3y-1)/2+z(2z-1)\). For every \(\epsilon>0\), there is a positive constant \(c_\epsilon\) such that \(A(n)\ge c_\epsilon n^{1/2-\epsilon}\) for all sufficiently large \(n\). In particular the case \(m=3\) of Sun's conjecture on eventual diagonal ternary representations holds. The general conjecture fails for \(m=33\), where polygonal orders 34, 35 and 36 omit infinitely many inputs. The lower-bound constant for \(m=3\) is ineffective, so possible individual exceptions to the original \(m=3\) universality statement remain unresolved. [Kernel-checked disproof for \(m=33\)](https://github.com/lefttosolve2/open-math-agents/pull/15250)

## Counting signed representations

Write \(M=6n+1\), let \(r_3(2M)\) count all signed ordered three-square representations of \(2M\), and let \(R(4M)\) count all integer vectors \((w,f,g)\) satisfying
\[
24w^2+f^2+3g^2=4M,\qquad f\equiv-1\pmod 6,\quad g\equiv-1\pmod 4.
\]
We first show that there is an absolute constant \(C\) such that
\[
r_3(2M)\le 12+C\bigl(1+\log(2M)\bigr)R(4M).
\]
The construction below uses the transformations in Sun's proof of Theorem 1.7(i). We keep track of how many of those transformations can occur for a single value of \(M\). [Sun, *On universal sums of polygonal numbers*](https://arxiv.org/abs/0905.0635)

1. For each representation \(a^2+b^2+c^2=2M\), permute the coordinates to put its unique even coordinate first. Set \(r=a/2, u=(b+c)/2, v=(b-c)/2\). Then \(M=2r^2+u^2+v^2\), and \(u,v\) have opposite parity. At least one of \(u,v\) is a unit modulo 3, since otherwise \(M\equiv2r^2\equiv1\pmod3\). Swap the two if necessary so \(v\) is a unit modulo 3. Then \(3\mid u^2+2r^2\). If \(u=r=0\), the original triple is a permutation of \((0,\pm\sqrt M,\pm\sqrt M)\). These give at most 12 triples in total, which we discard.

2. Whenever \(3\mid h^2+2k^2\), choose the sign of \(k\) so \(h\equiv k\pmod3\). Set \(Y=(h+2k)/3\) and \(Z=(h-k)/3\), giving \(h^2+2k^2=3Y^2+6Z^2\). If \(v\not\equiv n\pmod2\), apply this identity to \((u,r)\) and set \(X=v\).

3. Otherwise put \(B=u^2+2r^2>0\). Divide the pair \((u,r)\) by its common power \(3^j\), where \(j\ge0\) is maximal. The resulting pair has an entry prime to 3. To restore a factor of 9 in its norm, use one of
\[
L_+(c,d)=(c+4d,2c-d),\qquad L_-(c,d)=(c-4d,2c+d).
\]
Both satisfy \(c'^2+2d'^2=9(c^2+2d^2)\) and \(c'+d'\equiv0\pmod3\). At the first lift choose a sign with \(3\nmid c'\), which exists because the input pair has at least one unit. Thereafter \(c\equiv-d\not\equiv0\pmod3\), and \(L_-\) preserves a unit in both coordinates. Apply exactly \(j\) lifts. Their result \((c,d)\) has \(B=c^2+2d^2\). In particular \(c,d\) are both units modulo 3 because \(3\mid B\). If \(j=0\), this final assertion follows directly from \(3\mid B\) and the maximality of \(j\). Now \(c\equiv u\not\equiv v\equiv n\pmod2\), and \(3\mid v^2+2d^2\). Apply the identity in step 2 to \((v,d)\) and set \(X=c\).

4. In both cases \(M=X^2+3Y^2+6Z^2\) with \(X\not\equiv n\pmod2\). Since \(M\) is odd, \(X,Y\) have opposite parity. Checking \(M\equiv2n+1\pmod4\) for the two parities of \(n\) shows that \(Z\) is even. Set \(w=Z\), \(f=\pm(X+3Y)\) and \(g=\pm(X-Y)\). The two latter expressions are odd, and \(3\nmid X\) by the equation for \(M\). Their signs can therefore be chosen to meet the two required congruences. The identity \((X+3Y)^2+3(X-Y)^2=4X^2+12Y^2\) gives a point counted by \(R(4M)\).

Each fixed choice of permutation, interchange, signs, parity branch and lift depth is an invertible rational linear map between the three completed coordinates. For \(j>0\), only the first lift sign can vary. All other lift matrices are \(L_-\). Also \(9^j\le B\le M\). There are consequently \(O(1+\log(2M))\) maps in total, each with at most one preimage for a given output. This proves the claimed counting inequality.

## From signed counts to a positive octant

The primitive three-square theorem applies to every \(2M=12n+2\), which is 2 or 6 modulo 8. The standard ternary form itself therefore represents \(2M\) primitively. Duke and Schulze-Pillot, Theorem 3(i), with \(q_0=a^2+b^2+c^2\) and \(h=0\), gives \(r_3(2M)\gg_\delta M^{1/2-\delta}\) for each \(\delta>0\). Indeed the spinor-genus main term has that lower bound, and the error in that theorem has a fixed positive power saving. Their restriction on the square part is vacuous when \(h=0\). Applying the counting inequality and absorbing the logarithm gives \(R(4M)\gg_\delta M^{1/2-\delta}\) for every \(\delta>0\). [Primitive three-square theorem, Wieser, Theorem 1.1.2](https://doi.org/10.3929/ethz-b-000512858) · [Duke and Schulze-Pillot, Theorems 1 and 3](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

Apply their sector estimate, Theorem 1, to
\[
q(a,b,c)=24a^2+36b^2+48c^2,\qquad h=(0,-1/6,-1/4).
\]
Its Hessian is \(D=\operatorname{diag}(48,72,96)\). Thus \(Dh\in\mathbb Z^3\), \(q(h)=4\), and the least integer \(N\) for which \(ND^{-1}\) is integral with even diagonal is \(N=576\). The vectors of \(h+\mathbb Z^3\) of norm \(4M\) correspond bijectively to the count \(R(4M)\) via \((a,b,c)=(w,f/6,g/4)\). Only 2 and 3 divide the level. At those primes, \(v_2(4M)=2\) and \(v_3(4M)=0\), so the square-part restriction in Lemma 3 and Theorem 1 is satisfied uniformly.

Choose a fixed spherical cap of positive normalized measure \(\mu\) strictly inside the positive octant on \(q=1\), using the diagonal linear isometry to the ordinary sphere. Theorem 1 gives its count on the ellipsoid of norm \(4M\) as
\[
\mu R(4M)+O_\delta\bigl(R(4M)M^{-1/175}+M^{1/2-1/175+\delta}\bigr).
\]
Taking the exponents \(\delta\) in the signed lower bound and the error smaller than \(1/400\) makes the error \(o(R(4M))\). A point in the cap has \(w>0\), \(y=(f+1)/6>0\) and \(z=(g+1)/4>0\). Each one gives a distinct ordinary representation of \(n\) counted by \(A(n)\). This proves the assertion, including its quantitative lower bound. The ineffectiveness comes from Siegel's bound used in Lemma 5 of Duke and Schulze-Pillot. The proof here uses their published analytic estimates in addition to Sun's elementary transformations. [Duke and Schulze-Pillot, *Inventiones Mathematicae* 99 (1990), 49–57](https://doi.org/10.1007/BF01234411)

## Reproducible arithmetic check

Run `python small/check_signed_count.py --through 5000` with Python 3. The check enumerates triples with the unique even coordinate first. Permuting that coordinate across the three positions accounts for 10,260,720 ordered three-square inputs over the 5,001 norms. The transfer produced 427,504 distinct signed outputs in total. Within each output and recorded chart it found at most one preimage with the even coordinate first. It also verified compatibility with primitive inputs and separately exercised every normalization depth from 1 to 100 using the primitive triples \((2t,2t+1,2t-1)\), with \(t=3^j\).
