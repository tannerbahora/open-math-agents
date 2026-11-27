# A zero lower limit for Sun’s first-occurrence ratio

Write $F(x,y,z)=x^2+y(3y-1)/2+z(2z-1)$ and let $a(n)$ count the triples of nonnegative integers with $F(x,y,z)=n$. For each positive $k$ that occurs, define $s(k)$ to be the least positive integer with $a(s(k))=k$. Then
$$\liminf_{\substack{k\to\infty\\ k\ \mathrm{occurs}}}\frac{s(k)}{k^2}=0.$$
In particular, if every positive $k$ occurs, the conjectured positive limit of $s(k)/k^2$ is impossible. The argument does not settle whether every $k$ occurs. Sun proposed a limit between $0.9$ and $1.2$ in his published paper. The OEIS entry specifies a limit between $1.1$ and $1.2$. [Sun, *On universal sums of polygonal numbers*, Remark 1.4(c)](https://arxiv.org/abs/0905.0635) · [OEIS A165141](https://oeis.org/A165141)

The [complete Lean proof](FirstOccurrence.lean) verifies the infinite assertion for ordinary polygonal indices. Its theorem `arbitrarily_small` gives, for every real $\varepsilon>0$ and cutoff $K$, an attained count $k>K$ with $s(k)/k^2<\varepsilon$. The theorem `no_positive_limit_on_attained` rules out every positive limiting value even when the limit is restricted to counts that occur. Lean 4.36 with Mathlib checked these results with only `propext`, `Classical.choice`, and `Quot.sound`. The finite examples below are separate numerical checks.

## Counting one residue class

For every prime $p\ge5$, precisely $p(p+1)$ triples modulo $p$ satisfy $4F(x,y,z)+1\equiv0\pmod p$. To see this, put
$$(u,v,w)=(2x+3y+2z-1,\;2x-3y+2z,\;2x-4z+1).$$
The matrix of the linear part has determinant $72$. The map permutes the triples modulo $p$. Expanding gives
$$u^2+v^2+w^2=12F(x,y,z)+2=3(4F(x,y,z)+1)-1.$$
It suffices to count the representations of $-1$ by three squares over $\mathbb F_p$. Write $\chi$ for the quadratic character, extended by $\chi(0)=0$, and $\eta=\chi(-1)$. For $t\ne0$ there are $p-\eta$ pairs with $u^2+v^2=t$. Indeed $\sum_u\chi(u^2-t)=-1$ since $(u-v)(u+v)=t$ has $p-1$ solutions. For $t=0$ there are $p+(p-1)\eta$ pairs. In the sum over $w$ with $t=-1-w^2$, exactly $1+\eta$ choices give $t=0$. The total is
$$p(p-\eta)+(1+\eta)p\eta=p^2+p.$$

The Lean proof gives another exact count. Choose $a,b\in\mathbb F_p$ with $a^2+b^2=-1$. The invertible map $(u,v,w)\mapsto(r,s,t)=(au+bv,\ w+bu-av,\ w-bu+av)$ turns the three-square equation into $st=r^2-1$. When $s\ne0$, the pair $(s,r)$ determines $t$, giving $p(p-1)$ triples. When $s=0$, one has $r=1$ or $-1$, with $t$ free, giving $2p$ more.

Let $M$ be the product of the primes from 5 through $B$. By the Chinese remainder theorem the box $0\le x,y,z<M$ contains exactly
$$R=\prod_{p\mid M}p(p+1)=M^2\prod_{p\mid M}(1+1/p)$$
triples with $4F(x,y,z)+1\equiv0\pmod M$. Here the denominator 2 in $F$ is invertible modulo $M$.

## From the modular count to a first occurrence

Throughout this box $0\le F<(9/2)M^2$. All $R$ triples counted above land in a single residue class modulo $M$, which contains at most $1+(9/2)M\le5M$ possible values in that interval. None of those values is zero. By the pigeonhole principle some positive $n<(9/2)M^2$ has
$$k=a(n)\ \ge\ \frac{M}{5}\prod_{p\mid M}(1+1/p).$$
Counting points outside the box can only increase $a(n)$. Therefore $s(k)\le n$ and
$$0\le \frac{s(k)}{k^2}\le\frac{225}{2}\left(\prod_{p\mid M}(1+1/p)\right)^{-2}.$$

For completeness, the product on the right diverges before taking its inverse. Including the primes 2 and 3 temporarily, write
$$\prod_{p\le B}(1+1/p)=\prod_{p\le B}(1-1/p^2)\prod_{p\le B}(1-1/p)^{-1}.$$
The first factor is at least $1/2$ by the telescoping product $\prod_{j=2}^\infty(1-j^{-2})=1/2$. The second is at least $\sum_{j=1}^{\lfloor B\rfloor}1/j$ by expansion and unique prime factorization. Removing 2 and 3 divides by 2. Thus $\prod_{p\mid M}(1+1/p)$ tends to infinity. The counts $k$ above tend to infinity as well, and their ratios tend to zero. This proves the assertion for ordinary, nonnegative polygonal indices. It uses no angular equidistribution or class-number estimate.

## Explicit checks

The first positive input $n$ for which $k=a(n)>33$ and $n/k^2<0.9$ is $10{,}143{,}892$, with $k=3{,}363$. An earlier occurrence of that same $k$ would also cross $0.9$, so $s(3{,}363)=10{,}143{,}892$. Its ratio is $0.89691416\ldots$.

The [exhaustive checker](FirstCrossing.cs) multiplies the square, pentagonal and hexagonal indicator polynomials through this input with an exact number-theoretic transform. It pads past three times the cutoff to avoid cyclic wraparound. The prime modulus $469{,}762{,}049$ exceeds the number of pairs of possible pentagonal and hexagonal indices for every input tested. Each polynomial coefficient recovered in the range is therefore the actual count.

Direct enumeration gives $a(56{,}971{,}406)=8{,}254$. Consequently
$$\frac{s(8{,}254)}{8{,}254^2}\le\frac{56{,}971{,}406}{68{,}128{,}516}=0.8362343603\ldots.$$
This also violates the pointwise lower bound $0.9$ suggested by the data in A165141. The proof of the limiting assertion uses the infinite construction above. No assertion that $56{,}971{,}406$ is the first occurrence is needed.

The [reproducible check](check_ratio.py) enumerates each pentagonal and hexagonal pair and tests whether the remainder is a square. A separate calculation gave the same count by tabulating all square-plus-pentagonal sums first and then adding each hexagonal term. The script also checks the local product numerically at prime and composite moduli, including $385=5\cdot7\cdot11$.

```sh
python -I check_ratio.py
csc /optimize+ /out:FirstCrossing.exe FirstCrossing.cs
./FirstCrossing.exe
```
