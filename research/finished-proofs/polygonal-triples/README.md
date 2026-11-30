# Nine polygonal-number triples through 100 million

Write \(P_s(x)=(s-2)x(x-1)/2+x\). For each triple below, the exhaustive computation found an integer \(x\) and nonnegative integers \(y,z\) with \(n=P_m(x)+P_j(y)+P_k(z)\) for every integer \(0\le n\le100{,}000{,}000\). The first summand admits negative indices. The tested triples occur in a search related to Sun's proposed lists of universal sums. [OEIS A255916](https://oeis.org/A255916)

| Generalized order \(m\) | Ordinary order \(j\) | Ordinary orders \(k\) tested |
| ---: | ---: | --- |
| 5 | 3 | 57 |
| 7 | 3 | 34, 35, 36, 37, 38, 40, 43 |
| 7 | 4 | 38 |

The program first marks every attainable sum of the first two terms in a bit array. For each integer in the tested range it tries the possible third terms in increasing order until it finds a marked remainder. A first-hole value of \(-1\) means that the entire finite search succeeded. Whether each triple represents every integer beyond this range remains open here.

Compile the [source](exceptional_pairs.cpp) with a C++17 compiler and run the resulting program with the argument `100000000`. The [output](results.txt) records the result for every triple. An independent bitset calculation also confirmed all nine triples through 200,000.
