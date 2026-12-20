# Prior art and the comparison problem

Review date 19 December 2026. This is a search assessment. A priority claim would need further scrutiny.

## Exact question

Let $n$ count edges. Both degrees are capped by $d$ in a finite simple bipartite graph. The two part sizes may change. An irregular competitor must have an active vertex of degree below the cap. At each common $n$, the desired inequality compares the **largest regular** $k$-matching count with the **smallest irregular** count. A tie counts as a failure. The last failing $n$ is $N_d(k)$, with zero adjoined. Look for either a matching theorem with this quantifier structure, or estimates whose combination gives it.

The strongest candidate contribution is the separation for all $k$ with $h=k-2$ and $n\ge (d-1)h(h-1)/4+32dh$, together with strict reverse examples within linear distance of the quadratic term and the resulting limit for fixed $d$. I found no earlier statement of this combined result in the sources checked. The search below also distinguishes the ingredients that have substantial precedent.

## Comparisons closest in statement

| Source and location | Scope and relevance |
|---|---|
| S. Friedland, E. Krop and K. Markström, [On the Number of Matchings in Regular Graphs, v1](https://arxiv.org/pdf/0801.2256v1#page=13), Theorem 3.8, and [Theorem 8.1(4)](https://arxiv.org/pdf/0801.2256v1#page=22) | Extremal polynomials with prescribed numbers of degree-one and degree-two vertices. The degree-two special case deserves particular caution about priority. The regular bipartite four-matching count is a universal term plus the number of four-cycles. The general comparison here ranges over all admissible multiplicities and caps. |
| L. Keough and A. J. Radcliffe, [Graphs with the Fewest Matchings, v1](https://arxiv.org/pdf/1310.1879v1#page=2), Theorem 1.8 | The lexicographic bipartite graph minimizes at fixed edge count and fixed part sizes. With two parts of size 16 and 32 edges the lex graph has two rows of degree 16. It violates cap two. Even solving every such unconstrained problem separately leaves the capped problem. |
| P. Csikvári, [Lower matching conjecture, v4](https://arxiv.org/pdf/1406.0766v4#page=3), Theorems 1.5–1.7 | Lower bounds for regular and biregular bipartite graphs. This comparison needs a lower bound on every irregular graph strong enough to exceed a regular upper extremum. |
| E. Davies, M. Jenssen and W. Perkins, [A proof of the Upper Matching Conjecture for large graphs, v2](https://arxiv.org/pdf/2004.06695v2#page=2), Theorems 3 and [7](https://arxiv.org/pdf/2004.06695v2#page=5) | For fixed degree and sufficiently many vertices divisible by $2d$, copies of $K_{d,d}$ maximize each coefficient within the regular family. The small-density proof compares short subgraphs by cluster expansion. This is particularly close in method. For a regular board their divisibility translates to $d^2\mid n$ in edges. The separation proof works at every feasible $n$ and explicitly controls nonregular graphs. It does not need their theorem. |
| M. Lelarge, [Counting matchings in irregular bipartite graphs and random lifts, v2](https://arxiv.org/pdf/1507.04739v2#page=4), Theorem 3 | Treats irregular bipartite graphs directly, including a fixed-size lower bound from Bethe entropy. The exact test below examines whether that bound alone implies the separation. |
| Cutler and Radcliffe, as presented in Y. Zhao, [Extremal Regular Graphs, Section 8, Theorem 8.2](https://arxiv.org/pdf/1610.09210#page=15) | In the independent-set formulation, clique unions minimize at fixed regular degree and suitable order. The line graph of a $d$-regular bipartite graph has degree $2d-2$. Every clique in such a line graph comes from incident edges at a single vertex, so its size is at most $d$. The comparator $K_{2d-1}$ falls outside the family for $d\ge2$. |
| Earlier [one-switch-rigidity](https://github.com/DiscreteAlias/one-switch-rigidity) work | The five- and six-matching results give much better sufficient constants at those indices. The previous working note already proposed the all-index comparison and its asymptotic coefficient. The present proof formalizes the full argument with a different witness family and a recursive majorant. The earlier geometric theorems are independent of this proof. |

## An exact test of a possible shortcut

Write $F_k$ for the maximum of the entropy in Lelarge's Theorem 3 on fractional matchings of size $k$. Equation (8), restricted to that slice, implies $\exp F_k\le Z_G(z)/z^k$ for every $z>0$. Thus the right side of the fixed-size lower bound is **at most**

$$
U(z)=\binom{\nu}{k}(k/\nu)^k(1-k/\nu)^{\nu-k}Z_G(z)/z^k
$$

where $\nu$ is the matching number. If even $\lceil U(z)\rceil$ falls below the regular count, this lower bound alone cannot certify the comparison on that pair.

Take $d=2$, $n=328$, $k=7$. The sufficient cutoff is 325 edges. Let $G$ be the path on 328 edges, $\nu=164$, and $R$ the union of 82 squares. With $z=2247/98596$ exact arithmetic gives

$$
\lceil U(z)\rceil=65\,975\,521\,070\,792
<66\,660\,846\,359\,040=m_7(R)
<66\,687\,508\,765\,504=m_7(G).
$$

The same strict ordering holds at $n=2140$, $k=32$, $z=4216/269361$. The [script](../tests/entropy.py) uses both the path recurrence and a binomial sum to evaluate the partition function. See the [exact output](../audit/entropy.txt). This does not rule out stronger deductions from Lelarge's framework.

## Methods and formal precedent

- **Deletion, walks and tree comparison.** C. D. Godsil, [Matchings and walks in graphs](https://doi.org/10.1002/jgt.3190050310), 1981, is a foundational antecedent. See also M. Abért, P. Csikvári, P. E. Frenkel and G. Kun, [Matchings in Benjamini–Schramm convergent graph sequences, v2](https://arxiv.org/pdf/1405.3271v2#page=11), on matching measures and tree-like walks. The vertex-deletion argument and comparison to a regular tree are established ideas.
- **Regular expansions.** I. M. Wanless, [Counting Matchings and Tree-Like Walks in Regular Graphs](https://doi.org/10.1017/S0963548309990678), 2010, and M. Pernici, [1/n Expansion for the Number of Matchings on Regular Graphs and Monomer-Dimer Entropy](https://doi.org/10.1007/s10955-017-1819-6), 2017. Access was at abstract or bibliographic level for these papers. The accessible [Federbush appendix, v8, equations (46)–(48)](https://arxiv.org/pdf/1607.00885v8#page=7) gives explicit corrections. E. Cohen, [Problems in Catalan Mixing and Matchings, Chapter V, Theorem 5.9](https://aco.gatech.edu/sites/default/files/documents/cohen-thesis.pdf#page=62), reduces subgraph counts in regular hosts to graphs without leaves or isolates. No novelty is claimed for the appearance of squares or a general expansion in small subgraphs.
- **Logarithmic derivatives and partition functions.** E. Davies, M. Jenssen, W. Perkins and B. Roberts, [Independent Sets, Matchings, and Occupancy Fractions, v4, Theorem 3](https://arxiv.org/pdf/1508.04675v4#page=3) compare the occupancy at positive activity for regular graphs. M. Borbényi and P. Csikvári [minimize a regular partition function](https://arxiv.org/abs/2006.16815). Pointwise generating-function bounds alone need not order individual coefficients. Here the derivative of a formal interpolant is used at a fixed index, with a ratio proof for exactly the earlier coefficients needed.
- **Square-free examples.** D. F. Daza, C. A. Trujillo and F. A. Benavides, [Sidon sets and C4-saturated graphs](https://arxiv.org/pdf/1810.05262#page=1), discuss the established sum-graph construction. The coordinate reflections used here are a bipartite instance of this principle. A one-vertex split then realizes the minimum positive deficit without creating a square.
- **Lean.** Carles Marín Muñoz's [Heilmann–Lieb formalization](https://karlesmarin.github.io/papers/heilmann-lieb/) and [Godsil moment formalization, v2](https://karlesmarin.github.io/papers/godsil-moment/) are related Lean precedents. The latter's correction concerns its introductory spectral wording. I checked the published descriptions and scope, without rebuilding that independent project. This package uses a separate finite-set model and proves its own recurrence.

## Search record and limits

Public web and arXiv searches used variations of *minimum number of k-matchings given edges maximum degree*, *fewest matchings bipartite degree sequence*, *upper and lower matching conjecture*, *irregular bipartite subpermanent bounds*, *rook placements bounded line sums*, *line graph independent set minimization*, *small density cluster expansion girth*, *regular tree monomer dimer matching coefficients*, *matching polynomial interpolation*, *tree-like walks*, *C4-free Sidon sum graphs*, and *Lean matching polynomial Godsil*. I checked primary statements and arXiv versions for the closest candidates, searched for corrections to the lexicographic and upper matching results, and looked for newer work through the review date. I found no correction changing the cited comparisons. Some publisher copies were inaccessible. This was not an exhaustive search of all languages, dissertations, subscription databases or unindexed work.

A prospective reviewer should look particularly for a general stability estimate for matchings in nearly regular line graphs, or a uniform subpermanent expansion that permits both line sums to vary. Either could subsume part of the argument. The two-sided comparison, its quantifiers and the leading constant are the appropriate units for evaluating priority.
