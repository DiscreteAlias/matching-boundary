# Prior art and scope of the comparison

Search assessment dated 19 December 2026. The target is a maximum over **edge counts** at a fixed degree cap $d$. For each $n$, a failure exists if some underfilled competitor has no more unordered $k$-matchings than some regular graph. Both models are simple and bipartite, the part sizes can change, and $k$ has order $\sqrt n$ near the transition.

I found no earlier result giving the linear term with bounded remainder or the two-sided square correction for this cross-class comparison. Several ingredients have direct precedents. This is a search assessment, with no claim of priority.

## Closest comparisons

**Davies, Jenssen and Perkins.** [A proof of the Upper Matching Conjecture for large graphs, v2, 29 July 2021](https://arxiv.org/abs/2004.06695), [Lemma 6 and Theorem 7](https://arxiv.org/pdf/2004.06695v2#page=5) are the closest structural reference. Their proof of strict optimality of $K_{d,d}$ already uses saturation of injective four-cycle counts. The small-density theorem includes $k$ of order $\sqrt n$. It maximizes matching counts among regular graphs at an admissible multiple of the reference order. For $K_{d,d}$ this requires $d^2\mid n$ when $n$ counts edges. The irregular graph in our comparison can have an extra active vertex, and the necessary condition is that it compete with the regular upper extremum. The older result alone gives no lower control on such a competitor. This project needs no divisibility by $d^2$ for its upper bound.

**Davies, Jenssen, Perkins and Roberts.** [Tight bounds on the coefficients of partition functions via stability, v2, 12 May 2018](https://arxiv.org/abs/1704.07784), [Theorems 5 and 6, pp. 2–3](https://arxiv.org/pdf/1704.07784v2#page=2). They explicitly identify sampling distance from $K_{d,d}$ up to constants with the fraction of vertices outside complete blocks. In a regular graph this is also the fraction of exceptional edges. Theorem 6 gives regular partition-function stability at fixed activity. Theorem 5 addresses coefficients at positive fixed density. The distance measure and its connection to blocks should be credited. Here the result controls the absolute number of exceptional edges at a vanishing density via the comparison with an irregular competitor.

**Friedland, Krop and Markström.** [On the Number of Matchings in Regular Graphs, 15 January 2008](https://arxiv.org/abs/0801.2256), [Theorem 3.8](https://arxiv.org/pdf/0801.2256#page=13) addresses prescribed degree-one and degree-two multiplicities in simple bipartite graphs. At $d=2$ this is substantial overlap in the underlying extremizers. The small $k=7,8,9$ checks here are regression examples. [Theorem 8.1](https://arxiv.org/pdf/0801.2256#page=22) already displays the first regular square term at four matchings.

**Keough and Radcliffe.** [Graphs with the Fewest Matchings, 7 October 2013, Theorem 1.8](https://arxiv.org/pdf/1310.1879#page=2). They minimize at fixed part sizes and edge count with the bipartite lex graph. Its degrees can exceed the cap. At 32 edges in a $16\times16$ board, the lex graph has two full rows of length 16, ruling it out for cap two. Fixing orders and then taking an envelope leaves this obstruction.

**Csikvári.** [Lower matching conjecture, v4, Theorems 1.5–1.7](https://arxiv.org/pdf/1406.0766#page=3) gives powerful lower bounds for regular or biregular bipartite graphs. The lower side required here includes nearly regular competitors with a single extra active vertex on one side. **Borbényi and Csikvári**, [Matchings in regular graphs, 2020](https://arxiv.org/abs/2006.16815), study minimization at positive activity. Pointwise control of a generating function leaves a separate coefficient comparison to prove.

## A quantitative attempt to recover the sign from an existing bound

Lelarge's [Counting matchings in irregular bipartite graphs and random lifts, v2, 5 November 2015, Theorem 3](https://arxiv.org/pdf/1507.04739v2#page=4) directly treats irregular bipartite graphs. Let $\nu$ be the matching number and $F_k$ the maximum Bethe entropy on the slice of fractional matchings of mass $k$. Equation (8) restricted to that slice implies $\exp(F_k)\le Z_G(z)/z^k$ for any positive activity $z$. Thus the right side of the fixed-size lower bound is at most

$$
U(z)=\binom{\nu}{k}(k/\nu)^k(1-k/\nu)^{\nu-k}Z_G(z)/z^k.
$$

Set $d=2$ and $n=k(k+3)/4+8$, just eight edges above the two-term polynomial. Let $G$ be the path with $n$ edges and $R$ the union of $n/4$ squares. Then $\nu=n/2$. For $k=32,64,128$ take $z=k(n-k)/(n-2k)^2$. [Exact rational evaluation](../tests/entropy.py) gives

$$
\lceil U(z)\rceil<m_k(R)<m_k(G)
$$

in all three cases. [Complete integers](../audit/entropy.txt) are included. Even an upper bound on that lower-bound expression is too small to certify the true sign. This test concerns the direct use of Theorem 3. Additional deductions from the framework remain possible.

## What was already known about the method

* **Regular tree-like walks and small subgraphs.** I. M. Wanless, [Counting Matchings and Tree-Like Walks in Regular Graphs](https://doi.org/10.1017/S0963548309990678), gives a regular-host algorithm for expressing small matching counts in terms of subgraphs. The publisher abstract was available. See also M. Pernici, [1/n Expansion for the Number of Matchings on Regular Graphs and Monomer-Dimer Entropy](https://doi.org/10.1007/s10955-017-1819-6), at bibliographic level, and the matching-measure approach of [Abért, Csikvári, Frenkel and Kun](https://arxiv.org/abs/1405.3271).
* **Exact normalization.** The accessible appendix in P. Federbush, [v8, equation (46), p. 7](https://arxiv.org/pdf/1607.00885v8#page=7) gives the fourth and fifth regular corrections. [Equations (3.2)–(3.3), p. 9](https://web.ma.utexas.edu/mp_arc/c/22/22-2.pdf#page=9) identify the multiplier $r-1$. In the convention here the two terms are $8b$ and $80(d-1)b$. In log coefficients the graph-dependent parts are $b$ and $-8(d-1)b$. Taking ratios and fixing edge count are essential to the linear term. Rediscovering those local constants in Lean carries no priority claim.
* **Formal work.** The [Godsil moment theorem formalization by Carles Marín Muñoz](https://karlesmarin.github.io/papers/godsil-moment/) connects matching-polynomial root moments with closed tree-like walks. The published v2 correction concerns wording in the introduction and leaves the stated Lean theorem unchanged. I reviewed the scope without rebuilding that project.
* **Construction.** The coordinate shifts used in the baseline are a Sidon-type construction. For the wider sum-graph method see [Daza, Trujillo and Benavides](https://arxiv.org/abs/1810.05262). The split construction, ratio estimate, matching representation, comparison by degree deficit and leading coefficient already belong to [The matching boundary](https://github.com/DiscreteAlias/matching-boundary). The regular five-matching identity also appears in [one-switch-rigidity](https://github.com/DiscreteAlias/one-switch-rigidity/blob/main/proof/MRegularFive.lean).

## Search record and residual risk

I searched public web and full-text arXiv indexes separately for the extremal question and the coefficient methods. Terms covered fixed-size matchings in regular graphs, fewest matchings with given edge count, maximum degree constraints, irregular and near-regular graph stability, lower and upper matching conjectures, bounded line sums, partial permanents, rook placements, line-graph independent sets, low-density cluster expansions, dimer and tree-walk coefficients, and Lean matching polynomials. I checked arXiv version records and looked for corrections and newer results affecting the main comparisons. I found no correction that changed the cited statements. Some search listings had inconsistent identifiers. I used identifiable primary texts for the theorem comparisons.

The largest remaining risk is an equivalent uniform expansion for sparse subpermanents or near-regular line graphs expressed in different notation. A regular expansion alone would need an argument at the scale of a bounded degree defect, a uniform remainder small enough to distinguish bounded changes in the edge count, and constructions for every large $k$. The literature search cannot rule out an unpublished proof, a different-language source, or a result in inaccessible subscription material. The two independent derivations in this package were written in the same investigation.
