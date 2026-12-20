# Prior art and attribution

Review date 20 December 2026. The scope is finite simple bipartite graphs, fixed edge count, variable part sizes and cap two. Only unordered sets of disjoint edges are counted. This review distinguishes the extremizers, the method of comparison, the exact last index and the formal proof.

## Closest overlap

**S. Friedland, E. Krop and K. Markström**, [On the Number of Matchings in Regular Graphs](https://doi.org/10.37236/834), Electronic Journal of Combinatorics 15, R110, 31 August 2008. I compared [the journal article](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r110/pdf) with [arXiv:0801.2256v1](https://arxiv.org/abs/0801.2256) of 15 January 2008. The relevant cases agree. The author list here follows the journal.

- [Theorem 2.2, equations (2.12) and (2.14)](https://arxiv.org/pdf/0801.2256#page=6) gives the coefficientwise upper construction for 2-regular graphs at even order. Order equals edge count on this side. Use all squares if $4\mid n$, otherwise one six-cycle and squares. Both are bipartite. This is a stronger upper extremizer result than is needed for the exclusion argument here.
- [Theorem 3.8, case 2(b)](https://arxiv.org/pdf/0801.2256#page=13) uses prescribed counts of vertices of degrees one and two. [Equation (3.20)](https://arxiv.org/pdf/0801.2256#page=11) fixes the order of the two bounds. With two leaves and $n$ edges there are $n+1$ active vertices. In their symbols $k_{\rm paper}=1$ and $\ell=n-1$, so $\ell-k_{\rm paper}=n-2$. For even $n\ge6$ their lower graph is $P_3\cup C_{n-2}$. They index paths by vertices. That path has two edges. They also give the equal-polynomial alternative $P_7$ when $n=6$.
- **Removing the prescribed leaf count is elementary.** If there is more than one nontrivial path, identify an endpoint of one with an endpoint of another, exchanging sides of one component if necessary. This merges two paths into one, preserves all edges and introduces no multiple edges. The merged vertex has degree two. A matching in the new graph pulls back to a matching before identification, injectively as a set of edges. Repeat until there is one path. Hence the two-leaf lower construction already controls the whole irregular class for even $n\ge6$.

These observations rule out any broad priority claim for the optimizing components. They give a useful independent formulation of the question. Let $C_s(x)$ be the ordinary matching polynomial with positive coefficients for an $s$-cycle. For every even $n\ge6$ define

$$
D_{n,k}=[x^k]\left(
 (1+2x) C_{n-2}(x)
 - \begin{cases}
 (1+4x+2x^2)^{n/4} & n\equiv 0\pmod4,\\
 (1+6x+9x^2+2x^3)(1+4x+2x^2)^{(n-6)/4} & n\equiv 2\pmod4 .
 \end{cases}
 \right)
$$

The requested last edge count is the largest even $n$ with $D_{n,k}\le0$, after accounting separately for $n=4$ and the zero convention. These earlier extremal theorems make that reduction possible. I did not locate a solution of this discrete last-index problem in them. The formal proof gives its own inequalities and uses no imported assertion of either extremal theorem.

## Comparison with other bounds

| Source | Assessment against this statement |
|---|---|
| L. Keough and A. J. Radcliffe, [Graphs with the Fewest Matchings, Theorem 1.8](https://arxiv.org/pdf/1310.1879#page=2), [v1, 7 October 2013](https://arxiv.org/abs/1310.1879) | The bipartite lex graph minimizes at fixed edge count and fixed part sizes. A lex graph on an $8\times8$ board with 16 edges has two full rows of degree eight. The cap is essential. |
| E. Davies, M. Jenssen and W. Perkins, [A proof of the Upper Matching Conjecture for large graphs, Theorem 7](https://arxiv.org/pdf/2004.06695#page=5), [v2, 29 July 2021](https://arxiv.org/abs/2004.06695) | Their small-density comparison includes the scale $k$ of order $\sqrt{n}$. It controls a regular graph against copies of an optimal graph when the order is divisible by the block order. Our comparison also needs the irregular side and every admissible residual size. At degree two, the 2008 theorem is more directly applicable. |
| M. Lelarge, [Counting matchings in irregular bipartite graphs and random lifts, Theorem 3](https://arxiv.org/pdf/1507.04739#page=4), [v2, 5 November 2015](https://arxiv.org/abs/1507.04739) | This theorem does apply to irregular bipartite graphs and includes a lower bound at fixed size. It is expressed through entropy on a fractional matching polytope. It does not state the exact crossing of the two coefficients above. |
| S. Friedland et al., [Results and open problems in matchings in regular graphs](https://arxiv.org/abs/1112.5632) | A check on equivalent questions phrased in terms of subpermanents, regular upper and lower bounds and asymptotic matching entropy. The two competitors here can have different vertex counts. |
| [The Matching Boundary, linear correction](https://github.com/DiscreteAlias/matching-boundary/tree/main/linear) | The existing project gives $N_2(k)=k(k+3)/4+O(1)$ and exact examples for $k=7,8,9$. Its finite-valued remainder alone does not imply eventual periodicity. This extension keeps the graph predicate and maximum definition unchanged. |

## Methods and formalization

- Path and cycle recurrences and coefficientwise comparison are classical. See [Friedland, Krop and Markström, equations (2.5)–(2.7)](https://arxiv.org/pdf/0801.2256#page=5). The two characteristic roots of the recurrence become $1/(1-t)$ and $-t/(1-t)$ under $x=t/(1-t)^2$. The even-cycle factor follows immediately.
- The coefficient change is a specialization of the formal change-of-variable form of Lagrange inversion. See I. M. Gessel, [Lagrange Inversion, equation (2.1.7)](https://arxiv.org/pdf/1609.05988#page=3), [v1, 20 September 2016](https://arxiv.org/abs/1609.05988), Journal of Combinatorial Theory A 144, 212–249. Set $g(t)=t/(1-t)^2$ and use $\phi(t)=Z(g(t))$. The Jacobian factor $t g'(t)/g(t)=(1+t)/(1-t)$ gives the displayed transfer in the note. The Lean proof uses a formal derivative identity and induction.
- The proof combines a path lower bound with an upper bound for subsets of cycle components and a two-square lower estimate. Positivity after shifting variables and Newton forward differences are standard algebraic devices. The distinctive target is the sharp sign at every larger admissible size, including the $2\bmod4$ alternative, the finite exceptions and the strict convention. Once this is proved, minimal period and onset are short arithmetic deductions.
- There are prior Lean developments of matching polynomials. For example [Marín's MatchingPoly.lean](https://github.com/karlesmarin/godsil-gutman-lean/blob/main/MatchingPoly.lean) defines related concepts for simple graphs. I checked the public source for scope only. The proof here reuses the [finite-set definition](https://github.com/DiscreteAlias/matching-boundary/blob/main/proof/Graph.lean) and directly relates it to the ordinary generating series. No general priority claim about matching polynomials in Lean is justified.

## Search scope and residual risk

I used web and full-text arXiv searches for variations on maximum degree two, degree sequences of ones and twos, extremal matching polynomials of paths and cycles, fixed edge count, minimum numbers of size-$k$ matchings, regular upper matching, irregular lower bounds, rook polynomials, subpermanents, line-graph independent sets, coefficient comparisons for Fibonacci and Lucas polynomials, periodic and quasipolynomial behavior, Lagrange inversion, and Lean matching-polynomial projects. I checked version histories of the closest primary references and searched for corrections to the 2008 result. No correction changing the relevant cases surfaced. I used no private code or unpublished sequence as a search query.

I found no matching statement of the seven exceptions, the exact floor formula, or the sharp pair of period and onset. This is a bounded search of accessible sources. It does not establish priority. A potential overlap could be phrased solely as a comparison of Fibonacci or Lucas polynomial coefficients with powers of a quadratic, without mentioning bounded-degree bipartite graphs. Search of paid indexes, all dissertations, all languages and unindexed manuscripts remains incomplete.
