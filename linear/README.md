# The second term in the matching boundary

For fixed $d\ge 2$, compare finite simple bipartite graphs with the same number $n$ of **edges**. The part sizes can vary. Take a $d$-regular reference $R$ and any graph $G$ capped by $d$ that has a vertex of degree between $1$ and $d-1$. Discard isolates. The number $m_k$ counts unordered sets of $k$ vertex-disjoint edges. A failure means $m_k(G)\le m_k(R)$, including a tie. Let $N_d(k)$ denote the largest failing edge count, with zero adjoined.

$$
N_d(k)=\frac{d-1}{4}k^2+\frac{21-9d}{4}k+O_d(1).
$$

The previous [matching-boundary](https://github.com/DiscreteAlias/matching-boundary) result controlled the error after the quadratic term to order $k$. The new estimate leaves a bounded error after two terms. There are strict reversals within a bounded distance of $N_d(k)$ for every sufficiently large $k$.

## Two graphs at a time

Let $\delta=d-1$, $h=k-2$, $L=\delta h(h-1)/4+(4-d)h$. Let $b(J)$ count unlabelled four-cycles. Define

$$
E=b(G)+\frac{n\delta^2}{4}-b(R),\qquad T=n-L+\frac{4E}{\delta^2}.
$$

Fix $B\ge0$. Throughout $|n-\delta k^2/4|\le Bk$, for all sufficiently large $k$, there is a single constant $C=C(d,B)$ independent of both graphs and of $k$.

* If a failure occurs, exactly two active vertices of $G$ have degree below $d$. They lie on the same side and have degrees $1$ and $d-1$. Also $T\le C$.
* If the degree pattern holds and $T<-C$, then $m_k(G)<m_k(R)$.

Thus the correction for one excess square in $G$ equals the correction for one missing square in $R$. The bounded error applies to the whole comparison. At fixed distance below the last failure, $G$ has only boundedly many squares and $R$ has only boundedly many edges outside $K_{d,d}$ components. The two deficient neighborhoods may overlap.

There is no claim of an exact cutoff for every finite index, monotonicity over feasible edge counts, uniqueness of the extremal graph, or a bound uniform in growing $d$.

## Proof and evidence

* [Research note](docs/Boundary-Second-Order.pdf) and [LaTeX body](docs/Boundary-Second-Order.tex)
* [Prior art](docs/prior-art.md), including a direct test of an entropy bound
* [Verification record](docs/verification.md), [44 statements](audit/statements.txt) and [axiom reports](audit/axioms.txt)
* [Exact experiments](audit/price.txt) moving a linear number of square defects between the two sides

Main declarations are in `Boundary.Board`. The supplied project includes a frozen copy of the 17 baseline modules and 18 further modules. It works as its own Lean project and can sit in the `linear/` subdirectory of the earlier checkout without changing the original project.

| Question | Where to read |
|---|---|
| What counts as a matching, failure or last failure? | [Graph](proof/Graph.lean), [Threshold](proof/Threshold.lean), [Boundary](proof/Boundary.lean) |
| What forces the two degrees? | [Pins](proof/Pins.lean), [Band](proof/Band.lean), `degree_window` |
| Where does the linear correction enter? | [First](proof/First.lean), [Closed](proof/Closed.lean), [Products](proof/Products.lean), [Signal](proof/Signal.lean) |
| Does the lower bound use actual graphs? | [Control](proof/Control.lean), [Window2](proof/Window2.lean) |
| What holds at the last failure? | [Correction](proof/Correction.lean) covers `linear_correction`, `linear_limit`, `near_strict`, `quantitative` and `boundary_rigidity` |
| When are few defects sufficient? | [Converse](proof/Converse.lean) |
| What is the common weight per square? | [SquareCost](proof/SquareCost.lean), [Price](proof/Price.lean), `square_price` |

## Local verification

From this directory, use Bash, GNU Make, Python 3.11 or later with assertions enabled, sha256sum, gzip and cmp. The first command checks recorded evidence and recomputes exact finite controls. The second runs six binaries on the stored valid export using the pinned Lean 4.37.0-rc2 release.

```bash
make check
CLEAN_SCRATCH=1 make replay
```

To rebuild every project module without fetching another Mathlib, point `REPO` at the root of a local project with the matching toolchain, nine manifest pins and a built package cache. For example, when the checkout of `one-switch-rigidity` is in the usual location, run

```bash
CLEAN_SCRATCH=1 make cached REPO="$HOME/Documents/knowledge/one-switch-rigidity"
```

The cached target compares the newly exported proof, statements and axiom lists byte for byte and then runs all six checkers. Use a trusted local environment. See [verification](docs/verification.md) for the optional high-memory test, negative controls, diagnostic replay and full Lake build.
