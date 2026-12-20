# The matching boundary

For a simple bipartite graph $H$, let $m_k(H)$ count unordered sets of $k$ pairwise vertex-disjoint edges. Fix the number $n$ of **edges** and an integer degree cap $d\ge2$ on both sides. The part sizes can vary. Compare any $d$-regular $R$ with any capped $G$ having an active vertex of degree less than $d$. Isolated vertices in $G$ are harmless. Discard any isolates before representing a regular graph.

Define $N_d(k)$ as the largest edge count admitting a pair with $m_k(G)\le m_k(R)$, including ties. Set it to zero when there is no such pair.

## The exact degree-two boundary

For $k\ge2$, round $k(k+3)/4$ to the nearest multiple of four, rounding midpoints upward. The result is the last edge count at which a 2-regular graph can tie or beat a capped graph with a leaf, with exactly seven exceptions.

$$
N_2(k)=4\left\lfloor\frac{k(k+3)+8}{16}\right\rfloor
\qquad\text{outside the table below.}
$$

| $k$ | 2 | 5 | 8 | 11 | 21 | 24 | 37 |
|---|---|---|---|---|---|---|---|
| $N_2(k)$ | 0 | 10 | 20 | 36 | 124 | 160 | 368 |

The error $N_2(k)-k(k+3)/4$ has **least eventual period 16** and **earliest starting index 38**. For every $k\ge6$, requiring a strict win gives exactly the same boundary. For $2\le k\le5$ the regular graph can never win strictly.

- [Exact result and verification instructions](degree-two/README.md) · [Six-page proof](degree-two/docs/Degree-Two-Clock.pdf)
- [Graph formula and periodicity in Lean](degree-two/proof/Clock.lean) · [Strict wins](degree-two/proof/Strict.lean)
- [27 exported statements](degree-two/audit/statements.txt) · [Verification record](degree-two/docs/verification.md) · [Prior art and the 2008 extremal constructions](degree-two/docs/prior-art.md)

## The second term and boundary rigidity

For each fixed $d\ge2$, as $k$ grows,

$$
N_d(k)=\frac{d-1}{4}k^2+\frac{21-9d}{4}k+O_d(1).
$$

For every sufficiently large $k$, a strict reversal occurs within a bounded distance of $N_d(k)$. Every failing pair within any fixed distance of that boundary has exactly two underfilled active vertices in $G$, on the same side, with degrees $1$ and $d-1$. The number of four-cycles in $G$ and the number of edges of $R$ outside $K_{d,d}$ components stay bounded.

Throughout a fixed linear window around the quadratic term, each additional four-cycle in $G$ and each missing four-cycle in $R$ carries the same leading weight of $4/(d-1)^2$ edges in the comparison. The error in the combined correction stays bounded. The exact last failure can still depend on the available graph sizes.

- [Second-order theorem and proof](linear/README.md) · [Eight-page research note](linear/docs/Boundary-Second-Order.pdf)
- [Linear correction and rigidity in Lean](linear/proof/Correction.lean) · [Converse](linear/proof/Converse.lean) · [Square comparison](linear/proof/Price.lean)
- [44 exported statements](linear/audit/statements.txt) · [Verification record](linear/docs/verification.md) · [Prior art](linear/docs/prior-art.md)

## Original finite bound and leading term

For every $k\ge2$ put $h=k-2$. Then

$$
n\ge \frac{(d-1)h(h-1)}4+32dh\quad\Longrightarrow\quad m_k(R)<m_k(G).
$$

The original proof establishes the sharp leading coefficient with a linear remainder. The extension above reduces that remainder to a bounded term after the linear correction.

- [Seven-page research note](docs/Matching-Boundary.pdf) and [LaTeX body](docs/Matching-Boundary.tex)
- [Prior work and a quantitative comparison with the irregular entropy bound](docs/prior-art.md)
- [What was run and how to replay it](docs/verification.md)
- [All 35 exported statements](audit/statements.txt) and [axiom reports](audit/axioms.txt)

The main results are in the namespace `Boundary.Board`. The theorem `all_k` in [Boundary.lean](proof/Boundary.lean) uses singleton matching counts for the number of edges. The theorem `sharp_constant` in [Threshold.lean](proof/Threshold.lean) proves the limit of the actual maximum of failing edge counts divided by $k^2$. The proof also constructs a strict reversed pair in an explicit finite interval.

| Step | Source |
|---|---|
| Graph, deletion, two orientations, deficit | [Graph](proof/Graph.lean), [Degree](proof/Degree.lean) |
| Formal power series and vertex messages | [Series](proof/Series.lean), [Message](proof/Message.lean), [Tree](proof/Tree.lean) |
| Recursive bounds and the two square extremes | [Flow](proof/Flow.lean), [Path](proof/Path.lean) |
| Formal differential equation, interpolation, finite evaluation, coefficient ratios | [Curve](proof/Curve.lean), [Eval](proof/Eval.lean), [Ratio](proof/Ratio.lean) |
| Uniform comparison and reversal | [Error](proof/Error.lean), [Compare](proof/Compare.lean), [Separation](proof/Separation.lean) |
| Splitting, witnesses and the limit | [Split](proof/Split.lean), [Family](proof/Family.lean), [Threshold](proof/Threshold.lean) |

## Verification

[GitHub Actions history](https://github.com/DiscreteAlias/matching-boundary/actions/workflows/verify.yml) · [Manual workflow](.github/workflows/verify.yml)

The root project contains the original proof. The [second-order project](linear/) and the [degree-two project](degree-two/) each include the same 17 baseline modules. They add 18 and 20 modules respectively. Run these commands from the repository root with Bash, GNU Make, gzip, sha256sum, cmp and Python 3.11 or later.

```bash
make check
CLEAN_SCRATCH=1 make replay
make diagnostic
```

The first command verifies the manifests and saved evidence and reruns the finite suites. The second replays each stored proof with six binaries from Lean 4.37.0-rc2. The third requires four checkers to identify the precise type mismatch in each of eight intentionally damaged proofs. The manual GitHub workflow performs these checks. It also verifies file coverage and the pinned checker hashes.

To compile **all three** projects locally from source, use an existing dependency cache that matches the toolchain and nine package pins. For example, with a prepared sibling checkout, run

```bash
CLEAN_SCRATCH=1 make cached REPO=../one-switch-rigidity
```

The cached build compiles the 17-module original, the 35-module linear correction and the 37-module degree-two project in sequence. It compares each set of statements, axiom reports and proof export byte for byte, then runs the six binaries on each rebuilt export. To check a single extension, use `make -C linear` or `make -C degree-two` with the desired target and an absolute cache path.

Optional checks include `make repo REPO=../one-switch-rigidity` for the earlier counting routines and `make -C linear degree5` for a more memory-intensive finite computation. The optional `make negative` target covers the original and linear projects only. It supplies damaged proofs to all six binaries. Two may abort or panic. Use `make diagnostic` for all three projects and explicit theorem-specific type errors.
