# The matching boundary

For a simple bipartite graph $H$, let $m_k(H)$ count unordered sets of $k$ pairwise vertex-disjoint edges. Fix the number $n$ of **edges** and an integer degree cap $d\ge2$ on both sides. The part sizes can vary. Compare any $d$-regular $R$ with any capped $G$ having an active vertex of degree less than $d$. Isolated vertices in $G$ are harmless. Discard any isolates before representing a regular graph.

Define $N_d(k)$ as the largest edge count admitting a pair with $m_k(G)\le m_k(R)$, including ties. Set it to zero when there is no such pair.

## The universal period

For every fixed $d\ge 2$, subtract the quadratic and linear terms from the **actual last failing edge count**.

$$
F_d(k)=N_d(k)-\frac{(d-1)k^2+(21-9d)k}{4}.
$$

For all sufficiently large $k$, this residual repeats. Its **least positive eventual period** is $d^2$ for odd $d$ and $4d^2$ for even $d$. Every eventual period is a multiple of that number.

| Degree | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| Least period | 16 | 9 | 64 | 25 | 144 | 49 | 256 |

The [exact integer rule](universal/README.md) uses four-cycle counts of regular graphs in each edge residue modulo $d^2$. For every sufficiently large $k$, a pair at the predicted edge count achieves **strict** inequality $m_k(G)<m_k(R)$. At every greater edge count, all eligible pairs satisfy $m_k(G)>m_k(R)$. The starting index can depend on the degree. The proof leaves open a general explicit starting index and a closed table of the cheapest residues.

- [Six-page proof guide](universal/docs/Universal-Period-Audit.pdf) · [Related work](universal/docs/Related-work.md)
- [Universal.universal_period in Lean](universal/proof/FullPeriod.lean) · [Two local estimates](universal/proof/LocalBoth.lean)
- [77 exported declarations and axioms](universal/audit/FullPeriod-types.txt) · [Build and replay record](universal/docs/Verification.md)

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

Run from the repository root on Linux x86-64 with Bash, GNU Make, gzip, sha256sum, cmp, Git and Python 3.11 or later. The replay commands use the six checker binaries in the pinned Lean 4.37.0-rc2 toolchain. All four compressed exports are included.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
make check
CLEAN_SCRATCH=1 make replay
make diagnostic
```

- `make check` verifies files and saved evidence and reruns the finite suites. It runs no proof checker.
- `make replay` checks the four stored exports with six binaries each. It also requires four named type errors for a damaged copy of the universal theorem.
- `make diagnostic` checks eight earlier damaged proofs with four binaries, recovers the universal proof paths and requires con-ron to reject four further mutations. These target exclusion, attainment and both underlying estimates.
- The manual GitHub workflow also checks manifest coverage, shared inputs and checker hashes. It replays stored proofs. Source regeneration is a separate step.

For the universal project alone use `make universal-replay` and `make universal-attack`. To rebuild its 109 modules with an existing dependency cache, check the separate statement and regenerate the 77-root export, run the following with a matching checkout. If this repository already has the compiled dependencies, use `REPO=.`.

```bash
make universal-compare REPO=/path/to/prepared/checkout
```

Use `make universal-source` with the same argument to additionally replay the rebuilt proof. See [local build instructions](universal/README.md) for cache requirements. The 109 modules include 70 upstream sources and 39 modules under `universal/proof`. The three earlier projects have 17, 35 and 37 modules respectively, with shared sources.

To build and replay all four projects with one matching dependency cache, run the following.

```bash
CLEAN_SCRATCH=1 make cached REPO=/path/to/prepared/checkout
```

Optional checks include `make repo REPO=../one-switch-rigidity` for the earlier counting routines and `make -C linear degree5` for a larger finite computation. The optional `make negative` target covers the original and linear projects only. It supplies damaged proofs to all six binaries. Two may abort or panic. The diagnostic route above requires explicit theorem-specific type errors.
