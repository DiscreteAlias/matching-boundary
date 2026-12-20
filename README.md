# The matching boundary

For a simple bipartite graph $H$, let $m_k(H)$ count unordered sets of $k$ pairwise vertex-disjoint edges. Fix the number $n$ of **edges** and an integer degree cap $d\ge2$ on both sides. The numbers of vertices on either side can vary. Compare any $d$-regular $R$ with any capped $G$ having an active vertex of degree less than $d$. Isolated vertices in $G$ are harmless. Discard any isolates before representing a regular graph.

For every $k\ge2$ put $h=k-2$. Then

$$
n\ge \frac{(d-1)h(h-1)}4+32dh\quad\Longrightarrow\quad m_k(R)<m_k(G).
$$

Define $N_d(k)$ as the largest edge count admitting a pair with $m_k(G)\le m_k(R)$, including ties. Set it to zero when there is no such pair. For each fixed $d$,

$$
N_d(k)=\frac{d-1}{4}k^2+O_d(k).
$$

In particular the coefficient $(d-1)/4$ is sharp. The exact finite threshold and the order within the regular class remain open here. The two classes can reverse even above the bare quadratic term. With $d=2$, $k=8$, a 20-edge path gives 1,287 and five squares give 1,360.

## Read the proof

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

## Public verification

[Run history](https://github.com/DiscreteAlias/matching-boundary/actions/workflows/verify.yml) · [Manual workflow](.github/workflows/verify.yml)

The workflow runs the finite checks and replays the stored proof with six pinned checker binaries. It then runs `python3 -B check/diagnostic.py`. Four binaries must report a type mismatch in a deliberately damaged copy of `Boundary.Board.sharp_constant`. The two binaries that panic on this input are excluded from this diagnostic step. The [verification record](docs/verification.md) covers all six outcomes and the separate source rebuild.

## Local commands

Use a trusted local environment with Bash, GNU Make, gzip, sha256sum, cmp and Python 3.11+. The proof targets Lean 4.37.0-rc2. Run commands from the unpacked project root.

```bash
make check
make replay
```

The first command inspects receipts and runs the exact finite controls. The second rechecks the compressed export using six binaries from the pinned Lean release. Neither requires a Mathlib download. An optional `make negative` damages one proof in a temporary file. This can cause checker panics. The normal replay leaves the proof intact.

With an existing checkout of the six-matching project beside this directory, use its dependency cache and counting programs locally.

```bash
make repo REPO=../one-switch-rigidity
make cached REPO=../one-switch-rigidity CLEAN_SCRATCH=1
```

The cached build requires compiled objects for the additional Mathlib imports. It checks the nine package pins, rebuilds all 17 project modules, compares the statements, axioms and export byte for byte, then runs the six checkers. See [verification](docs/verification.md) for the standard Lake alternative and disk use.

This standalone project does not alter the earlier repository. No remote workflow is needed.
