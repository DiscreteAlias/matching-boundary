# The degree-two matching boundary

For every $k\ge 2$, what is the **last edge count** at which a 2-regular graph can tie or beat a graph with a leaf on the number of $k$-matchings?

[Six-page proof](docs/Degree-Two-Clock.pdf) · [Lean statements](audit/statements.txt) · [Replay record](docs/verification.md) · [Prior work](docs/prior-art.md)

Both graphs are finite, simple and bipartite. Count unordered sets of disjoint edges. The graphs have the same number of edges, and their part sizes may differ. Remove isolated vertices. The regular graph $R$ has degree two everywhere. Its competitor $G$ has maximum degree at most two and a degree-one vertex. Define $N_2(k)$ to be the largest $n$ admitting some such pair with $m_k(G)\le m_k(R)$, or zero for the empty set.

## Exact answer

Round $k(k+3)/4$ to the nearest multiple of four, with midpoints rounded upward.

$$
g(k)=4\left\lfloor\frac{k(k+3)+8}{16}\right\rfloor.
$$

Then $N_2(k)=g(k)$ except at the following seven indices.

| $k$ | 2 | 5 | 8 | 11 | 21 | 24 | 37 |
|---|---|---|---|---|---|---|---|
| $g(k)$ | 4 | 12 | 24 | 40 | 128 | 164 | 372 |
| $N_2(k)$ | 0 | 10 | 20 | 36 | 124 | 160 | 368 |

**Strict wins.** There is no strict win by $R$ for $2\le k\le5$. For every $k\ge6$ the strict and tie-inclusive boundaries coincide. At $n=N_2(k)$ a disjoint union of $n/4$ squares beats a two-edge path plus an $(n-2)$-cycle.

**Sharp periodicity.** Write $E(k)=N_2(k)-k(k+3)/4$. For $p>0$ and $t\ge2$,

$$
\big(\forall k\ge t,\ E(k+p)=E(k)\big)
\quad\Longleftrightarrow\quad
16\mid p\ \text{ and }\ t\ge38.
$$

From $38$ onward, $4E(k)=8-((k(k+3)+8)\bmod 16)$. The first complete period of $4E$ is

$$
(-6,-6,8,4,-2,6,-4,0,2,2,0,-4,6,-2,4,8).
$$

The error at 37 is $-2$ edges, outside the entire later range $[-3/2,2]$. The theorem concerns degree two. The [previous two-term estimate](https://github.com/DiscreteAlias/matching-boundary/tree/main/linear) still leaves a bounded remainder at larger fixed degrees.

## What to inspect

| Claim | File and theorem |
|---|---|
| The original finite graph definitions | [Graph](proof/Graph.lean), [Family](proof/Family.lean), [Threshold](proof/Threshold.lean) |
| Every graph gives a list and every admissible list can be realized | [Clock](proof/Clock.lean) · `Two.interpretation` |
| The actual last failure, including existence and exclusion | [Clock](proof/Clock.lean) · `Two.board_last`, `Two.graph_formula` and [the piecewise definition](proof/Round.lean) |
| Exact starting index and all eventual periods | [Clock](proof/Clock.lean) · `Two.graphClock` and [Period](proof/Period.lean) |
| Strict convention | [Strict](proof/Strict.lean) · `Two.strictHit`, `Two.strictThreshold` |
| Change of variable, normalized weights, bounds | [Transfer](proof/Transfer.lean), [Kernel](proof/Kernel.lean), [Match](proof/Match.lean), [Fan](proof/Fan.lean), [Cut](proof/Cut.lean) |
| Uniform exclusions, witnesses and exceptions | [Round](proof/Round.lean), [Finite](proof/Finite.lean) |

The proof uses a formal power series substitution that turns every even cycle into a factor $1+t^\ell$ and every nonempty path into a factor dominating $1+t^2$. This gives a universal lower bound on $G$. A two-term square witness and an upper bound over **all** regular graphs settle the crossing. The proof never assumes monotonicity. At $k=9$ the sign changes twice on three successive even edge counts.

Friedland, Krop and Markström already give the key extremal component shapes in [Theorems 2.2 and 3.8](https://doi.org/10.37236/834). See the [comparison with their result](docs/prior-art.md) for the short reduction to the two-leaf case. The contribution under review is the exact last comparison and its arithmetic consequences. No claim of priority is made.

## Local verification

Run inside this directory. It is a self-contained subproject with separate manifests. No changes to the parent project are required for local checks.

```bash
make check
make replay
make diagnostic
```

- `make check` verifies the file hashes and saved records and reruns both exact arithmetic controls. It needs Bash, GNU make, coreutils and Python 3.11 or newer. It performs no kernel replay.
- `make replay` expands the theorem export and checks it with six pinned Linux binaries from Lean 4.37.0-rc2. No local Mathlib tree is needed for this target.
- `make diagnostic` makes four defective copies in turn and requires four named type errors for each. It checks the expected diagnostic, including the theorem name.

For a fresh project rebuild with a matching local Mathlib cache, use the following from this directory. Choose the path of a project with the same dependency pins and installed package objects.

```bash
make cached REPO=/absolute/path/to/project-with-matching-cache
```

This builds all 37 modules in a new output directory, compares the statements, axiom lists and proof export byte for byte, and replays all six checkers. The alternative `make source` uses Lake's environment when local dependencies are already set up. Only the cached route was used for the clean rebuild. For low disk space set `OUT` to a scratch directory on a different filesystem or set `CLEAN_SCRATCH=1` to remove the temporary run directory on success.

See [verification](docs/verification.md) before interpreting the results. The proof export and data are local. No network access is required by the finite checks, cached build or kernel replay once the pinned tools and dependencies are available.
