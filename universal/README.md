# The universal period of the matching boundary

The main theorem is [Universal.universal_period](proof/FullPeriod.lean). Its only inputs are a natural number and a proof that it is at least two. Both estimates assumed in the earlier [period reduction](proof/UniversalPeriod.lean) are proved in [LocalBoth.lean](proof/LocalBoth.lean). The [six-page guide](docs/Universal-Period-Audit.pdf) gives the mathematical argument and audit scope.

## What is proved

Fix an integer $d\ge 2$. A failure at edge count $n$ is a pair of finite simple bipartite graphs $G,R$ with $n$ edges each. The graph $R$ is $d$-regular, $G$ has maximum degree at most $d$ and at least one vertex of positive degree less than $d$, and $m_k(G)\le m_k(R)$. Here $m_k$ counts unordered matchings of size $k$. Either part size may vary. Let $N_d(k)$ be the greatest failing edge count, with zero as the empty-set convention. The tail concerns $k\ge 3$.

Write $q=d-1$, $L_d(k)=[qk^2+(12-9q)k]/4$ and $C_q=(73q^2-90q+32)/(6q)$. For a regular graph $H$ of the same degree let $c(H)=|E(H)|-4b(H)/q^2$, where $b$ counts unoriented four-cycles. For all sufficiently large $k$ the exact formula is

$$
N_d(k)=\max\{n\in\mathbb Z : \exists H,\quad n\equiv |E(H)|\pmod{d^2},\quad n+c(H)<L_d(k)+C_q\}.
$$

* **Exclusion.** Every eligible pair at a larger edge count satisfies $m_k(G)>m_k(R)$.
* **Attainment.** Some eligible pair at the maximizing integer satisfies $m_k(G)<m_k(R)$.
* **Least period.** The eventual periods of $N_d(k)-L_d(k)$ are precisely the nonnegative multiples of $d^2$ for odd $d$ and $4d^2$ for even $d$. This includes zero. The displayed generators are the least positive shifts.

The threshold for “sufficiently large” may depend on the degree. The formula uses attainable residue prices and does not tabulate them in closed form. It gives neither a general numerical onset nor a resolution of projective-plane existence. It makes no claim of priority.

## Reading and verification

| Start here | Purpose |
|---|---|
| [FullPeriod.lean](proof/FullPeriod.lean) | Both directions, strict reversal, least shift and the explicit all-degree theorem |
| [LocalBoth.lean](proof/LocalBoth.lean) and [PairBounds.lean](proof/PairBounds.lean) | Uniform comparison on actual graph pairs and both local estimates |
| [Supply.lean](proof/Supply.lean), [PinSeed.lean](proof/PinSeed.lean), [Cages.lean](proof/Cages.lean) | Defect construction and coprime padding at every sufficiently large multiple of the degree |
| [Signed.lean](proof/Signed.lean), [Uniform.lean](proof/Uniform.lean), [Normalise.lean](proof/Normalise.lean) | Cancellation, uniform inequalities and the count denominator |
| [Contract.lean](tools/Contract.lean) | Separate Lean statement check and an infinite family breaking a weak cutoff |
| [Printed types and axioms](audit/FullPeriod-types.txt) and [proof paths](audit/dependency-trace.json) | What was checked and which lemmas the final proof uses |
| [Replay record](docs/Verification.md) | Builds, full checker receipts, negative controls and finite tests |

The proof interpolates the two logarithmic derivatives in the original variable. Some auxiliary modules remain for comparison. See [related work and attribution](docs/Related-work.md). The dependency trace distinguishes the proof from auxiliary work.

## Replay locally

Run these commands from the universal directory on Linux. Python 3.11 or later and GNU sha256sum are sufficient for the finite tests and receipt checks. Use normal Python without optimization.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -uB tools/local.py check
```

The included export is enough for all six checkers. No Mathlib download is required for this route. Use the pinned Linux x86-64 toolchain. This runs the six positive checks and the four named negative controls on the top theorem.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
hash -r
python3 -uB tools/local.py replay
```

To inspect the proof paths and attack exclusion, attainment and their two estimates individually, run the following. Each mutation is tested with con-ron. The trace alone is available as the mode `trace`.

```bash
python3 -uB tools/local.py attack
```

For a fresh project build, use a local checkout with the nine dependency pins and compiled Mathlib dependencies. The following route also checks the independent formulation in Contract.lean, regenerates the full export, compares its digest, and runs both the positive checks and top-level controls.

```bash
python3 -uB tools/local.py source --cache ".."
```

The example assumes the repository root already has a populated Lake cache. A separate checkout with the same pins or a matching Mathlib checkout also works. The source route checks revisions, tracked edits and the 28 direct imports. If only the field instance for ZMod is missing, it builds that module in the local trial folder. For a cache missing other required dependencies, use the bundled replay. No network, remote job, or write to the cache is needed. The local verifier retains a fresh directory under `out/` on each run. Allow roughly 1 GiB of disk for each complete replay or source run, apart from existing dependencies. Use `compare` for a source build with export inspection only, or `build` to compile and check the statement without exporting. Use `source --only GraphInputs` with the cache argument to isolate the construction and graph lemmas.

These are machine checks of a shared formal statement. External mathematical review remains open. No claim of peer review or priority is made.
