# Verification record

19 December 2026. The archive is a standalone Lean project. All work recorded here ran locally. The earlier repository served as a source of tools, controls and pinned dependencies. The Lean comparison begins from the graph definitions in this project.

## What the theorem actually compares

A board has a finite vertex type, a set of neighbors at each vertex, symmetric incidence and a Boolean side that changes across an edge. This excludes both loops and parallel copies. The matching predicate requires that every member is an edge and that two members containing the same vertex are equal. Its cardinality counts unordered matchings. In `edge_count` the one-matching count is proved equal to half the degree sum.

The irregular condition is existential and requires **positive** degree. The regular graph and its competitor can have different vertex types. The sufficient bound quantifies over both graphs. The failure set in `Family.lean` quantifies over graph pairs and uses a weak inequality. The `maximum` theorem proves that the supremum with zero adjoined is a maximum for $k\ge3$. The $k=2$ case is handled directly by `two_exact` and `two_strict`.

The proof uses $Z(-t)$ and a positive series for twice the logarithmic derivative in the original variable. Its loss series $\ell$ is twice the pressure deficit divided by $t$. The interpolation is constructed by a formal recursion. Positivity of the required coefficients is proved before division or comparison. The two-square cases are expressed by open or closed three-edge paths. We never assume the path identities, the degree gap, a scalar tail estimate, the existence of a square-free graph or a limit as axioms.

## Builds, checks and negative control

- Toolchain `leanprover/lean4:v4.37.0-rc2` on x86-64 Linux. The package manifest has nine pinned upstream dependencies. All 136 digests of the six-matching working snapshot were checked. The original replay program is unchanged. The names, source hashes and checker digests are in [instruments.json](../audit/instruments.json).
- Lake built all 17 modules with the pinned local dependencies. Its [log](../audit/lake.txt) includes one unused section variable warning for `splitnone`. The explicit project build then used a fresh output directory and the same dependency cache. All statements, axiom reports and export bytes matched. The second route used the equivalent of `python3 -B check/cached.py ../one-switch-rigidity`. Both builds used the same compiler and shared dependency objects.
- `leanexport Boundary` with the [35 selected roots](../check/roots.txt) produced 2,195,731 JSON records in format 3.1.0, including name and expression records. This record count does not measure the number of theorems. The [inspector](../check/export.py) required exactly `propext`, `Classical.choice` and `Quot.sound` in the exported closure. It checked the expected roots and excluded `sorryAx` and the two reduction shortcuts. All 35 root reports name only those three standard axioms.
- The uncompressed export SHA-256 is `159c43d960c7afbf319d86f1521909e778bac826b0f3e30af6972fda1934873b`. The [first](../audit/valid.json) and [fresh-build](../audit/rebuilt.json) runs use the same binary hashes as the earlier six-matching audit. The same declarations are sent to all six. The two Lean modes share a kernel family.
- For the [negative control](../audit/negative.json), one theorem value was replaced by its type in a separate export. The [normal](../audit/leanchecker-explicit.txt) and [paranoid](../audit/leanchecker-paranoid-explicit.txt) Lean modes were also rerun without the silent flag to identify the rejected declaration. No original proof or saved valid export was changed.

| Binary | Valid, twice | Damaged `Boundary.Board.sharp_constant` |
|---|---|---|
| leanchecker | 0, 0 | 1, declaration type mismatch |
| leanchecker-paranoid | 0, 0 | 1, declaration type mismatch |
| lean4lean | 0, 0 | −6, abort during a panic about an invalid environment extension |
| nanoda_bin | 0, 0 | 101, panic on a definitional equality assertion |
| con-leche | 0, 0 | 1, theorem type mismatch |
| con-ron | 0, 0 | 1, theorem type mismatch |

The two panics count as nonacceptance only. Four binaries gave clean type errors. The test diagnoses one corruption. No blind review, independent human proof, toolchain soundness audit or guarantee about every possible corruption is implied. Replaying the export cannot check whether a human description captures the intended mathematical problem. The statements and graph encoding are supplied for that purpose.

## Independent finite checks

1. [attack.py](../tests/attack.py) uses inclusion–exclusion over subsets of columns. For each subset $S$, the elementary symmetric function of the available row counts allows collisions. Summing with weight $(-1)^{j-|S|}\binom{m-|S|}{j-|S|}$ cancels every size-$j$ row choice using fewer than $j$ of the $m$ columns. All 4,096 labelled $3\times4$ boards were compared with direct edge subsets and the older occupied-column routine. The pressure bound was checked through loss index 12. Tests cover a halved square budget, a mistaken isolated-vertex condition, and deletion of one degree cap.
2. The ternary reflection graphs and splits were checked at caps two through six. For a separate large test, cyclic shifts modulo 3, 7 and 13 give small square-free blocks at caps two, three and four. The shifts are respectively $\{0,1\}$, $\{0,1,3\}$ and $\{0,1,3,9\}$. One vertex is split in one block. The regular competitor is a union of complete bipartite blocks. For a component polynomial $P$ the coefficients of $F=P^m$ are computed by $PF'=mP'F$ with exact integer divisions. The component counts were checked against the earlier repository and repeated polynomial multiplication. The [six comparisons](../audit/attack-repo.txt) at $k=1280,2048$ all have strict opposite signs at the two tested ends. The adjacent pairs use bisection while retaining opposite signs. They establish neither monotonicity nor a global threshold.
3. A trial assumption that the quadratic prediction rounded up to a common block would always give the same sign failed at cap three. The final test records both signs. At cap two the irregular count is still smaller there, while at caps three and four it is larger for the tested pairs. The small [20-edge example](../tests/cutoff.py) checks the failure of a bare quadratic cutoff by direct subsets.
4. [replay.py](../tests/replay.py) reruns the earlier path-identity checks through degree six, including a removed-closure mutation, 4,096 small boards and 120 seeded boards. It also checks component methods at cap two. [repo_controls.py](../tests/repo_controls.py) reuses the earlier repository's path and cycle enumerator and occupied-column routine. Its checks include 28,947 types on 32 edges and five interpolation points in each of seven cap cases. These are regression tests. The special proposed $k=7$ bound $n\ge32d$ from prior exploratory work is outside this formalization. The general sufficient bound at $k=7$ is $165d-5$.
5. [entropy.py](../tests/entropy.py) checks two numerical comparisons with a published lower bound using exact fractions. See the [prior-art review](prior-art.md).

## Reproduction and storage

`make check` verifies SHA-256 digests, reads the compressed proof, reconstructs the negative digest in a temporary directory, checks the saved reports and reruns the standalone finite tests. It needs roughly 120 MiB of temporary space for the damaged export. `make replay` runs fresh checker processes on the recorded valid proof. `make negative` creates a second temporary file for the damaged proof. It requires about 225 MiB plus overhead. `CLEAN_SCRATCH=1` cleans the newly created run directory after a successful proof run. `OUT` chooses its parent. `TMPDIR` controls system temporary files. Use a local directory with ample free space.

The dependency-cache route does not modify the previous checkout. It checks manifest pins rather than proving the provenance of prebuilt objects. The byte comparison with the export and subsequent replays are separate checks. Older caches might lack calculus, power series, or modular arithmetic objects. If a suitable Mathlib cache is unavailable, normal Lake setup can use substantial space and network access. In a fresh unpacked project, after installing the pinned toolchain and obtaining the pinned packages with a standard Lake setup, use `lake exe cache get` if appropriate, then `make source`. This alternative uses `lake build` followed by a fresh project compile in the Lake environment. The audited builds used the local cache. No clean internet download was tested.

Expected outputs are under `audit/`. Raw checker output can vary in timing, parallel order and addresses. Validate theorem identities, tool hashes, export digest, statuses and the nature of any failure. A nonzero exit by itself does not establish a clean rejection.
