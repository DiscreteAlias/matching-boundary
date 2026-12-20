# Verification record

20 December 2026. Local verification only. No remote run, build service or third-party referee was used.

## The theorem that was checked

The original [Board](../proof/Graph.lean) has a Boolean side function and symmetric neighbor sets. Opposite sides exclude loops. Finsets exclude duplicate edges. A matching is a finite set of two-element vertex sets whose distinct members do not share a vertex. Its cardinality fixes the matching size. The tests never replace unordered matchings by ordered tuples.

[Board.Fails and Board.StrictPair](../proof/Family.lean) quantify over two separate finite vertex types and use the same number of edges. The degree cap applies on both sides. [Under](../proof/Separation.lean) requires a vertex of positive degree strictly below the cap. [Board.lastFailure](../proof/Threshold.lean) is the supremum in the naturals of the failing edge counts with zero adjoined. The lower and upper parts of `Two.board_last` exclude any appeal to the default value of a supremum of an unbounded set. The boundary formula starts at $k=2$.

1. [Peel](../proof/Peel.lean) and [Breakdown](../proof/Breakdown.lean) use the original matching recurrence to factor a graph into paths and even cycles at the level of the generating function. They allow multiple paths and isolates. The proof accounts for the two endpoints created by opening a regular component.
2. [Glue](../proof/Glue.lean) and [Pieces](../proof/Pieces.lean) construct actual boards for lists of components. [Clock](../proof/Clock.lean) checks sizes by the linear coefficient and recovers the whole matching sequence. `Two.interpretation` proves both directions for the graph failure predicate.
3. [Transfer](../proof/Transfer.lean), [Kernel](../proof/Kernel.lean) and [Match](../proof/Match.lean) implement the change of variable in formal power series over the reals. There is no summability assumption. All signs are exact. The singular endpoint $n=2k$ is a separate branch.
4. [Round](../proof/Round.lean), [Finite](../proof/Finite.lean) and [Period](../proof/Period.lean) cover the unbounded regions, the small cases and the error. [Strict](../proof/Strict.lean) proves an actual strict win at the boundary for each $k\ge6$ and excludes every strict win for $2\le k\le5$.
5. [Two.graphClock](../proof/Clock.lean) uses integer subtraction after multiplying the residual by four. It quantifies over **every** positive period and every proposed starting index. It is stated for natural starting indices, a slightly stronger formulation than the version restricted to $t\ge2$.

## Build and export

- I compared 17 baseline modules, the replay driver and cache adapter with the public [linear project manifest](https://github.com/DiscreteAlias/matching-boundary/blob/main/linear/SHA256SUMS). Those 19 files matched by SHA-256. [The instrument record](../audit/instruments.json) also identifies the two baseline test sources used for the cross-checks. Its `reference_tests` section refers to the upstream versions. This directory's `tests/attack.py` is an adaptation.
- The first build compiled the modules locally during development. I exported the 27 theorem names in [roots.txt](../tools/roots.txt) from the final module `Strict` with `leanexport` 3.1.0. Lean 4.37.0-rc2 was used for both builds. The Lean toolchain and nine Lake dependency revisions are pinned. They and the checker binaries were provisioned locally.
- I ran `make cached` using an existing local package cache with matching manifest and toolchain. Only dependency library directories were added by the adapter. Every one of the 37 project modules was built into a fresh directory. Both [statements](../audit/statements.txt) and [axiom lists](../audit/axioms.txt) matched byte for byte, as did the uncompressed export. The [build excerpt](../audit/build.txt) omits the temporary path. A baseline unused-section-variable warning in `Split.lean` remains. Neither Mathlib nor the compiler was rebuilt from source. The separate Lake environment target is provided but was not used for this audit.
- The export has 2,180,872 records and 111,653,812 uncompressed bytes. Its uncompressed SHA-256 is `83c7fec24fa7cf20c8bdbdc444dde22c3fc8ab4565d6386b35f02665f679df24`. The [inspector](../tools/export.py) checks metadata, selected theorem names, axioms and the absence of `sorryAx` and native reduction escape constants. Only `propext`, `Classical.choice` and `Quot.sound` were reported, both by Lean and in the export.
- The generated files `Top0`, `Top1`, `Low`, `Touch` and `Finite` were regenerated in scratch and compared byte for byte. [makecert.py](../tools/makecert.py) uses SymPy 1.14.0 to produce candidate identities. [small.py](../tools/small.py) emits a finite case split. The Lean proof verifies these outputs with tactics including `ring`, `positivity`, `norm_num` and `omega`. No generator, numerical computation or saved test result is trusted as a theorem.

## Checker runs and adversarial tests

The uncompressed export from each build was passed to `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. All twelve runs returned zero. See [first run](../audit/valid.json) and [fresh build](../audit/rebuilt.json) for command lines, checker hashes, times, statuses and output tails. Declaration counts differ between tools due to export conventions. The con checkers' messages about the ordering of two pinned natural-number operations are recorded in the receipts.

For each control, the inspector wrote a fresh copy of the valid export, preserving the target theorem's name and type but replacing its proof value by its type. It required exactly one modified theorem and compared the resulting file with its recorded digest. The four diagnostic checkers were `leanchecker`, `leanchecker-paranoid`, `con-leche` and `con-ron`. They had to return status 1 and identify a type mismatch at the specified theorem. A crash would fail this test. The other two checkers were used only for valid inputs in this audit.

| Damaged theorem | Purpose | Observed result |
|---|---|---|
| `Two.graph_formula` | Last edge count | [4 named rejections](../audit/negative.txt) |
| `Two.graphClock` | Period and onset | [4 named rejections](../audit/negative-clock.txt) |
| `Two.interpretation` | Graph and list equivalence | [4 named rejections](../audit/negative-bridge.txt) |
| `Two.strictThreshold` | Strict win convention | [4 named rejections](../audit/negative-strict.txt) |

This is reproducibility and cross-checking with several implementations. The binaries share some provenance. It is not six independent discoveries or an independent human assessment of the theorem's meaning.

## Independent mathematical checks

- I ran the previous project's [cap_two procedure](https://github.com/DiscreteAlias/matching-boundary/blob/main/linear/tests/endpoints.py) directly. Its [output](../audit/legacy.txt) matched the nine degree-two lines of the prior saved record, including last indices 16, 20 and 28 at $k=7,8,9$.
- [Ordinary counting](../tests/attack.py) scans all 65,536 labelled $4\times4$ boards. For all 7,343 that pass the degree cap, it compares literal edge subsets, a column inclusion–exclusion sieve and component polynomials. There are 4,368 with multiple nontrivial paths and 4,757 with isolates. A separate enumeration visits every one of 133,380 nonempty component multisets through 32 edges up to the length-list convention. The tests compare extremal counts at even sizes 6 through 32 for $2\le k\le10$ and also check the size-four endpoint. See [exact counts](../audit/attack.txt).
- A coefficient recurrence for a power of $1+4x+2x^2$ and binomial cycle counts check 4,084 specific pairs at $N_2(k)+j$ for $4\le k\le1024$, $j=0,2,4,6$. The recurrence was also checked against a direct multinomial sum through $k=70$. These are checks of witnesses and their neighbors. The universal upper bound comes from the Lean proof. Relative margins at the rounded midpoints were bounded by exact integer division. With $G$ as denominator they lie in $[-955,-954)$ parts per billion for $k=37$ and $[201,202)$ for $k=40$.
- [Independent sign checks](../tests/certificates.py) reproduce the two unbounded upper regions, eight lower regions, twelve small upper tails, 13 local exclusions and all finite witnesses. The Lean certificates use ordinary powers. This second calculation evaluates the defining polynomials over rational numbers, then takes forward differences in each variable. The displayed products have degree at most 16 in each variable. Newton's expansion in binomial coefficients has a positive constant and no negative terms. It certifies each sign on nonnegative integer inputs. The extra differences beyond degree 16 vanish. See [sign record](../audit/certificates.txt).

## Replay choices

`make check` validates the release manifest, export and receipts and reruns the exact Python tests with assertions on. `make replay` and `make cached REPO=...` execute the checkers after verifying their Linux binary hashes. `make diagnostic` exercises all four fixed mutations. The diagnostic path uses the system temporary directory. For a disk-constrained machine, redirect `TMPDIR` to an existing scratch directory with space for an uncompressed export. The cached build used about 155 MiB of project scratch here in addition to the preexisting dependencies and toolchain.

The SHA-256 manifest detects changes relative to the supplied file list. It is not a signed provenance guarantee. The archive contains no credential, hosted action, executable checker or dependency cache.
