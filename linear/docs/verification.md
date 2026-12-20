# Verification record

The project targets Lean 4.37.0-rc2, x86-64 Linux and lean4export format 3.1.0. The work was local. No GitHub job, remote service or human reviewer produced these receipts.

## What ran

1. Compared the 17 baseline Lean files with the earlier project snapshot. Reused the six-matching project's local Mathlib dependency cache after matching the Lean toolchain and all nine manifest pins. Reused the replay driver and the two counting programs listed in [instruments.json](../audit/instruments.json). The `copies` object pins the unchanged files. The proof modules and the Python tools in the archive suffice to inspect the changes.
2. Compiled the extension and exported the closure of [44 declarations](../tools/roots.txt) from `Price`. Extracted [the statements](../audit/statements.txt) and [axiom lists](../audit/axioms.txt). Each selected theorem reports exactly `propext`, `Classical.choice` and `Quot.sound`. The export inspector also rejects `sorryAx`, `Lean.ofReduceBool` and `Lean.ofReduceNat` anywhere in the exported names.
3. Created a clean project directory, compiled all 35 modules with `lean -R proof` against the matched cache and compared the axiom reports, statements and complete export byte for byte. There was a pre-existing unused-section-variable warning in `Split.lean`. The checked source path was the cached build. Mathlib and the Lean compiler themselves were not built from source. [Build log](../audit/build.txt) has its temporary directory label shortened.
4. Ran six local binaries on each of the two matching exports. Every run exited zero. [First replay](../audit/valid.json) and [rebuild replay](../audit/rebuilt.json) contain commands, checker digests, statuses, durations and output tails. A separate smoke test of `make replay` in the release directory also passed.
5. Changed only the proof field of one selected theorem to its type. Repeated this on fresh copies separately for the linear correction, rigidity and square comparison. The theorem type and its name remained intact. No checker accepted any damaged export. Four checkers identified the intended type mismatch in a separate unsilenced run on each pinned mutation. The two other processes aborted or panicked. The mutation controls test rejection of this particular corruption.

The uncompressed proof has 2,552,529 JSON records. Its SHA-256 digest is

```text
a22e9a03fbb19af9edfb3334d6a4525dfa5e3357bfadaf3939423f266c0d9a2e
```

This is a digest of the decompressed NDJSON. The gzip digest is in `SHA256SUMS`. The diagnostics are in [linear](../audit/diagnostic.txt), [rigidity](../audit/diagnostic-rigidity.txt) and [square weight](../audit/diagnostic-price.txt). Full command records are in [linear](../audit/negative.json), [rigidity](../audit/negative-rigidity.json) and [square weight](../audit/negative-price.json).

| Binary | First and rebuilt exports | Each damaged input |
|---|---|---|
| leanchecker | 0, 0 | 1, named type error |
| leanchecker-paranoid | 0, 0 | 1, named type error |
| lean4lean | 0, 0 | −6, abort |
| nanoda_bin | 0, 0 | 101, panic |
| con-leche | 0, 0 | 1, named type error |
| con-ron | 0, 0 | 1, named type error |

The two Lean checker modes are related. The six processes share an exporter and input. The evidence supports multiple checks of the same declarations. It leaves the mathematical translation, trusted implementation details, and claims of priority open to review. No nonzero exit caused by a crash is counted as a diagnostic pass.

## Reading the formal result

* `Graph.lean` defines a finite neighborhood map with a Boolean bipartition, symmetry and crossing. A matching is a finite set of two-element vertex sets with disjoint endpoints. The degree-sum definition of `size` equals `count 1` by `edge_count`.
* `lastFailure` is the supremum of the natural edge counts admitting a pair, with 0 adjoined. `maximum` supplies boundedness and attainment when nonzero for the relevant indices. `near_strict` proves strict examples within bounded distance for all large indices. There is no assumption that all smaller admissible sizes fail.
* `Pins` is an existential statement for the two underfilled active vertices on one side. It allows overlapping neighborhoods. `loops` sums oriented simple length-three paths with a closing edge. Each ordinary square has four starts and two directions. `exceptions` counts directed edges that fail the two neighborhood-equality tests in `BlockAt`. In a simple regular bipartite graph, passing those tests means the two neighborhoods form a complete component. The root statements use those exact local definitions. The conventional factor eight and the description via connected components are elementary translations in the note.
* `score` equals $2(d-1)^2(n-L)+8b(G)+2n(d-1)^2-8b(R)$. Consequently the `square_price` constant in Lean is scaled by $2(d-1)^2$ relative to Theorem 2 of the note. `quantitative` and `converse` give explicit inequalities in a smaller window of width $(k-2)/2$. Effective constants from the majorants are deliberately loose.
* The supplement's repair and log-ratio derivation, the sharpness argument for the square weight using exchanged blocks, and the 12-edge example are paper arguments. The Lean proof uses local recurrences, interpolated coefficients and its own construction. These routes share a baseline comparison and were developed in the same investigation.

## Exact, finite controls

| Script and recorded output | Check |
|---|---|
| [stress.py](../tests/stress.py) and [output](../audit/stress.txt) | Every labelled 4 by 4 board, two different polynomial algorithms, direct edge-subset counts on 4,096 boards. 114,379 nonempty board and cap combinations. The 1,344 minimum-positive-deficit cases with divisible size include 192 overlapping neighborhoods. Without divisibility, 2,480 minimum-deficit cases have opposite-side deficiencies. Also tests repeated blocks for $d=2,3,4$, overlapping neighborhoods and a second split. |
| [price.py](../tests/price.py) and [output](../audit/price.txt) | Each of 20 counts of total defects tested three ways. All 60 exact signs agreed with the preselected signs. Differences with the same defect can vary. Polynomials use a two-factor logarithmic-derivative recurrence, checked on small products against separate multiplication. |
| [endpoints.py](../tests/endpoints.py) and [output](../audit/endpoints.txt) | Path and even-cycle coefficient envelopes and a component census test the finite degree-two endpoints. A broken difference set is rejected. Exact signs for repeated degree-five blocks through $k=8192$. |
| [degree5.py](../tests/degree5.py) and [output](../audit/degree5.txt) | Optional larger check. Reconstruct the degree-five polynomials with the earlier occupied-column algorithm. Compare with grouped inclusion-exclusion, then repeat all eight signs with a full coefficient vector. |
| [entropy.py](../tests/entropy.py) and [output](../audit/entropy.txt) | Rational upper bounds on the expression in a prior lower bound. See [the literature review](prior-art.md). |

These are ordinary programs with assertions. The asymptotic theorems quantify over graphs directly. None uses an oracle for the sample values.

## Replay locally

Work in the directory containing this project's Makefile. Use Python 3.11+ with assertions enabled, GNU Make, Bash, gzip, cmp and sha256sum. Supply a trusted Lean installation matching `lean-toolchain` for the checker targets. No checker executable is bundled.

```bash
make check
CLEAN_SCRATCH=1 make replay
CLEAN_SCRATCH=1 make cached REPO=/absolute/path/to/the/other/checkout
```

`make check` checks all listed hashes, reconstructs each corrupted input and validates saved receipts, then computes the exact finite examples. It runs no proof checker. The temporary damaged export is approximately 130 MiB, one at a time. `make replay` runs the six binaries against the stored valid export. `make cached` builds the project from source using the specified cache, compares the fresh evidence and reruns all six binaries. Give it a checkout with built dependencies under `.lake/packages`. Set `OUT` for a different scratch directory and `TMPDIR` for Python temporaries. `CLEAN_SCRATCH=1` removes only the per-run scratch directory on success.

Additional local targets are

```bash
make degree5
make diagnostic
CLEAN_SCRATCH=1 make negative
```

The degree-five occupied-column test can use considerably more memory and time. `make diagnostic` checks the binary hashes and requires the four named type-error messages on each of the three precise damaged exports. `make negative` exercises all six on each, disabling core dumps. It expects nonzero exits and can trigger panics. Use an isolated environment for deliberately invalid inputs. The checksums protect against accidental change. They do not authenticate an untrusted source.

As an alternative to the cached build, `make source` invokes `lake build` and the project re-export. It may fetch dependencies and require substantial disk space. That optional Lake path was not used for this audit.
