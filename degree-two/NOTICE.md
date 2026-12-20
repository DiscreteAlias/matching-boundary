# Provenance

This extension of [Matching Boundary](https://github.com/DiscreteAlias/matching-boundary) was prepared with AI assistance. Its 17 baseline Lean modules, cache adapter and replay driver match the accompanying [digest record](audit/instruments.json). The other 20 Lean modules are specific to this degree-two proof.

The regular and irregular extremal component graphs are closely related to theorems of Friedland, Krop and Markström. See [prior work](docs/prior-art.md). The supplied LaTeX file includes the figure, headers and navigation for the research note.

The finite controls adapt the column sieve, direct matching counts and coefficient recurrence in [the earlier tests](https://github.com/DiscreteAlias/matching-boundary/tree/main/linear/tests). The export inspector and type-error controls adapt existing work from [the linear correction](https://github.com/DiscreteAlias/matching-boundary/tree/main/linear), [One Switch Rigidity](https://github.com/DiscreteAlias/one-switch-rigidity) and [the MUB7 assay](https://github.com/DiscreteAlias/mub7-assay). No remote checker or runner is used. Consult [the verification record](docs/verification.md) for exact scope.

The proof export includes declarations from Lean, Mathlib and their dependencies. License texts are preserved under `third_party/`. The toolchain binaries, compiled dependency caches and writable scratch trees are excluded. No new license is assigned here.
