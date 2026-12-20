# Source notes

The project contains a new Lean formalization of a comparison across degree classes, with a formal lower construction. It was prepared with AI assistance. No new license is assigned here.

The replay driver, earlier counting controls and export audit pattern come from the existing [one-switch-rigidity project](https://github.com/DiscreteAlias/one-switch-rigidity) and its predecessor, the [MUB7 assay](https://github.com/DiscreteAlias/mub7-assay). The driver is preserved. The export inspector selects a different set of roots and a different theorem to damage. The local test suite includes the original finite probes and new independent arithmetic tests. The earlier project's code and mathlib package trees are not bundled as dependencies.

The theorem export includes declarations from Lean, Mathlib and transitive dependencies. The toolchain, dependency revisions and recorded binary hashes pin the environment. No executable checker binaries are distributed. Corresponding third-party license texts are retained in `third_party/`.

See [the literature review](docs/prior-art.md) for attribution of the mathematical methods and [the audit](docs/verification.md) for the scope of machine checking. The PDF has running headers and navigation added after typesetting the included LaTeX body.
