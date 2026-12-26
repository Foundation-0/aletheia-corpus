# Persistent products in Banach algebras

This repository audits the submitted Dales–Żelazko counterexample and proves a quantitative positive theorem for finite-codimensional division. It also gives a single binary sequence in the submitted algebra for which **every consecutive length-$k$ block** (in right-multiplier order) has squared Hilbert projection norm at least $2^{-k}$. The branch is an existence result. The executable selects and verifies paths in finite rational matrix models.

| Read | Question |
|---|---|
| [Paper](paper/persistent-products.pdf) · [LaTeX](paper/persistent-products.tex) | Why does the lower bound hold at all offsets? Why is the optimal division cost exactly √2? |
| [Word frequencies](paper/word-frequencies.pdf) · [LaTeX](paper/word-frequencies.tex) | How likely is a word with atypical pattern frequencies, in the worst state of a tower fiber? |
| [Referee findings](audit/DISPROOF.md) | Which step in the manuscript fails? What does the upstream Lean result actually prove? |
| [Claims and limits](CLAIMS.md) | Which results have kernel or paper proofs? |
| [Reproduction](REPLICATION.md) | How do I replay the two proof developments, regenerate a finite result or run the native program? |
| [Finite model design](experiments/finite-cases.md) · [hardening protocol](docs/HARDENING.md) | What does each of the 3,000 cases test? |
| [Code and evidence index](docs/INDEX.md) | Where is each part of the release? |

## Quick start

From the project root with Python 3.9+ and Rust/Cargo:

```sh
python scripts/check.py test
cargo run --locked --offline --manifest-path native/Cargo.toml -- native/examples/alternating.txt
```

The second command selects 32 symbols, checks all 528 nonempty intervals, and prints the path and exact rational gain as JSON. The theorem applies to infinite-dimensional algebras. The example is a reproducible check on the order of multiplication and the block estimates. See [input format](native/README.md).

The original disproof is the work of faddat and collaborators. This research snapshot credits the [original submission](https://github.com/lefttosolve2/open-math-agents/pull/227766) and earlier 0thernes notes. The paper has not been peer-reviewed or submitted to a journal.


## Graph example

On a positive matrix-unit family, the graph solver gives separate cycle witnesses for the best all-block threshold and for the joint spectral radius:

```sh
python experiments/graph_rates.py native/examples/unbalanced.txt
```

The two-cycle with weights 2 and 1/2 has joint radius 1. Its best all-block threshold is 1/2, because every infinite legal walk must take the smaller edge. An exact oracle checks all 343 three-vertex directed graph supports with at least one outgoing edge per vertex for the specified rational weight rule. See [case limits](CLAIMS.md), [license](LICENSE) and [90-item standard assessment](docs/STANDARD.md).

[Adaptive slicing supplement](paper/adaptive-slicing.md) gives a direct tensor proof of the all-block bound. It constructs a stationary cylinder law, allows history-dependent letter thresholds, and gives an entropy lower bound in terms of the coordinate joint radius.
