Seals the scientific pre-registration, architectural blueprint, compute roadmap, CI workflow, and Pure-`Init` Lean `4.36.0` structural core for `Moissanite-Labs/hone` prior to Scale-1/Scale-2 neural training runs.

### Contents
- `README.md` — Program thesis (the 2040 local-hardware lens), 14-pillar Layer-1 + Layer-2 summary, architecture diagram, and local verification guide.
- `docs/PREREGISTRATION.md` (`sha256: 9c006412158d58d0b05be96062cd007c85626c25ac2d5c96cd1e267e650d4c41`) — Complete pre-registration covering Layer-1 (`H1–H7`) and Layer-2 (`H8–H14`) falsifiable hypotheses, matched iso-parameter and iso-FLOP Transformer baselines, mechanism-specific null controls, pre-committed kill gates, braiding / destructive-interference checks, and `N0`/`N1`/`N2` prior-art attribution.
- `docs/ARCHITECTURE.md` — Exact operator equations and systems blueprint spanning decoupled addressable memory, $S^{d-1}$ gauge fixing and `0-bpw` linear-RoPE key-bias separation, adaptive contractive halting, continuous latent refinement buffers, unit-mean failure-boundary MDL weighting, C11 AVX2/NEON ternary/Voronoi SRAM kernels, Wishart-pullback ($g_a = J^\top J + aI$) orthogonal adapters, Woodbury rank-$r$ fast-weight compilation, multigrid V-cycle refinement, data-gauge quotient training, $O(d \log d)$ butterfly/Cayley/Householder orthogonal factors, delta-sparse propagation, alternating neuro-algebraic proximal splitting, and $O(1)$-memory implicit adjoints with proof-carrying operator patches.
- `docs/COMPUTE_ROADMAP.md` — Gate-driven progression from Scale-0 formal core through Scale-1 (`15M–30M`, `H1–H14` ablations), Scale-2 (`125M–350M` `Hone-0` + live CPU SRAM & energy telemetry), and Scale-3 open weights and C11 edge runtime.
- `lean/HoneCore/` + `.github/workflows/ci.yml` — Self-contained Pure-`Init` Lean `4.36.0` formal core (zero Mathlib, zero `sorry`, `-DwarningAsError=true`) with SHA-256-verified toolchain CI.

### Verification Summary
- **Lean `4.36.0` Build:** `LEAN_NUM_THREADS=1 lake build` passed in `0.64s` (`RC=0`, `-DwarningAsError=true`).
- **Axiom Audit (`VerifyAxioms.lean`):** `68 / 68` exported theorems across all five modules (`GaugeInvariance` `14`, `ContractiveRefinement` `11`, `WishartPullback` `9`, `SphericalQuantization` `9`, `Layer2Operators` `25`) depend on **literally `[]` axioms** (zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`).
- **Independent Kernel Replay:** `leanchecker --fresh HoneCore` passed with `RC=0`.
- **Epistemic Scope:** The Lean suite certifies exact algebraic and geometric invariants over $\mathbb{Z}$ and $\mathbb{N}$ (Scale-0). All neural scaling claims (`H1–H14`) remain pre-registered hypotheses awaiting Scale-1/Scale-2 execution.
