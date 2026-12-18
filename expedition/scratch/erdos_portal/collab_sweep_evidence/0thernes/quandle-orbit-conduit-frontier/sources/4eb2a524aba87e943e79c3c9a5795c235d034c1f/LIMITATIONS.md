<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Limitations & Real-vs-Metaphor Boundaries

This repository strictly distinguishes **machine-checked mathematical theorems**, **exact finite enumerations**, **classical numerical simulations**, and **open engineering/mathematical frontiers**.

## 1. Mathematical Scope & Open Problems

- **Grand Mega-Atlas Disclosure:** This project retires **0 / 1,900** grand-atlas benchmark conjectures. Its proved algebraic contributions are specifically:
  1. Complete negative resolution of **Bonatto–Crans–Nasybullov–Whitney (2021) Question 5.25 Part 2** (`Q_d` in `tOS_2` with sharp reductivity `i = d - 1 → ∞`).
  2. Complete resolution of **Li–Nasybullov–Yan (2026) Conjecture 1** for **all trees of height ≤ 2**, plus minimal order-6 height-3 twins `(Q6A, Q6B)` and exhaustive verification through order `n ≤ 7`.
- **Open Problems Remaining:**
  - **BCNW Question 5.25 Part 1** (whether $k$-local reductivity bounds orbit-series depth $j$ in general) remains **OPEN**; we contribute a concrete 16-element $\mathrm{UT}_5(\mathbb{F}_2)$ witness achieving `(k=2, j=3, i=4)`.
  - **Li–Nasybullov–Yan Conjecture 1 for general height ≥ 3** remains **OPEN**; `lean/OrbitConduit/Reduction.lean` is explicitly labeled `REDUCTION_ONLY` (not a proof of the general conjecture).

## 2. Formal Verification Environment Note

- Six independent Lean 4.35.0 kernels verified `PalomarSolution` cleanly (`lean --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`).
- The local `lean4lean.exe` binary shipped in the local Lean 4.35.0 bundle currently fails on `Init/*.olean` with an incompatible `.olean` header error and is therefore excluded from the verified kernel count rather than misrepresented.
- `nanoda_bin` runs with `unpermitted_axiom_hard_error: false` because `leanexport` dumps the entire transitive `Init` library (including Lean's built-in `Init.Prelude.sorryAx` declaration); zero project theorems depend on `sorryAx`, enforced unconditionally by `lean/VerifyAxioms.lean` (`Gate 1`).

## 3. Physics, PDE, CAD & Hardware Boundaries (Real vs. Metaphor)

- **No physical prototype has been fabricated or VNA-measured yet.** The exported watertight STL files (`cad/qosc4_hypocycloid_conduit.stl` and `cad/qosc4_q4_braided_core.stl`) prove geometric manufacturability (0 open / 0 non-manifold edges), not laboratory insertion-loss or bend-radius measurements.
- **PDE grid resolution ceiling:** The safe-Rust 2D complex Helmholtz finite-difference solver (`rust/src/main.rs`) resolves skin depths cleanly up to `10 MHz` ($\delta \approx 20.9\,\mu\text{m} \ge h/2$); higher-frequency curves ($> 10\,\text{MHz}$) use continuum analytical thin-lamella slab equations rather than finite-difference grid values.
- **Honest secondary H1 observation:** In the pre-registered tolerance simulation (`scripts/run_prereg_benchmark.py`), ungraded radial spacing ($\pm 12\%$ baseline spread across the three concentric $Q_4$ orbits) yielded an average inductance-imbalance ratio of `0.91x`, demonstrating that conformal equal-inductance radial-width grading between orbits is a real fabrication requirement.
- **Strictly classical quantum-information simulations:** `stack/conduit_moonlab.cjs` (Moonlab WASM v1.2.1), `stack/conduit_qgtl.c` (QGTL), and `stack/conduit_qrng.c` (`quantum_rng`) execute ordinary classical double-precision / 64-bit integer arithmetic on a CPU. **No quantum computer and no hardware quantum entropy source are used.** "Quantum-inspired" constant names in `quantum_rng` are upstream identifiers only, confirmed by our pre-registered H3 null control ($p_{\mathrm{Holm}} = 0.1904$).
- **Peer review status:** This work is an independent **preprint (not peer reviewed)**.
