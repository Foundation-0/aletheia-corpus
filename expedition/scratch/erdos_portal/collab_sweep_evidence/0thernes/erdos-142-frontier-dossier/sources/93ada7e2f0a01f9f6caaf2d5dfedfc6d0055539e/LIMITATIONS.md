# Limitations, Threats to Validity & Real-vs-Metaphor Boundaries

The [prime threshold proof](lab/prime_thresholds/Grid.pdf) uses written reductions and exhaustive Python searches. Lean checks the stated components. The [curvature estimate](lab/local_curvature/Curvature.pdf) concerns sparse ranks. Neither gives a fixed-length asymptotic formula.

## 1. Grand Problem Status
- **Erdős Problem #142 remains OPEN.** Nothing in this repository proves an asymptotic formula for $r_k(N)$, narrows the asymptotic $k=3$ defect exponent window $[1/6, 1/2]$ (or $[1/12, 1/2]$ on refereed inputs alone), or retires any Erdős prize problem.
- **Not externally peer reviewed.** All preprints and dossiers are independent, AI-assisted research preprints under human direction and deterministic machine verification.

## 2. Verification Trust Boundaries & Threats to Validity
- **Lean 4.35.0 Kernel Scope (`132/132` theorems):** Machine checking proves internal logical validity from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; `51/132` free of `Classical.choice`). It does **not** eliminate specification risk if a formal definition disagrees with an informal mathematical convention—hence our explicit `FormalAudit.lean`, `PatchedGrammarRefutation.lean`, and statement-fidelity checks.
- **External Binary Certificates (`D=52..84`, `k=4 D=27..34`):** While the mathematical implication from a valid finite potential/checkpoint certificate to the asymptotic density bound is kernel-checked in Lean (`Cutoff52Plateau`, `Cutoff65Plateau`, `Cutoff69Plateau`, `Cutoff27Plateau`), the multi-billion-transition replay of the `.ap3`/`.ap3w`/`.ap4` binary files is performed by three independent compiled implementations (C++20/OpenMP/BMI2 ASM, zero-`unsafe` Rust `verify_dflow_cert.rs`, and Zig `ReleaseSafe` `verify_dflow_cert.zig`) rather than inside the Lean kernel itself.
- **External Unrefereed Literature:** Raghavan (2026, `arXiv:2603.27045v3`) and Elsholtz–Roth (2026, `arXiv:2611.40206v1`) are unrefereed preprints and are always explicitly labeled `paper-only` / `reported`.
- **Pre-Asymptotic Regime Warning:** Exact values $r_3(N)$ for $N \le 211$ (density $\approx 0.204$) and bounded-difference slopes $\beta_3(D)$ for $D \le 84$ sit far below the Behrend crossover $N \approx 5.56 \times 10^{15}$ and cannot be extrapolated to fit the asymptotic exponent.
- **Floating-Point & Physical Analogies (`numerical_approximation`):** All Lee–Yang root plots, DFT/Gowers spectra, 16-qubit Moonlab ED/QGTL/MBL simulations, SpinNN RBM training, compiled Eshkol AD gradients, and 480-trial Intel `RDSEED` RCT statistics use IEEE-754 float64 arithmetic and are strictly separated from exact integer/rational and Lean kernel proofs.

## 3. Real vs. Metaphor
- Terms such as *"spin-glass anatomy"*, *"Cantor crystal"*, *"renormalisation flow"*, and *"polytope blindness"* are **descriptive structural analogies** for precisely defined mathematical objects (the 3-AP independence polynomial $Z_N(z)$, base-3/base-4 periodic maximizers, the monotone sequence $\beta_k(D)$, and integrality gaps of $\mathrm{SA}_t / L_t$ relaxations). No physical claim about condensed-matter systems or quantum speedup is made; indeed, our pre-registered 480-trial `RDSEED` + Moonlab Born-rule RCT explicitly confirmed `NULL_HELD_NO_ENTROPY_ADVANTAGE`.
