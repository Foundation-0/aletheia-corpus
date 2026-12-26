<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Limitations and Real-versus-Metaphor Boundaries (`LIMITATIONS.md`)

1. **Not Peer Reviewed:** This repository and white paper constitute an independent research preprint (`Alexander Stephen Donahue`, ORCID `0009-0006-8168-9648`). No external journal peer review has occurred.
2. **Unrestricted Finite $E_{677} \Rightarrow E_{255}$ Remains OPEN:** Track 5 resolves the left self-distributive specialization ($\mathrm{LD} + E_{677} \Rightarrow \mathrm{Idem} \wedge E_{255}$) with zero axioms and reduces the unrestricted finite conjecture to right-fixed-point existence (with CaDiCaL verifying UNSAT for $n \le 6$). It does **not** settle the unrestricted finite conjecture, and **$0 / 1{,}900$** grand Mega-Atlas problems are claimed as retired.
3. **Infinite-Shelf Boundary of Track 1 (`16 / 168,100` pairs):**
   - Our Lean 4 kernel resolves **100.000% (`168,100 / 168,100`)** of the *finite-shelf* chiral order-$\le 3$ implication matrix (`69,069` TRUE, `99,031` FALSE).
   - For *unrestricted* (finite or infinite) shelves, `168,084` pairs are kernel-resolved (`69,053` TRUE, `99,031` FALSE). Of the remaining `16` finite-true pairs:
     * `12` pairs ($\{E_{316}, E_{367}, E_{368}\} \times \{E_{310}, E_{313}, E_{317}, E_{320}\}$) are refuted in infinite shelves by Dehornoy (1998, *Comm. Algebra* **26**, 1967–1978), which is **cited from literature and NOT formalized inside Lean 4**.
     * `4` pairs ($\{E_{371}\} \times \{E_{310}, E_{313}, E_{317}, E_{320}\}$) remain genuinely **`OPEN_INFINITE`**.
4. **Minimality of Order-9 $M_{48,9}$:** The existence and validity of $M_{48,9}$ (`IsShelf ∧ E48 ∧ ¬E374`) are 100% kernel-verified in Lean 4; the *minimality* claim (no countermodel of order $n \le 8$) relies on our CaDiCaL SAT encodings (classical SAT solver, outside the Lean kernel).
5. **Exact Axiom Footprint:** Tracks 1 and 4 use strictly `[propext, Quot.sound]` (zero `Classical.choice`), and Track 3 uses strictly `[]` (**zero axioms**). Tracks 2 (`BadLaver`) and 5 (`reduction_finite_e677_to_e255`) use standard Lean 4 core axioms `[propext, Classical.choice, Quot.sound]` via `omega` modular arithmetic; zero `sorryAx`, zero `native_decide`, zero custom axioms appear anywhere in default targets.
6. **Windows `lean4lean` Header Note:** In the local Windows Lean 4.35.0 toolchain bundle, `lean4lean.exe` emits an upstream `.olean` header mismatch even on Lean's own `Std.olean`. Accordingly, our six independently passing kernels are `lean` (`lake build --wfail`), `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`.
7. **Real versus Metaphor (Classical Quantum Stack & Eshkol):**
   - `third_party/moonlab` (`stack/sd_moonlab.cjs`) is a **classical CPU WebAssembly state-vector simulator**. No quantum computer or quantum hardware is involved.
   - `third_party/qgtl` (`stack/sd_qgtl.c`) performs classical double-precision differential geometry.
   - `third_party/quantum_rng` (`stack/sd_qrng.c`) is a **deterministic 64-bit integer mixer** with physics-inspired constant names; it is NOT a source of quantum randomness and makes no cryptographic security claims.
   - `eshkol/sd_frontier.esk` is a Scheme/Eshkol companion script (no local `eshkol-run` binary was present on the build host; its S-expression syntax is checked statically, and no claim relies on it).
   - **Zero formal Lean theorems depend on any classical auxiliary module.**
