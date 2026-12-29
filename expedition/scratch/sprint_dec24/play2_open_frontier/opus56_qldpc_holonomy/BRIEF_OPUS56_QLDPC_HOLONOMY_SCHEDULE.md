# Frontier Pure-Math & Quantum-Physics Strike: Holonomy Obstructions & Universal Lifting of CSS qLDPC Syndrome-Extraction Schedules (`Init`-Only Lean 4.37.1)

## Domain & Scope (`H4`-Clean: 100% Pure Quantum Error Correction / Algebraic Combinatorics / Lean)
This is a pure mathematical physics & formal-verification research strike in fault-tolerant quantum error correction (CSS qLDPC syndrome-extraction scheduling). Zero ML/LLM/RL/quantization content.

## Origin & Exact Mathematical Question (Exact-Operator Separation from Graph Covering Pullback)
In our just-proved `OreStrong` library (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/deliverable/OreStrong/Cover.lean`), we proved that **distance-2 strong edge-colorings pull back unconditionally** along any graph covering map $f: G \to H$ (`strong_coloring_pullback`), because distance-2 edge conflict is purely fiber-local.

Now ask the sharp physical question for **fault-tolerant CSS qLDPC codes** (bivariate bicycle codes, lifted-product codes, QC-LDPC protograph lifts):
A CSS code is a pair of bipartite Tanner graphs $(H_X, H_Z)$ sharing a data-qubit vertex set $Q$ such that $H_X H_Z^\top = 0 \pmod 2$. A **syndrome-extraction CNOT schedule** of depth $T$ assigns a round $\tau(e) \in \{1, \dots, T\}$ to every Tanner edge $e \in E(T_X) \cup E(T_Z)$ such that:
1. **No qubit collision (proper edge coloring on $T_X \cup T_Z$):** no data qubit or ancilla participates in two CNOTs in the same round.
2. **Circuit commutation (Delfosse–Reichardt / Bravyi et al. condition):** for every X-check $x$ and Z-check $z$, the number of shared data qubits $q \in N_X(x) \cap N_Z(z)$ where the X-CNOT precedes the Z-CNOT ($\tau(x,q) < \tau(z,q)$) is **EVEN** (equivalently, the scheduled CNOT circuit leaves the stabilizer group intact without cross-type Pauli propagation errors between X and Z ancillas).
3. **(Optional stronger layer) Crosstalk-free (distance-2 strong coloring):** no two CNOTs in the same round act on qubits linked by another active CNOT edge (prevents adjacent-qubit ZZ crosstalk).

### The Core Structural Discovery to Investigate, Sharpen, and Prove
When we form a **$G$-voltage covering lift** (protograph / QC-LDPC / lifted-product / bivariate bicycle lift) of a base CSS protograph $(H_X, H_Z)$:
- **Local constraints** (proper edge coloring AND distance-2 crosstalk-free scheduling) lift **unconditionally** along any covering map!
- **Non-local commutation DOES NOT ALWAYS LIFT!** Why? Because the base overlap $N_X(x) \cap N_Z(z)$ splits in the cover into fibers indexed by **path holonomy / monodromy** $g \in G$ around the 2-step path $x \to q \to z$. Even if the total count of X-before-Z edges in $N_X(x) \cap N_Z(z)$ is even (so the base schedule commutes!), an individual monodromy fiber $\{q : \text{hol}(x,q,z) = g\}$ can have **ODD** X-before-Z count, causing the lifted CNOT circuit to **FAIL TO COMMUTE** (injecting correlated ancilla errors into the syndrome)!

## Required Research & Proof Program
### Phase 1: Honest Prior-Art & Mathematical Exploration (CPU-only Python + Exact Algebra)
1. Explicitly separate what is standard prior art (`N0` — e.g., Bravyi et al. Nature 2024 bivariate-bicycle depth-7 circuits, Tremblay–Delfosse–Beverland 2022 edge-colored CSS circuits, Gehér et al. 2024, Delfosse–Beverland 2021) from what is genuinely sharpened or newly formalized (`N1`/`N2`). Never overclaim!
2. Work out the exact algebra of **voltage-labeled CSS protographs** (both Abelian $G$ like bivariate bicycle / generalized bicycle / QC-LDPC AND non-Abelian $G$ like lifted-product / Tanner-group codes) and test concrete finite examples in Python (`work/`):
   - **Theorem A (Exact Holonomy Characterization of Lifted Commutation):** For a $G$-voltage lift $(\tilde{H}_X, \tilde{H}_Z)$ of a base protograph $(H_X, H_Z)$ (allowing parallel edges / monomial matrices $A = \sum g_i, B = \sum h_j$), prove the exact necessary and sufficient condition on a lifted schedule $\tilde{\tau} = \tau \circ \pi$ to preserve CSS commutation: **for every base pair $(x,z)$ and every monodromy $g \in G$, both (i) the lifted CSS orthogonality condition ($|\{q : \text{hol}(x,q,z) = g\}|$ is even) AND (ii) the monodromy-fiber commutation parity ($|\{q : \text{hol}(x,q,z) = g \land \tau(x,q) < \tau(z,q)\}|$ is even) hold!**
   - **Theorem B (Minimal Holonomy Obstruction Counterexample):** Construct and formally prove the **smallest possible** explicit CSS protograph + base schedule $\tau$ + $\mathbb{Z}_2$-voltage lift where:
     - the base CSS code satisfies $H_X H_Z^\top = 0 \pmod 2$,
     - the lifted code ALSO satisfies $\tilde{H}_X \tilde{H}_Z^\top = 0 \pmod 2$ (genuinely valid quantum CSS code!),
     - the base schedule $\tau$ is a valid proper, commutation-preserving CNOT circuit,
     - **YET the pulled-back schedule $\tau \circ \pi$ FAILS circuit commutation on the 2-fold cover!** (Proving that CSS orthogonality of the lift + commutation of the base does NOT imply commutation of the lifted schedule!)
   - **Theorem C (Abelian Monomial / Bivariate-Bicycle Universal Commutation Criterion — Exact Depth-Independent Lifting!):** Prove the exact sufficient condition (and check necessity!) under which a base schedule on a bivariate-bicycle / Abelian lifted-product protograph (`A(x,y), B(x,y)` with $A B = B A$ via exact pairing of term products $a_i b_j = b_j a_i$) lifts **simultaneously to EVERY Abelian group $G$ and EVERY choice of commuting generators $(x,y)$** at constant circuit depth $T$ independent of code size $n = 2|G|$! (Verify specifically whether depth-minimal schedules like Bravyi et al.'s `w=6` depth-7 or `w=6` depth-6/8 schedules satisfy this exact pairing invariant, and prove an exact lower bound showing **when** non-paired schedules suffer a forced depth penalty `ΔT ≥ 1` under lifting!)
   - **Theorem D (Exact Depth-Penalty / Crosstalk-Free Separation — Discover Something Genuinely Sharp!):** Investigate via exact small-instance enumeration / SAT in Python (`work/`) whether there exists a **forced holonomy depth gap**: a valid CSS voltage protograph where the base code admits a depth-$T$ commuting schedule, EVERY lift preserves maximum vertex degree $\Delta = T$, **YET NO lifted-from-base (equivariant) depth-$T$ schedule commutes on the cover** — forcing either equivariant depth $\ge T + 1$ OR symmetry-breaking (non-equivariant) schedules! If true, prove BOTH the minimal explicit witness AND the general obstruction lemma in Lean! (If false or if a sharper invariant governs it, report the exact truth and prove the sharpened theorem!)
   - **Theorem E (Unconditional Local vs Obstructed Non-Local Dichotomy):** Prove cleanly in Lean that BOTH proper-coloring (collision-free) AND strong distance-2 coloring (crosstalk-free) pull back unconditionally under any voltage cover, sharply contrasting with Theorem B's commutation holonomy obstruction!

### Phase 2: `Init`-Only Lean 4.37.1 Formalization (`"packages": []`, Zero `Classical.choice`)
Build a completely self-contained, rock-solid `Init`-only Lean 4.37.1 library `QldpcHolonomy` under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/`
- **Strict Toolchain & Axiom Hygiene:**
  - Lean `4.37.1`, `lake-manifest.json` with `"packages": []` (ZERO Mathlib, ZERO external dependencies).
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, or `Classical.choice`.
  - Include `AxiomAudit.lean` printing `#print axioms` on EVERY main theorem and asserting axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$.
  - Prove ALL main theorems (Theorems A, B, C, D, E — universal over arbitrary finite groups/voltage tables where applicable, NOT just hardcoded ground instances!).
- **Verification (host-guarded, Lean pool):**
  Wrap `lake build --wfail`, `lake env lean AxiomAudit.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcHolonomy` with:
  ```bash
  python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- <cmd>
  ```
  (If RC=2 due to transient GPU/Lean contention, wait 30s and retry calmly.)
  Verify BOTH inside `deliverable/` AND in a clean isolated copy (delete `.lake/` from `deliverable/` and delete the isolated copy before sealing `SHA256SUMS`!).
- **Docs & Hygiene:**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write a crisp, Law-4-honest `deliverable/README.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (`0/0`), with zero `[REDACTED_SECRET:unix_home_path]` paths or internal IDs.
  - Seal `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` is 100% OK.
  - Do NOT push or open any PR/issue yet (blinded cross-family audit runs first!).
- **Report:** Write a concise, evidence-backed summary (<= 55 lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/OPUS56_QLDPC_HOLONOMY_REPORT.md`
  Include exact theorem signatures, axiom count/list, whether the forced holonomy depth gap (Theorem D) holds with its exact minimal witness, prior-art honesty (`N0`/`N1`/`N2`), `lake build` + `leanchecker --fresh` receipts, and `SHA256SUMS` + `apros 0/0` status.
