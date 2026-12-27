Conduct a rigorous follow-up architecture, formal-verification, and controlled benchmark study closing the exact failure mode discovered in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401_hybrid_det_graph_layer/deliverable/` (read `FINDINGS.md` and `HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md` as prior context ONLY; do NOT modify any file there and do NOT cite local filesystem paths or internal shorthand in your deliverable).

## Exact Open Problem Discovered (Invert the Boundary!)
In the prior hybrid deterministic-graph study:
1. A certified split-stream graph layer achieved `1,024/1,024` on exact structure, matched dense byte-for-byte on pure noise (`867/1,024`), beat all five primary baselines on interleaved noisy-exact-noisy composition (`913/1,152`, `16/16` wins, Holm `p = 1/4,096`), and rejected `1,024/1,024` contradictory or incomplete decoy graphs with zero false fires.
2. **TWO sharp surprises broke strict dominance:**
   - **Surprise A (Architecture Placement):** Attaching the certified split highway onto a **SHA-256-frozen** statistical backbone (`Frozen upgrade`) outperformed the co-trained embedded layer across B, C, and D (`884` vs `867`, `923` vs `913`, `866` vs `854`), and a two-linear-rule + graph readout reached `958/1,152`.
   - **Surprise B (The Consistent-Decoy Cliff):** When an adversary injected a **mathematically valid, self-consistent, yet task-irrelevant graph**, the syntactic/cohomological consistency certificate fired `1,024/1,024` writes and crashed accuracy from `854` to **`523`**! *"The certificate cannot tell whether a valid graph matters."*

## Core Research Mandate: Validity x Relevance Dual-Gated Frozen Graph Highway
Design, formally analyze (`Init`-only Lean 4), and adversarially stress-test **two orthogonal gates** guarding a deterministic graph highway attached to a SHA-256-immutable pretrained statistical backbone:
- **Gate 1 — Exact Algebraic Validity (`Cert_Valid(G)`):** Proved deterministic cycle-consistency / reachability check (`H^1 = 0`, complete query path). Rejects 100% of contradictory or incomplete graphs.
- **Gate 2 — Structural & Calibrated Causal Relevance (`Gate_Rel(x, G)`):** Separates THREE progressively harder classes of consistent decoys:
  - **D1 — Contradictory / Incomplete Decoys** (caught by Validity alone);
  - **D2 — Disjoint-Component / Unbound Consistent Decoys** (graph is valid, but query variables/targets are structurally disconnected or lack certified causal binding);
  - **D3 — Homonymous / Entity-Overlapping Consistent Decoys** (the hardest adversarial test: the decoy graph is 100% mathematically valid AND binds the exact same query entity names, yet is statistically/contextually decoupled from the true generative label, e.g., background chatter / quoted hypothetical / counterfactual context!).

### Mandatory Formal Analysis (`Init`-Only Lean 4, ZERO Mathlib!)
Prove exact sharp theorems separating what CAN and CANNOT be solved by deterministic syntax vs statistical relevance:
1. **Impossibility of Validity-Only Decoy Rejection:** Prove formally that for any pure graph-validity predicate `Valid(G)` (depending only on graph structure/labels) and any task distribution containing a valid graph `G` with both relevant (`y = solve(G)`) and irrelevant (`y != solve(G)`) contexts, a Validity-only gate MUST err on every irrelevant context (exact lower bound on error!).
2. **Exact Structural-Binding Soundness:** Prove that adding a query-binding / component-reachability predicate `Bound(q, G)` eliminates 100% of D2 disjoint-component consistent decoys with zero false rejections on relevant instances.
3. **Exact Bayes / Neyman-Pearson Risk Decomposition for Dual Gate (`Valid ∧ Rel`):** Prove exact rational inequalities showing when a calibrated statistical relevance gate `p_rel(x, G) >= tau` (with false-positive rate $\alpha$ and false-negative rate $\beta$) strictly dominates BOTH Dense-only AND Validity-only across mixtures of relevant composition (`C`) and homonymous consistent decoys (`D3`), AND prove the exact threshold condition where it fails (when the context gives zero distinguishing signal between relevant and homonymous decoy — information-theoretic Bayes ceiling!).
4. **Frozen-Backbone Zero-Interference Identity:** Prove that whenever `Valid(G) = false` OR `Rel(x, G) = false`, the dual-gated frozen highway outputs the EXACT unperturbed frozen-backbone logits/prediction (zero drift, byte-identical!).

### Mandatory Preregistered 16-Seed Empirical Benchmark (5 Suites + Focused Primary Holm Family `<= 16` Comparisons!)
- **Write `PREREGISTRATION.json` + `PREREGISTRATION.sha256` FIRST before running any benchmark!**
- **16 paired seeds**, **strictly matched parameter budget** (exact parameter count verified in code) AND explicit equal-arithmetic + equal-total-work panels, plus **SHA-256 weight-immutability proof** for every frozen-backbone arm!
- **Arms (compare honestly — steelman every baseline!):**
  1. `Frozen dense backbone` (pure statistical control)
  2. `Validity-only frozen highway` (reproduces prior `923` on C and `~523` cliff on consistent decoys!)
  3. `Structural-binding + validity frozen highway` (`Valid ∧ Bound`)
  4. `Dual-gated frozen highway (Valid ∧ Bound ∧ Calibrated Relevance)` (our candidate — calibrated strictly on training/val split, NEVER leaking test labels!)
  5. `Learned soft-gating dense+graph fusion` (unstructured baseline control)
  6. `Oracle relevance upper bound` (`Valid ∧ TrueRelevance`, clearly labeled oracle ceiling — NOT a deployable arm!)
  7. `Co-trained end-to-end dual-gated split` (testing whether frozen-backbone superiority still holds under the dual gate!)
- **5 Test Suites (each 1,024 or 1,152 examples across 16 paired seeds):**
  - **Suite A:** Pure Exact Structure (exact graph evaluation)
  - **Suite B:** Pure Statistical Noise (zero-interference check `G1`)
  - **Suite C:** Interleaved Noisy-Exact-Noisy Composition (`G2`)
  - **Suite D1+D2:** Contradictory, Incomplete, AND Disjoint-Component Consistent Decoys (`G3a`)
  - **Suite D3:** **Homonymous Entity-Overlapping Consistent Decoys** (context-distinguishable vs context-indistinguishable sub-split so we empirically expose BOTH where the dual gate succeeds AND the exact Bayes ceiling where it MUST fail! `G3b`)
- **Focused Preregistered Primary Holm Family (`<= 16` tests total, two-sided exact paired seed sign test across 16 seeds, $\alpha = 0.05$):** So real 16/16 or 15/16 wins clear Holm cleanly (`16/32768 < 0.0005 << 0.05`)!
- **Adversarial Stress Suite (`stress.py` / `stress.json`):** Test distribution shift on the relevance threshold $\tau$ (shifted decoy prevalence `10%`, `50%`, `90%`) and label-noise / zero-signal homonymous decoys to report honest failure envelopes!

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/deliverable/`
- **Python Environment:** Use pure stdlib (`int`, `fractions.Fraction`, `math`) OR `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`) if NumPy is needed (CPU only, thread-capped `OMP_NUM_THREADS=4`). ZERO bare `assert` statements (`ast.Assert == 0` in all `.py` files)!
- **3-Mode Python Parity:** Verify `verify_exact_oracle.py` and `check_modes.py` exit 0 with empty stderr and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`, saving `oracle_replay.txt` and `mode_checks.json`.
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place in `deliverable/lean/` matching installed Lean toolchain (`leanprover/lean4:v4.37.1`).
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh`, AND explicit `#print axioms` covering EVERY named theorem (only `[propext, Classical.choice, Quot.sound]`). Save output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`, `pkill`, or `killall`!
- **NO `.html` files** (use clean CSV/JSON/Markdown tables so zero CodeQL DOM issues arise!).
- **External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=35` lines), and `deliverable/VALIDITY_RELEVANCE_DUAL_GATE_REPORT.md`.
  - Honest `N0`/`N1` accounting, explicit failure envelopes, ZERO internal IDs (`V6`..`V13`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/VALIDITY_RELEVANCE_DUAL_GATE_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:** Remove `.lake/`, `__pycache__/`, `.pyc`, generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`), and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes 100% OK.
