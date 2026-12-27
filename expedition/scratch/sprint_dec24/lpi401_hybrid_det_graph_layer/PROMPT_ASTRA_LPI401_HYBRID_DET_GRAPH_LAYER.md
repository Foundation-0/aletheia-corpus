Design, formally verify, implement, and rigorously falsification-test the **Embedded Deterministic Graph Layer inside a Probabilistic Sequence Model** (`Dual-Stream Split-Highway + Certificate-Gated Interleaved Composition`).

## Research Motivation & Prior Context (Read First — Do Not Modify!)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable/FINDINGS.md` and `GRAPH_INFERENCE_ARCHITECTURE_REPORT.md` as empirical context ONLY (do NOT copy internal IDs or local paths into your deliverable):
- Prior 3-paradigm findings showed:
  1. Pure probabilistic Byte/BPE Transformers solved statistical noisy mixing (`399/768`) but collapsed on deterministic structured tasks (`375–450/768`).
  2. Standalone graph solvers hit `768/768` on deterministic structured tasks but lost `-43` (`356/768`) on noisy statistical mixing.
  3. Naively attaching a frozen combined graph bridge hit `768/768` structured but lost `-24` (`375/768`) on noisy mixing, AND piping graph features through the frozen Transformer hidden state collapsed structured accuracy back to `395–436/768` (smearing discrete invariants!).
  4. Crucially, the prior benchmark had NO **interleaved noisy-exact-noisy** tasks requiring BOTH probabilistic disambiguation AND deterministic graph computation in the same forward pass, and only 8 seeds (making 4,140 Holm tests impossible to clear).

## Core Hypothesis to Steelman & Adversarially Test
**Hypothesis:** Giving a probabilistic sequence model an **embedded deterministic graph layer** — architected as a **split-stream orthogonal highway `[h_prob || h_graph]`** with:
1. **Probabilistic-to-Graph Extraction Interface** (continuous statistical representations resolve noisy/ambiguous/paraphrased inputs into typed discrete graph nodes/edges with calibrated confidence),
2. **Exact Deterministic Graph Layer** (quotient equivalence / union-find, signed-cycle holonomy, exact shortest-path/binding propagation, AND an **exact algebraic consistency/obstruction certificate** that detects contradictory or non-structured inputs!), and
3. **Certificate-Gated Orthogonal Read-Back** (writes exact discrete state cleanly into the downstream stream when the graph certificate holds and gate fires, while forcing gate $g \to 0$ when inputs are purely statistical or algebraically inconsistent — guaranteeing **zero statistical interference** AND **zero hidden-state smearing**!),
**strictly dominates** (a) Pure Probabilistic Transformer, (b) Standalone Deterministic Graph Solver, (c) Post-Hoc Parallel Additive Bridge (cannot feed disambiguated states into the graph or graph outputs into later probabilistic layers!), and (d) Un-Partitioned Hidden-State Injection across a **4-Suite Compositional Benchmark** at matched parameter and FLOP budgets!

## Mandatory 4-Suite Benchmark & Preregistered Kill Gates (16 PAIRED SEEDS!)
**CRITICAL STATISTICAL DESIGN LESSON:** Use **16 paired seeds** (so 16/16 unanimous signs give exact raw two-sided sign-test $p = 2/2^{16} = 1/32768$), AND preregister a **focused primary family of `<= 24` headline pairwise comparisons** (keeping exploratory/ablation comparisons cleanly separated as secondary!), so real effects CAN clear Holm-Bonferroni at $\alpha = 0.05$ (`24 / 32768 < 0.0008 << 0.05`!) while still enforcing strict multiplicity control!

Evaluate ALL matched arms (strictly matched parameter count + explicit FLOP/logical-work-unit Pareto accounting!) on **FOUR task suites** (at least 64 held-out cases per seed $\times$ 16 seeds = **1,024 held-out cases per suite!**):
1. **Suite A — Pure Deterministic Structure** (multi-hop arithmetic, signed-cycle holonomy, 2x/4x variable binding):
   - Pure probabilistic Transformer expected to fail; standalone graph solver & embedded graph layer expected near 100%.
2. **Suite B — Pure Statistical / Noisy Mixing** (purely distributional / noisy-feature classification with zero exact graph rule):
   - Standalone graph solver expected to fail; naive un-gated bridge expected to suffer interference penalty.
   - **Kill Gate G1 (Zero-Interference Gate):** Embedded Certificate-Gated Split-Stream Graph Layer MUST match the pure probabilistic Transformer on Suite B (no statistically significant degradation, and strictly beat naive un-gated bridge!).
3. **Suite C — Interleaved Compositional ("Noisy-to-Exact-to-Noisy" Sandwich — THE DECISIVE SYNERGY TEST!):**
   - Construct clean, reproducible, non-trivial tasks where solving a query strictly requires **ALL THREE stages in sequence**:
     - *Stage 1 (Probabilistic):* Surface cues / entity labels / edge signs are corrupted by continuous Gaussian/lexical noise or ambiguous paraphrasing that **no deterministic syntax parser alone can resolve**, requiring learned statistical disambiguation from training data!
     - *Stage 2 (Deterministic Graph):* The disambiguated edges/bindings must undergo exact multi-hop composition, signed-cycle holonomy, or transitive binding across variable depth ($k = 4 \to 12$ hops) where dense probabilistic attention fails!
     - *Stage 3 (Probabilistic Readout / Downstream Conditioning):* The exact graph result selects which statistical regime / noisy decision boundary applies to the final continuous readout!
   - **Kill Gate G2 (True Synergy Gate — MUST BEAT ALL THREE!):** On Suite C (16 paired seeds, primary Holm family $\alpha = 0.05$), the **Embedded Split-Stream Deterministic Graph Layer** MUST strictly beat:
     - (i) Pure Probabilistic Transformer (matched params),
     - (ii) Standalone Deterministic Graph Solver (matched compute), AND
     - (iii) **Post-Hoc Parallel Additive Bridge** (separate Transformer + separate Graph Solver combined only at logits!) — AND also beat (iv) **Un-Partitioned Hidden-State Injection** (mixing graph features directly into the dense hidden state)!
   - **Honesty Mandate:** If ANY baseline ties or beats the embedded graph layer on Suite C, REPORT IT BLUNTLY as `FAILED` / `PARTIAL` — never tweak tasks after seeing results to force a win! Lock preregistration (`PREREGISTRATION.json` + SHA-256) BEFORE running the benchmark!
4. **Suite D — Adversarial Decoy & Contradictory-Graph Stress Test (Out-of-Distribution Safety!):**
   - Queries containing syntactic decoys (look graph-like but carry contradictory edge constraints / frustrated odd cycles / non-closed partial syntax) mixed with valid statistical signals.
   - **Kill Gate G3 (Certificate-Gated Fallback Gate):** Compare un-certified graph layer (which blindly trusts corrupted graph outputs and hallucinates) vs **Certificate-Gated Graph Layer** (whose algebraic consistency certificate detects contradiction and forces $g = 0$ safe fallback to the probabilistic stream!). Measure exact false-fire rate, contradiction-rejection rate, and accuracy preservation!
5. **Ablations (Secondary Family, Explicitly Separated):**
   - Compare: (1) Dense Byte/RoPE Transformer, (2) Standalone Graph Solver, (3) Naive Un-Gated Parallel Bridge, (4) Post-Hoc Learned-Gate Parallel Bridge, (5) Embedded Graph Layer via Un-Partitioned Hidden State, (6) Embedded Split-Stream Graph Layer WITHOUT Consistency Certificate, (7) **Embedded Split-Stream Graph Layer WITH Consistency Certificate (Full Proposed Layer)**, AND (8) **Frozen-Base Upgrade Variant** (keeping pretrained probabilistic base weights byte-identical by SHA-256 across all 16 seeds while inserting the split-stream deterministic graph layer cleanly between Layer 1 and Layer 2!).

## Formal Lean 4 Proofs (`Init`-ONLY — ZERO Mathlib!)
Place a clean `Init`-only Lean 4 project in `deliverable/lean/` (toolchain `leanprover/lean4:v4.37.1`, ZERO Mathlib!) proving exact foundational theorems for hybrid deterministic-probabilistic architectures:
1. **Orthogonal Split-Stream Non-Interference Theorem:** Exact algebraic proof over exact integer/rational vectors that an orthogonal split-stream `[h_prob, h_graph]` with gate $g = 0$ preserves base probabilistic logits/loss identically, whereas nonzero un-gated cross-coupling strictly degrades pure-statistical variance/margin whenever the deterministic channel is orthogonal/uncorrelated with the statistical target.
2. **Interleaved Synergy Separation Theorem (Exact Algebraic Impossibility + Constructive Witness!):** Formalize a concrete finite noisy-exact-noisy composition $F(x, s) = \text{sign}(w^\top x) \oplus \text{holonomy}(G(s))$ (or exact two-stage composition where the graph's edge signs themselves depend on a continuous linear separator of $x$!) and prove formally in Lean 4 that:
   - No purely syntactic graph solver ignoring $x$ can exceed chance (exact counting/symmetry obstruction);
   - No purely linear/bounded-depth statistical separator on $(x, s)$ (in the formalized model class) can solve the exact parity/holonomy composition;
   - No **non-interactive post-hoc additive combination** $a \cdot f_1(x) + b \cdot f_2(s)$ can represent the coupled composition (exact rank/third-difference / XOR-non-separability obstruction!);
   - Whereas a **1-layer embedded composition `Prob -> DeterministicGraphLayer -> Readout`** solves 100% of instances exactly!
3. **Certificate-Gated Fallback Soundness Theorem:** Formalize the graph consistency certificate (no frustrated/contradictory constraint cycle) and prove that whenever an adversarial contradiction witness exists, the checker rejects and forces gate $g = 0$, guaranteeing bounded fallback error equal to the base probabilistic stream!
4. **Hidden-State Smearing Obstruction:** Formalize why projecting an exact discrete invariant through a rank-deficient / contracting dense linear+nonlinearity bottleneck loses exact separation on at least two distinct graph equivalence classes, whereas the split orthogonal highway preserves exact separation!
- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
- Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh <Module>` ONCE, and explicit `#print axioms` covering EVERY single named theorem (only standard axioms `[propext, Classical.choice, Quot.sound]` or axiom-free, zero `sorryAx`). Save output to `deliverable/lean_replay.txt`.
- **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!

## Exact Verification, 3-Mode Parity, & External Prose (`apros` Gate)
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401_hybrid_det_graph_layer/deliverable/`
- **Python Environment:** Pure Python 3 stdlib (preferred so `/usr/bin/python3 -I -B` works anywhere without external packages — OR if NumPy is used, document exact Python/NumPy versions and verify with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`!). **Pure stdlib is strongly preferred if CPU runtime stays fast (`<30s` total for 16 seeds)!**
- ZERO bare `assert` statements in ANY `*.py` file (verify with Python `ast` parse!).
- Verify all 3 modes exit 0, empty stderr, byte-identical stdout:
  1. `python3 -I -B verify_exact_oracle.py`
  2. `python3 -I -O -B verify_exact_oracle.py`
  3. `python3 -I -B -W error verify_exact_oracle.py`
- Save `PREREGISTRATION.json`, `results.json`, `pareto.csv`, `oracle_replay.txt`, `lean_replay.txt`.
- **External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md`, `FINDINGS.md`, and `HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md` inside `deliverable/`.
  - Honest `N0`/`N1` novelty accounting + explicit boundaries & any failed gates.
  - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in ANY file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:**
  - Clean out all `.lake/`, `__pycache__/`, `.pyc`, and temp files from `deliverable/`.
  - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
  - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with the 4-suite headline table, exact Holm-corrected $p$-values across the 16 paired seeds, Kill Gates G1–G3 verdicts, theorem count, and honest boundaries.
