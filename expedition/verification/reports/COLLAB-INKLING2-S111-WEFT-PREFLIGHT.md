# COLLAB-INKLING2-S111-WEFT-PREFLIGHT — Unseen-Schema Hypernetwork, Nullspace Saturation, & `CS-21` Accounting Red-Team (`PREREG-S111` "Weft-Geosphere")

- **Report ID:** `COLLAB-INKLING2-S111-WEFT-PREFLIGHT`
- **Date:** 2026-11-25
- **External Collaborator Provenance:** Thinking Machines Inkling-2-Mini (`thinkingmachines/inkling-2-mini`, default model via CommandCode CLI `commandcode 1.93.3`, `-t --permission-mode plan --no-session --skip-onboarding`, strict single-file read-only clean-room audit, zero-model-pollution prompt per `SOP-11`)
- **Target Audited:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md` (`SHA-256: 6174c5fbcf0e800a40822b1406931eaefaa335b976ea26bb0362d7af70f65747`)
- **Verdict:** **`AMEND_BEFORE_GPU`** (17 numbered amendments `A–Q` + 9 `< 5 min` CPU/small-GPU sanity gates)

---

# Pre-Flight Red-Team Report — `PREREG-S111` (`PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md`)

Scope: this is a self-contained audit against the file's own claims, no external research. Citations are `file:line`.

---

## 1. Unseen-Schema Hypernetwork Generalization — `G_ψ`

**The headline claim (line 49):** `G_ψ` is trained **only** on T1–T4 trajectory adaptation + synthetic schema perturbations, and evaluated strictly zero-shot on **T5–T7**. Three gaps make this unproven.

### 1.1 Synthetic schema perturbations are load-bearing and unspecified
Line 49 says "plus synthetic schema perturbations" — nothing defines the perturbation operator. The report cannot be sealed without it:

- If perturbations are **surface-level** (renaming tools, reordering schemas, rephrasing descriptions), then the `T1–T4` training distribution contains the *same semantic shape* (same tool families: calc, routing, AST repair, extraction). `T5–T7` may be *instances* of the same families. `G_ψ` then generalizes to the schema **surface** but never sees novel *families* — the "unseen" claim is cosmetic.
- If perturbations are **semantic** (new tool families, novel argument types, different harness interfaces), then "T1–T4 plus perturbations" is not the training distribution the pass gate quantifies. The pass gate (line 55) compares `Gated-Weft-Smith` to `Online-SGD-LoRA` on T5–T7, but does not score `Gated-Weft-Smith` against a *sealed schema-family holdout*.

**Leakage vector:** if T5–T7 are drawn from the same `T1–T4` tool-family taxonomy (the only way "synthetic perturbations" can be meaningful for T5–T7 to be "unseen"), then any low-rank adapter/key learned from T1–T4 carries over almost perfectly. The pass gate then passes on a *surface* generalization that is not the architectural bet the protocol pitches.

### 1.2 The schema encoder is undefined and almost certainly trained on T1–T4
Line 8 (sole output = bounded structured adapter patch) and line 24 (`G_ψ` takes `trace, tool_err, W_plate`) never specify how the **schema** enters `G_ψ`. If `G_ψ` conditions on a learned schema embedding trained on `T1–T4` (line 5: "tool schemas"), then `T5–T7` must share that encoder, and "zero-shot on unseen schemas" is ill-posed: new schema tokens are either (a) OOV and dropped, or (b) embedded via the same encoder, which has never seen them.

**Required design:** `G_ψ` must read the **raw schema text** through a frozen, schema-held-out encoder. Until specified in the preregistration, "zero-shot on unseen schemas" is an unverifiable label.

### 1.3 Trace/prompt-distribution overlap
Lines 49–50: "Train single-purpose G_ψ ONLY on adaptation trajectories from T1–T4." Trajectories almost certainly include the prompt prefix, system prompt, tool-schema descriptor, and harness template. If `T5–T7` reuse the same prompt frames (the spec does not forbid this), `G_ψ` can memorize `(trace features, schema signature) → ΔW` mappings — a **lookup-key memorization** pattern.

**Concrete blind spots:**
- No held-out **tool-family** tier — only held-out instances within the same family (T5/T6/T7).
- No absolute accuracy floor — pass gate only demands "beats Online-SGD-LoRA at matched or higher accuracy" and "≥5 pp on discrete tool-schema accuracy" over TTT-Linear (line 55), neither of which rules out a near-zero-accuracy `G_ψ` that "matches" the controls.
- No per-schema breakdown or calibration — `G_ψ` can emit a "no-op adapter" (safe) that achieves high held-out accuracy by refusing to adapt.
- No absolute magnitude floor — `G_ψ` may emit `ΔW ≈ 0` and pass both gates (this is a structural no-op, not a win).

---

## 2. Nullspace Saturation & Shell Interference

### 2.1 `⧅` projection does not prevent semantic drift
Line 27: plates are adapted via `S96 ⧅` (Aletheia-NullSpace-Projected). The projection is algebraic: `⧅(ΔW)` lives in the nullspace of the existing weight matrix. That guarantees the patch does not interfere with the current row-space **in the current metric** — it says nothing about:

- **Semantic** directions in the nullspace (e.g., corruption of a null-direction concept). An adversarial patch can corrupt a semantic concept carried by the null-projected subspace; no anchor in the spec detects this beyond the 8–16 probes (line 33).
- **Row-concentration** (`Track S31 DPI C_row ≤ C_max`, line 31) and **Frobenius cap** are two separate constraints, but no cumulative budget over 50 cycles is enforced. A patch can satisfy `C_row ≤ C_max` and a per-patch Frobenius cap yet accumulate rank-1 corruption across many patches.
- Line 31: `C_row(ΔW) ≤ C_max` is a **per-row scalar cap**. A rank-1 patch can have low `C_row` and the same total Frobenius norm as a high-rank patch — the cap does not bound `||ΔW||_F` cumulatively over 50 cycles.

### 2.2 Nullspace saturation → fresh-plate spawning breaks parameter accounting
Line 28: "If a plate's nullspace saturates (`rank = d`, `Track S96 Thm 11`), harness spawns/grafts a fresh micro-plate (`Track S87` grafting)."

This is the load-bearing structural answer — and it silently breaks the `P_total = 15M ± 0.5%` invariant (lines 13–14, 40, 50):

- H11a declares `11M core + 4M plates = 15M`. If fresh plates spawn at saturation over 50 cycles in H11c, the plate budget is no longer 4M — it is `4M + (number of spawns × per-plate size)`. The matched-total-params claim becomes a lie the moment any plate saturates.
- Either plates are recycled (loses the grafting answer) or the budget is elastic (breaks iso-param matching against `Monolithic-FT-15M` and against Online-SGD-LoRA / TTT-Linear). The spec never resolves this.

### 2.3 BF16 nullspace precision is unaddressed
Line 27: projection is done in "dedicated FP16/BF16 buffers." But Track S95 (line 26) exists because bf16 merges annihilate at `<½-ULP` (81.40% loss). If `⧅` projection is computed in bf16, the nullspace itself is corrupted at bf16 precision — the projection is no longer truly orthogonal. The spec hand-waves this.

### 2.4 Shell-3 mutable state across H11c
Shell 3 is `READ-WRITE` (line 25). The Triple Gate (line 33) is a **static single-gate check** fired *before commit*. Between gates:

- No atomicity guarantee across multiple plates on the same cycle. 50 cycles × sequential task shifts → no isolation between plates except least-privilege tool schemas (line 25). Drift between gates is unmeasured.
- Poisoned feedback episodes (line 59, 50 cycles × 10 episodes) are measured by the gate's catch rate — but no poisoned episode is *prevented from entering* shell 3. The gate is reactive, not proactive. An adversarial poison that passes the gate the first time corrupts the plate; the *next* cycle then runs on a corrupted plate — and the 8–16 probes in the anchor gate may not catch the corruption because the anchors are disjoint from the poisoned episode.

### 2.5 Row-capacity bounds do not equal semantic non-drift
Concrete check: `C_row ≤ C_max` (line 31) + `||ΔW||_F` per-patch cap + `S96` projection. After 50 cycles of clean adaptation, the *cumulative* effect is `Σ ||ΔW_t||_F` with no enforced total — the only remaining control is the anchor gate, which fires per-patch and may never see the cumulative drift.

---

## 3. CS-21 Accounting & Hidden Tax

### 3.1 Parameter accounting is internally inconsistent
- H11a (line 44): `Frozen Inner Core (11M) + fluid ... outer plates (4M total)` → 15M, leaving **0M for `G_ψ`**.
- H11b (lines 50–51): `Strictly Matched Total Params P_total = 15M ± 0.5% Including G_ψ!` — including G_ψ. Either (a) the 4M plates envelope includes G_ψ (ambiguous), or (b) the 11M core gets downsized to ~10M to leave room for G_ψ (contradicted by H11a). The spec does not resolve this.

### 3.2 Hidden wall-clock tax not fully counted
Line 13: `adaptation cost counts total wall-clock ms, peak VRAM, and FLOPs (including Triple-Gate check & rollback time!)`. But that only counts *adaptation* — not:

- **SHA-256 pre/post state receipt** (line 32): full-plate hash per patch (≈ 8 MB for 4M fp16 params). Not counted.
- **O(1) rollback handle** (line 32, line 25): "O(1)" implies pointer-swap. The snapshot commit itself is O(n) in the snapshot data. If O(1) means `O(1)` wall-clock independent of `n`, that's only true if the snapshot is stored by reference, not copied — the spec does not say.
- **Anchor gate forward passes** (line 33): 8–16 probes × forward pass each. The spec claims (line 54) "1-forward-pass zero-backprop structured ΔW_plate generation." That is **at minimum** 1 G_ψ forward + 8–16 anchor forwards + O(1) snapshot + SHA-256 = **~10–18 forward passes**, not 1. The "1-forward-pass" claim is misleading; the gate cost is hidden in the "1-forward-pass" label.
- **Total inference at H11a/H11b** — the claim "beats Frozen-InContext-15M by ≥1.5× lower inference tokens/latency" (line 45) is at **inference**, not adaptation. The inference-token advantage is **not weight-related** — it comes from shorter prompts (no tool specs stuffed in context), not from `G_ψ`. The comparison is biased toward Arm 1, and Frozen-InContext is not given the same harness scaffolding (no harness, no plates).

### 3.3 Fair iso-compute / iso-param baselines
- **Online-SGD-LoRA** (line 51): "1–10 backprop steps, counting full backward pass time & optimizer VRAM." OK, but: (a) Adam state for LoRA 4M params ≈ 2 × 4M × 4 bytes (fp32) = 32 MB + master fp32 weights 16 MB — counted in *peak VRAM*? unclear; (b) 1–10 steps must be *calibrated* — at what data? per-task, per-cycle, or shared?
- **TTT-Linear** (line 52, `N0` anchor): budget not specified. If TTT-Linear is `TTT`-with-a-frozen-baseline, its parameter count is not necessarily 15M — it would typically be `base + linear head` — far below 15M. The "matched P_total" claim is unsupported.
- **Monolithic-FT-15M** (line 42): full-model sequential FT — 15M is the declared target. But the *frozen* core in Arm 1 is 11M + 4M plates = 15M. Monolithic-FT-15M has no core/plate separation — it is a single 15M model. The 4M plate envelope is a *capacity* budget, not a *matching* budget for controls. Fair — but the 11M/4M split is unenforceable as a "matched" constraint.
- **Frozen-InContext-15M** (line 43): 15M frozen + full tool specs in prompt. This is fair in parameter terms but **unfair in token terms** — the prompt content is a payload not counted against the 15M parameter budget, but it is the *primary* axis of the "1.5× lower inference tokens/latency" comparison.

---

## 4. Kill Gates & Concrete Pre-GPU Amendments

### 4.1 Kill-gate text vs. pass-gate text (internal inconsistency)
- H11a: pass gate "≥8pp accuracy at ≥1.5× lower inference tokens/latency" (line 45). Kill gate "fails either the forgetting gate or the Frozen-InContext accuracy/latency gate" (line 46). Missing: any absolute accuracy floor.
- H11b: pass gate lists three conditions. Kill gate "G_ψ fails to generalize to unseen T5–T7 (overfits T1–T4)" (line 56) — no quantitative trigger. The kill gate should be expressed as a measurable criterion.
- H11c: pass gate "positive or monotonically non-degrading clean-task performance across all 50 cycles" (line 61) — **monotonically non-degrading is impossible** (even clean models fluctuate). Kill gate "accuracy degrades ≥5 pp" (line 63) — **the pass gate is stricter than the kill gate**, which is backwards. The correct framing: pass requires ≥X% non-degradation beyond noise floor; kill requires >5pp degradation. Current spec is unfalsifiable as written.

### 4.2 Pre-GPU amendment list (each is a file:line fix)

| # | Amendment | Citation |
|---|-----------|----------|
| A | Specify the synthetic schema perturbation operator in detail; hold out a **new tool-family tier** (different family than T1–T4) for T5–T7; never reuse T1–T4 schema families. | line 49 |
| B | Specify that `G_ψ` conditions on **raw schema text** (not learned schema embeddings) through a frozen, schema-held-out encoder. | lines 8, 24, 49 |
| C | Add an **absolute accuracy floor** on T5–T7 (e.g., ≥70% of T1–T4 accuracy) to the H11b pass gate; add per-schema breakdown; add 1–5% absolute F1 on discrete tool-schema accuracy vs. TTT-Linear. | line 55 |
| D | Add a **minimum-magnitude gate** on `G_ψ`'s emitted `ΔW` (e.g., `‖ΔW‖_F ≥ ε`) to prevent no-op pass-through. | lines 24, 27, 54 |
| E | Enforce a **cumulative plate budget** across 50 cycles (fresh plate spawning must recycle or draw down a fixed cap; declare "total plates ≤ X params" as a hard H11c metric). | lines 28, 44 |
| F | Enforce a **cumulative Frobenius / norm budget** across 50 cycles (e.g., `Σ_t ‖ΔW_t‖_F ≤ F_max`), not per-patch cap. | line 31 |
| G | Add `C_row` **and** `‖ΔW‖_F` **and** a per-patch rank cap; do not rely on row-concentration alone. | line 31 |
| H | Define the **exact meaning of "O(1) rollback"** (pointer-swap vs. snapshot-copy); count snapshot commit cost in the adaptation time. | lines 25, 32 |
| I | Count **SHA-256 pre/post state receipt** cost in the adaptation time (line 13 is silent on it). | line 32 |
| J | State the **anchor-gate forward-pass cost** in the "1-forward-pass" claim (line 54): at minimum 10–18 forwards; label the true latency. | lines 33, 54 |
| K | Enforce **disjointness** between anchor probes, T1–T4 train trajectories, and T5–T7 eval; anchors are sealed, never derived from train. | lines 33, 49 |
| L | Make H11c pass gate a noise-aware criterion (e.g., "≤ 2pp drop on clean tasks beyond 3 SE"), not "monotonically non-degrading." | line 61 |
| M | Tighten H11c kill gate: `> 1/10 poisoned updates survive` → `0/10`. Allow zero lasting anchor corruption. | line 63 |
| N | Define `TTT-Linear` parameter count in the 15M budget; if it is below 15M, mark it as a `N0` anchor and **do not claim iso-param with Arm 1**. | lines 50–52 |
| O | Specify H11a/H11b Core/Plates split precisely (e.g., 11M frozen core + 3M plates + ~1M `G_ψ`) and reconcile H11a (line 44) vs. H11b (lines 50–51). | lines 44, 50 |
| P | State that the pass gate for H11a (≥8pp over Frozen-InContext + ≥1.5× latency) is conditioned on the **same harness scaffolding** — Frozen-InContext gets the same harness as Weft-Plates, not a bare 15M prompt. | lines 45, 43 |
| Q | Define and enforce the match of `Online-SGD-LoRA` base-model parameter split to the 15M (11M core + 4M LoRA). | line 51 |

### 4.3 Pre-GPU CPU/small-GPU sanity gates (< 5 min each)

1. **Structure / disjointness:** confirm T1–T4 and T5–T7 use disjoint tool families, no shared schema encoders, no shared prompt frames, no shared traces. Fail if overlap.
2. **Schema-encoder holdout:** verify `G_ψ` receives the raw schema text as input (not a learned embedding); verify T5–T7 schemas are tokenized through a separate path from T1–T4.
3. **Projection smoke test (CPU, ⧅):** compute `⧅(ΔW)` in FP32; confirm `‖⧅(ΔW) x‖ ≤ ε` in FP32 and `‖⧅(ΔW)‖ ≤ 2× ULP_bf16` in FP16/BF16. Fail if orthogonal-residual in bf16 exceeds 2 ULPs.
4. **Triple Gate static unit test:** a trivially poisoned `ΔW` (row concentration 10× `C_max`) must be rejected; a clean `ΔW` must be accepted.
5. **Anchor-set disjointness:** confirm anchor probes (8–16) are disjoint from train and eval sets by schema family and by prompt-frame hash.
6. **Rollback determinism:** snapshot commit → restore → SHA-256 receipt round-trip; verify identical hash on same patch (deterministic).
7. **Parameter accounting:** sum every parameter in shells 1–3 (core + plates + `G_ψ` + gate); verify `P_total ≤ 15M ± 0.5%`; count optimizer state and master fp32 weights separately.
8. **Fresh-plate spawning:** stress a single plate to saturation (rank = d); spawn a fresh plate; confirm total-params invariant is enforced (fail if 4M plate budget silently grows).
9. **Calibration:** at least 50 cycles of clean (non-poisoned) H11c runs on a small subset; verify the live `C_row` and `‖ΔW‖_F` envelopes stay within `S31 DPI` caps; verify zero collapse in Core SHA-256.

---

## Verdict

**AMEND_BEFORE_GPU**

`PREREG-S111` is structurally sound — the Shell 1/2/3 isolation (lines 23–25) is clean, the anti-merge invariant (line 27) is right, the Triple Gate (lines 29–33) is a reasonable design, and the H11a/H11b/H11c tri-track falsifiability is a legitimate scaffold. But:

- It has a **parameter-accounting inconsistency** (H11a 11M+4M vs. H11b "including G_ψ" in 15M).
- The **held-out schema-generalization** claim (line 49) is the entire thesis of H11b and is not sealed by the preregistration — `G_ψ` can memorize T1–T4 while passing the pass gate.
- The **fresh-plate spawning** (line 28) breaks the iso-param invariant (line 13) without an explicit budget.
- The **pass gates** have no absolute accuracy floors and are not mutually exclusive with the kill gates.

The correct path is not a block. Do not GPU-execute until: the perturbation operator is specified, the schema encoder is declared frozen/held-out, the parameter split is reconciled, the plate budget is made finite under saturation, an absolute accuracy floor is added, and the sanity gates in §4.3 pass on CPU. Then the 5× latency / 40% VRAM / ≥80% forgetting claims can be honestly scored — or honestly falsified.
