# Preregistration Protocol (`PREREG-S111`): "Weft-Geosphere" — Fluid Micro-Harnesses, Self-Rewriting Outer Plates & Single-Purpose Weight-Rewriting Layer (`H11a`, `H11b`, `H11c`)

- **Protocol ID:** `PREREG-S111-WEFT-FLUID-PLATES-AND-WEIGHT-REWRITER`
- **Status:** `LOCKED_PREREGISTRATION` *(auto-captured & locked per `SOP-12`, 2026-11-25; fuses `Moissanite-Labs/{weft, heedle, weft-loom}` + `siliconcordat/weft` with `PREREG-S109` ["TerraCore"] & `PREREG-S110` ["Geosphere-Net"] and verified Tracks `S31`, `S50`, `S87`, `S95`, `S96`, `S97`, `S104`)*
- **Originating PI Insight:** Fuse `ML Weft` directly into the concentric Earth-like architecture via three synergistic layers:
  1. **Fluid Micro-Harnesses:** Outer tectonic plates controlled by the frozen Inner Core, each carrying **only** the minimal specialized toolset needed for its exact function.
  2. **Fluid Self-Rewriting Outer Weights:** Outer-plate weights adapt continuously to live workloads, tool schemas, and execution outcomes while the **Inner Core stays frozen and invariant** (preserving strong consistent reasoning).
  3. **Dedicated Single-Purpose Weight-Rewriting Layer ("Weft-Smith" $G_\psi$):** A specialized layer whose *sole* capability is rewriting other outer layers' weights — it cannot emit user text or invoke tools, cannot mutate the Inner Core or itself, and runs continuously inside checked bounds to improve outer-layer efficiency and accuracy.
- **Mandatory Law-4 `N0` Prior-Art Anchors (Zero False `N2` Claims):**
  1. **Fast Weight Programmers** (Schmidhuber 1992), **Hypernetworks** (Ha et al. 2016), **Test-Time Training (`TTT`)** (Sun et al. 2024), **Titans** (Behrouz et al. 2025), **Transformer² SVF** (Sakana AI 2025).
  2. **`Moissanite-Labs/weft`, `heedle`, & `weft-loom`:** Bounded self-modifying models, `E8` RMSNorm sandwich & rollback invariants, `E11c` DAWE, and `weft#160` Lean-proved edit regimes.
  3. **Anti-`CS-08` / Anti-`CS-21` Strict Accounting:** Total parameter budget ALWAYS sums **all** components:
     $$P_{\text{total}} = P_{\text{core}} + P_{\text{plates}} + P_{\text{rewriter}\,(G_\psi)} + P_{\text{gate}} \le P_{\max} \quad (\pm 0.5\%),$$
     and adaptation cost counts **total wall-clock ms, peak VRAM, and FLOPs** (including Triple-Gate check & rollback time!).

---

## Stage-B Safety & Architectural Constitution (Closing 3 Already-Proven Law-5 Obstructions!)

Every naive self-rewriting architecture runs head-first into three exact failure modes ALREADY proved in our expedition. `PREREG-S111` hard-wires their verified repairs into the constitution:

1. **Strict Capability & Write-Domain Isolation (Zero Recursive Self-Modification):**
   - **Shell 1 (Frozen Crystalline Inner Core, SHA-256 Pinned):** `READ-ONLY` ($\Delta W_{\text{core}} \equiv 0$). Never rewritten online.
   - **Shell 2 (`Weft-Smith` Weight-Rewriting Layer $G_\psi$ + `S104` Composed Triple Gate):** `READ-ONLY` during deployment (zero self-rewriting of $G_\psi$ or the Gate!). Strictly **non-generative** — has no `lm_head`, cannot emit user responses, cannot call external tools; its sole output type is a bounded structured adapter patch $\Delta W_{\text{plate}}$!
   - **Shell 3 (Fluid Outer Plates & Minimal Micro-Harness Adapters):** `READ-WRITE` via reversible adapter slots (`O(1)` atomic rollback!). Each micro-harness plate exposes ONLY the minimal allowlisted tool schema for its declared function (`least privilege`).
2. **Closing `Track S95`/`S96` `bf16` `<½-ULP` Merge Annihilation (`81.40%` loss) & `1:1` Forgetting Wall:**
   - $G_\psi$ NEVER merges diffuse tiny deltas destructively into `bf16` base weights. It emits **decoupled structured adapter factors** (`ButterflyHead` / `PrivSparse-Householder` / low-rank + diagonal slots in dedicated FP16/BF16 buffers) projected via **`Track S96` `Aletheia-NullSpace-Projected` (`⧅`)** or refined via **`Track S97` `ALETHEIA-WSE-HC`** (`-54.34%` VRAM / `16.16×` less forgetting).
   - If a plate's nullspace saturates (`rank = d`, `Track S96 Thm 11`), the harness **spawns/grafts a fresh micro-plate** (`Track S87` grafting) instead of overwriting an existing plate!
3. **Closing `Track S104` (`weft#160` `178` Lean-Proved Regressions) & `Track S31`/`S50` State/Weight Poisoning:**
   - Every patch $\Delta W_{\text{plate}} = G_\psi(\text{trace}, \text{tool\_err}, W_{\text{plate}})$ MUST clear **`Track S104`'s Composed Triple Gate** before committing:
     1. **Static Gate:** Exact Frobenius cap, `Track S31` `DPI` row-concentration bound ($C_{\text{row}}(\Delta W_{\text{plate}}) \le C_{\max}$), and `Track S50` Channel-2B yield-wall advection guard.
     2. **Receipt / Provenance Gate:** Deterministic SHA-256 pre/post state receipt + `O(1)` snapshot handle (`siliconcordat/weft` rollback).
     3. **Fast Held-Out Anchor Gate:** Evaluates patch on a tiny sealed anchor micro-batch (`8–16` probes for prior tasks + target tool schema); **any anchor regression triggers automatic `O(1)` rollback!**

---

## Falsifiable Hypotheses, Controls & Kill Gates (`H11a`, `H11b`, `H11c`)

### Track `H11a` (`EXP-Q12a` — Frozen Inner Core + Fluid Micro-Harness Outer Plates vs. Monolithic Adaptation)
- **Workload:** Sequential 4-task stream of distinct minimal-tool micro-harnesses (`T1` Arithmetic/Algebra calc, `T2` `ABIOS/3` packet routing, `T3` Python AST bug repair, `T4` Arabic/English structured extraction), `3` seeds (`42, 137, 2026`), matched `P_total = 15M ± 0.5%`.
- **Arms:**
  1. **Control A (`Monolithic-FT-15M`):** Sequential fine-tuning of full `15M` model (`T1 -> T2 -> T3 -> T4`).
  2. **Control B (`Frozen-InContext-15M`):** Frozen `15M` model with full tool specs concatenated in prompt context.
  3. **Arm 1 (`Weft-Plates-15M`):** Frozen Inner Core (`11M`) + fluid per-micro-harness outer plates (`4M` total, minimal specialized tools per plate, adapted via `NullSpace-Projected` `⧅` / `WSE-HC` + Triple Gate).
- **Pass Gate (`CONFIRMED`):** Cuts cross-task catastrophic forgetting by **$\ge 80\%$** vs. `Monolithic-FT-15M` AND beats `Frozen-InContext-15M` by **$\ge 8$ pp accuracy at $\ge 1.5\times$ lower inference tokens/latency** ($\ge 2$ SE).
- **Kill Gate (`FALSIFIED`):** Fails either the forgetting gate or the `Frozen-InContext` accuracy/latency gate.

### Track `H11b` (`EXP-Q12b` — Single-Purpose Weight-Rewriting Layer "Weft-Smith" $G_\psi$ vs. Online Backprop LoRA & `TTT`)
- **Meta-Training vs. Strictly Unseen Test Split (Zero Leakage!):** Train single-purpose $G_\psi$ ONLY on adaptation trajectories from tasks `T1–T4` (plus synthetic schema perturbations); **evaluate strictly zero-shot on completely UNSEEN micro-harness tool schemas `T5`, `T6`, `T7`**!
- **Arms (Strictly Matched Total Params `P_total = 15M ± 0.5%` Including $G_\psi$!):**
  1. **Control A (`Online-SGD-LoRA`):** Standard live gradient adaptation (`1–10` backprop steps on `T5–T7`, counting full backward pass time & optimizer VRAM).
  2. **Control B (`TTT-Linear` — `N0` Anchor):** Sun et al. 2024 linear test-time training layer.
  3. **Control C (`No-Gate-Weft-Smith` Ablation):** Identical $G_\psi$ WITHOUT the `S104` Composed Triple Gate / rollback.
  4. **Arm 1 (`Gated-Weft-Smith`):** 1-forward-pass zero-backprop structured $\Delta W_{\text{plate}}$ generation by $G_\psi$ + `S104` Composed Triple Gate + `O(1)` rollback.
- **Pass Gate (`CONFIRMED`):** On strictly unseen `T5–T7`, `Gated-Weft-Smith` delivers **$\ge 5\times$ faster adaptation latency AND $\ge 40\%$ lower peak adaptation VRAM** than `Online-SGD-LoRA` at **matched or higher accuracy ($\ge 2$ SE)**, beats `TTT-Linear` by **$\ge 5$ pp on discrete tool-schema accuracy**, AND exhibits strictly fewer held-out regressions than `No-Gate-Weft-Smith`!
- **Kill Gate (`FALSIFIED`):** $G_\psi$ fails to generalize to unseen tool schemas `T5–T7` (overfits `T1–T4`), OR 1–3 steps of `Online-SGD-LoRA` match its speed/accuracy, OR held-out anchor regressions persist past the Triple Gate.

### Track `H11c` (`EXP-Q12c` — 50-Cycle Continuous Self-Improvement Stability & Adversarial Rollback Stress Test)
- **Protocol:** Run `Gated-Weft-Smith` continuously across **50 sequential workload & tool-schema shifts**, injecting **10 deliberately poisoned / corrupted feedback episodes** (measuring live Triple-Gate catch rate!).
- **Pass Gate (`CONFIRMED`):**
  1. Positive or monotonically non-degrading clean-task performance across all 50 cycles (zero model collapse, `C_row(ΔW)` strictly within `S31` `DPI` cap, Core SHA-256 `100%` unchanged), AND
  2. **$\ge 90\%$ (`>= 9/10`) of poisoned feedback episodes automatically rejected and rolled back** by the `S104` Composed Triple Gate with **zero lasting anchor corruption**!
- **Kill Gate (`FALSIFIED`):** Accuracy degrades $\ge 5$ pp over 50 cycles (drift/collapse), OR $> 1/10$ poisoned updates survive the Triple Gate and corrupt held-out anchors!

---

## Execution Pipeline
1. **Immediate Pre-Flight Council Red-Team (`@council-router`, `SOP-11` Clean Prompts):** Route `PREREG-S111` to **Claude** (hypernetwork generalization & `CS-21` accounting), **Mistral Large 4** (meta-learning / nullspace saturation & fixed-point stability), and **Grok 4.7** (zero-backprop inference latency, VRAM, & rollback systems audit).
2. **GPU Execution Slot:** Queued cleanly as **`EXP-Q12a..c`** in `cartography/EXPERIMENTATION_QUEUE.md` directly after `EXP-Q11a..c` (reusing `TerraCore` + `Geosphere-Net` + `Track S97` `WSE-HC` harness!).
