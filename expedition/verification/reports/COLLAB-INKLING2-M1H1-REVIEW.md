# COLLAB-INKLING2-M1H1-REVIEW — Cross-Family Critique of `Track S96`/`S100` `M1-H1` Looped-Transformer Protocol (`thinkingmachines/inkling-2-mini`)

- **Date:** 2026-11-25T08:36Z
- **Collaborator:** Thinking Machines **Inkling-2-Mini** (`thinkingmachines/inkling-2-mini` via `commandcode 1.93.3`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `Track S96` (Pillar 3 looped-transformer / NVFP4 contractivity) & `Track S100` (`M1-H1` Apple M1 Max handoff preregistration)
- **Summary Verdict:** **`PREREG_SPEC_ONLY / ADD_LOOP_VS_QUANT_CONTROLS`** — No contradiction with S100's CPU-only preregistration certificate, but `M1-H1` currently lacks loop-depth vs quantization-noise separation controls (`1 + ρ + ρ²` per-pass injected error vs `ρ³` initial-error decay) and a matched unique-layer baseline; prescribes a concrete falsifiable drift-ratio kill gate (`Δ_3 / Δ_1_control <= 2` AND `Δ_3 <= 5e-2`).

---

I have what I need. Here's the critique.

## (1) Are the controls separating loop recurrence from quantization noise?

No — in fact the S96/S100 M1-H1 spec has **no such controls at all**. S96 (Pillar 3) is exact pure-ℚ: `24 physical / 12 core ×3 passes = 48 effective`, `ρ=1/4 contractive ⇒ ρ³=1/64 < 1` (Thm 14), 3× adapter leverage, 20 GB NVFP4, 30 GiB used vs 64 GiB. S100's M1-H1 row is a preregistered pass/kill gate (`acc >= 11/20`, `format_breaks == 0`, `wall <= 120 s`) with no loop-depth sweep, no unique-layer baseline, no KV/activation-memory measurement, no quantized-vs-unquantized reference. The contractivity proof bounds *error propagation of ideal arithmetic*, not *fresh quantization noise injected every pass*. With `x_{i+1} = F_quant(x_i)`, the pass-injected ε is amplified by `1 + ρ + ρ²` (~1.69× at ρ=¾... but the actual amplification per injected pass is `1 + ρ + ρ²` bounded, not `ρ³` — the `27/64` figure applies to an initial error shrinking across passes, not to per-pass noise). The 11/20 acc gate is a single scalar with no denominator/N, no matched unlooped FP baseline, and no per-pass drift — so S96's `3×` adapter-leverage and S76's contraction bound are both **untested-at-depth**, not measured.

## (2) Single sharpest blind spot

The pass gate conflates absolute task accuracy with loop-vs-quantization attribution. Because the eval set is unspecified (N for `11/20`) and no unique-layer-matched control run exists, a 3-pass looped model can pass `acc >= 11/20` while being silently degraded relative to a 48-effective-layer unique-layer baseline — the gate cannot distinguish "3× looping buys real leverage" from "quantization noise averaged out on a ~20-item sample." On the M1 Max specifically this is load-bearing: `20 GiB` NVFP4 + `4 GiB` + `6 GiB` "headroom" is an *undocumented, unvalidated arithmetic*, not a measured footprint, on a shared-unified-memory machine where the real cliff is OS memory pressure / Metal compilation / KV-cache growth under windowed sampling — the `34 GiB` headroom is pure paper.

## (3) Falsifiable metric + threshold

**Per-pass relative drift vs matched unique-layer FP baseline:** for pass `i ∈ {1,2,3}`, `Δ_i = ‖h_i − h_i^unlooped_FP‖₂ / ‖h_i‖₂`, with a matched single-pass NVFP4 control `Δ_1_control`. Report `Δ_3 / Δ_1_control`.

**Kill gate:** `Δ_3 ≤ 2 × Δ_1_control` AND `Δ_3` stays under a fixed `5e-2` relative-L2 drift vs the unlooped FP reference. If `Δ_3 / Δ_1_control > 2` (or `Δ_3 > 5e-2`), loop-recurrence amplification dominates fresh quantization noise → kill M1-H1, do NOT ship the handoff as "3× leverage." If `Δ_3 ≈ Δ_1_control`, the loop is working as advertised and the gate can proceed.

Bottom line: the current M1-H1 is a well-specified *preregistered spec* — it is not yet a measurement protocol. Add the drift-ratio test and the unique-layer control before trusting the `8.0×` speedup or the `11/20` pass.

One caveat: S100 explicitly states it's CPU-only preregistered, 0 GPU touch — so nothing here contradicts the certificate; the gap is the live execution gate being unmeasured, exactly what the spec's own Pillar-5 steelman admits.
