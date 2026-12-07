## 1. Per-File Verification Matrix

| File | Status | Exact line coverage |
|---|---|---|
| `README.md` | **MISLABEL** (P1‑A) | 1–89 (full) |
| `experiments/INDEX.md` | **MISLABEL** in chain (P1‑A); row 14 correct | 1–14 (full) |
| `…/PREREGISTRATION.md` | VERIFIED (L38/L62 erratum confirmed; L70/L75 drift → P2‑D/E) | 1–109 (full) + 29–50 re-read |
| `…/REPORT.md` | VERIFIED w/ disclosed errata; P2‑F/G/H/I observations | 1–164 (full) |
| `…/verify.py` | VERIFIED (gates/tables/prose re-derivation sound); P2‑A/B/C/J blind spots | 1–1518 (full, 4 slices) |
| `…/test_round5.py` | VERIFIED (9 tests, 39 controls); P2‑J weak source-text asserts | 1–629 (full, 2 slices) |
| `…/modal_round5_h200.py` | VERIFIED (kernel math, quantizers, selector, NVML, TM); P2‑D/E/F/G/I | 1–2217 (full, 6 slices) |
| `…/results.json` | VERIFIED — canonical, matches re-derivation by hand | 1–1258 (full, 3 slices) |
| `…/round5_modal_raw.json` | VERIFIED (targeted) — all gates/tables traced to raw | 1–70, 63–112, 1009–1208, 4493–4552, 5274–5313, 8758–8797, 9539–9583, 12860–13299, 16920–18258 + structural greps |

**Audit limitation (read-only mandate):** no shell/hash tool available, so `preregistration_sha256=11ca8169…`, `raw_modal_sha256=e7ecaba5…`, and the `3x -I -B` / `39/39` / `35/35` execution claims could **not** be re-executed or re-hashed. They were verified *structurally* (control count = 35 base + 4 top-doc = 39; `test_01` asserts `--build` reproduces `results.json` byte-for-byte).

**Independently re-confirmed (hand arithmetic, no execution):** all 7 gates and every sub-clause → `G1,G3,G4,G7 PROMOTE / G2,G5,G6 FALSIFIED`; 27/27 D*<S14; 9/9 S12 overshoot; 9/9 R5 collapse (0.685121–0.763662 L2 / 2.518836–3.396915 dB); 189/189, 171/189 (90.5%), 174/189 (92.1%), gap ≤ 4.1e‑5, 8/8 non-degenerate; `L2_gate_proj` cal-argmin = `s14_id` (cal 0.006580 < `d_star_id` 0.007247) → 43.623605 dB, +5.769984 / +5.90902 dB; all 16 TM slot-median→mean→speedup→BW chains; all 32 NVML records (n=37–40, 10× `0x4`, 0 BF16, 0 thermal/HW); geomeans 1.3884/1.3835/3.1712/3.1014; `184.479 s × 4.54/3600 = 0.2326`; `33554432 B = 32.00 MiB`. Erratum citations `PREREG:38` (pipeline `W̃_q R`), `PREREG:62` (inverted parenthetical), `modal:620‑622` (`inv_m = u64_t if wrong_inv else u64_f32`) are **exact**. Model geometry matches lock (H=5120/2816/5376; gate shapes `[17408,5120]`, `[2112,2816]`, `[21504,5376]`). No secrets, no local paths, no bare `assert`, LF-only.

---

## 2. Findings

### [P0] — None.
No fabrication, eval leakage, gate waiver, or soundness defect found. Selector argmin is strictly `cal_rel_out_l2`-only (`modal:783`, `verify:344`); oracle is labeled `CEILING_LEAKAGE_DIAGNOSTIC_ONLY` and enforced (`verify:414`); prompt disjointness enforced at item-SHA level (`verify:262‑266`) and independently recomputed from source text (`test_round5.py:573‑577`).

### [P1] — 1 finding

**P1‑A — Headline L2 range mis-attributed to all 27 cells in both entry-point docs; verifier structurally cannot catch it.**
- `README.md:41`: `… D^*=Σ^{1/4}|W|^{-1/2} 27/27 -12.4%..-44.2% …`
- `experiments/INDEX.md:5` (Progression Chain): `… 27/27 wins -12.4%..-44.2% …`
- **Evidence:** `-12.4%..-44.2%` is the **9-cell `D^*+U_64`** range (`verify.py:846‑847`, `dsu_hi/lo_pct`). The **all-27** range is `-7.8%..-44.2%` (`verify.py:848‑849`), whose worst cell is `qwen3_14b / int4_g64 / d_star_id`: `(0.074841 − 0.081167)/0.081167 = −7.7938%` (`results.json:392,414`). `REPORT.md:15` and `INDEX.md:14` state both ranges correctly with the `D^*+U_64` qualifier.
- **Mechanism:** `verify_readme_parity` (`verify.py:1279‑1291`) and the INDEX chain check (`verify.py:1211‑1223`) require only `27/27` **and** `-12.4%..-44.2%` as substrings on the same line; neither requires `all_dstar_hi_pct..all_dstar_lo_pct`. `test_round5.py:88‑95` (`_sample_readme_md`) generates the same unqualified juxtaposition, so the blind spot is baked into the negative-control fixtures. A reader of README/INDEX alone infers a ≥12.4% worst-case gain across 27 cells vs. the measured ≥7.8% — a 1.6× overstatement of the minimum improvement in a rubric that weights "honest ablations" at 15%.
- **Fix:** add `(D^*+U_64)` after `27/27` in both lines (or append `-7.8%..-44.2% all-27`), and add `all_dstar_hi..lo` to `readme_needles`/`chain_needles`.

### [P2] — 10 findings

**P2‑A — Provenance passthrough with zero validation.** `verify.py:698,702,703` copies `run_id`, `container_image`, `hardware` verbatim into `results.json`; no check on `gpu_name=="NVIDIA H200"`, `compute_capability=="9.0"`, or the pinned image. Also unchecked in raw: `arm_a.models[m].hf_id`, per-projection `shape`, `wall_s`, `n_cal_prompts/n_eval_prompts`. `REPORT.md:3` hardware prose (`139.81 GiB`, `sm_90`, `2.11.0+cu130`, `CUDA 13.0`, `Triton 3.6.0`) is never cross-checked against `raw["hardware"]`. *Manually confirmed all consistent* — hardening gap only, no actual mislabel.

**P2‑B — NVML "physics" checks are tautological by construction (disclosed).** `modal:1035‑1043` defines `nvml_avg_power_w = e_j/wall_s`, `tok_per_j = tokens/e_j`, `joules_per_step = e_j/steps`, `gb_per_j = total_gb/e_j`; `verify.py:214‑221` then re-checks those same identities, so they cannot fail on honest data. Disclosed at `verify.py:187‑190` and `REPORT.md:118`. Not enforced: `poll_ok + poll_fail == sample_count`, `thr_ok + thr_fail == sample_count`.

**P2‑C — Unchecked raw Arm B aggregates/diagnostics.** `verify.py` never reads raw `selected_op_counts`, `id_mean_eval_rel_out_l2`, `s14_u64_mean_eval_rel_out_l2`, `d_star_u64_mean_eval_rel_out_l2`, `ties_vs_*`, `losses_vs_*`, `wins_vs_d_star_u64`, `shuffled_null.{n_permutations, primary_perm_map, primary_perm_mean_eval_rel_out_l2, mean_eval_out_sqnr_db, degradation_rel_l2}`, `oracle_upper_bound.{mean_eval_out_sqnr_db, generalization_gap_rel_l2, generalization_gap_sqnr_db, exact_agreement_rate}` (e.g. `raw:12938‑12962`). None feed REPORT/results (all re-derived), so no claim is exposed. **However** the preregistered *primary deterministic permutation* diagnostic (`PREREG:70`) is computed, persisted, and never reported or verified. **Positive confirmation:** all 14 `arm_b.per_projection` fields *are* cross-checked against `arm_a` raw projections (`verify.py:355‑379`) — no blind spot there.

**P2‑D — Shuffled-null protocol drift from locked prereg, enshrined in the verifier.** `PREREG:70` locks `seed = 20260501 + cell_idx`; `modal:811` and `verify.py:392` both use `20260501 + model_idx*100 + q_idx*10` (seeds 20260501/11/21/601/…). `PREREG:70` says "exact mean across 100 deterministic permutations"; `modal:820‑821` / `verify.py:400‑401` replace an identity draw with a 1-step rotation. Because verify replicates the deviation, it cannot detect it. Immaterial to `G4(b)` (smallest margin 4.7e‑5 ≫ max possible bias ~1.7e‑6), undisclosed in REPORT.

**P2‑E — Arm C grid axis order drift.** `PREREG:75` locks `(cdiv(M, BLOCK_M), K // 64)`; `modal:1236` uses `(k // 64, cdiv(m_rows, BLOCK_M))` with `pid_k = program_id(0)`, `pid_m = program_id(1)`. `REPORT.md:114` silently adopts the code order with no erratum. Mathematically equivalent (scheduling/locality only).

**P2‑F — Two timing regimes presented side-by-side without reconciliation.** TM speedup uses single-call CUDA events with a `torch.cuda.synchronize()` per rep (`modal:1330‑1337`); NVML `tok/J` uses 128-call pipelined batches with one sync per batch (`modal:1287‑1298`). For `2048x5120 bf16_dstar_u64` this gives **0.9758× latency** but `52096/2.1513 = 41.29 µs` vs `84096/2.1523 = 25.59 µs` → **1.6135× throughput**, and `1.6135 × 459.31/422.32 = 1.7548×` tok/J (`raw:16995‑17030`). `REPORT.md:18` attributes the `<1.0x` solely to "20.97 MB fits inside H200's 50 MB L2 cache" — L2 residency removes the *fusion* advantage but does not explain a 1.65× regime gap (launch-latency domination does). Gate verdicts are unaffected and correct.

**P2‑G — Nominal vs. actual unfused byte accounting; undisclosed BF16 scale asymmetry.** `modal:1483` fixes `rw_f32_unfused = 14 B/elem`, but eager `x_b.to(f32) * d_f` + matmul moves 22 B/elem (disclosed `REPORT.md:114,119`), so `unfused_gb_per_s` and unfused `gb_per_j` understate real traffic by 1.571× on all 8 FP32 records (e.g. `8192x14336 f32_dstar_u64`: 1428.07 nominal → ~2244 GB/s actual). Fused-side 4/6 B/elem are exact, so the `G6` ≥1500 GB/s clause is honest. Separately, the BF16 unfused baseline scales with BF16-rounded `d_b` (`modal:1471,1486,1491`) while the fused kernel uses FP32 `d_f` — a numerical asymmetry that is not disclosed (timing-only impact).

**P2‑H — Cross-round claims unverifiable / category-mismatched.** `REPORT.md:16` cites Round 04's `31.60 dB`; no Round-04 artifact exists in this snapshot and `verify.py:1163` hardcodes the literal `"+12.02 dB"` as a required prose token (arithmetic `43.623605 − 31.60 = 12.0236` is self-consistent but the input is unverified). `REPORT.md:18` claims ">8,000×" resolution of Round 04's `0.015526`, which `INDEX.md:12` explicitly labels **"BF16-vs-FP32"**; the Round-05 like-for-like BF16-IO U_64 error is `0.018466` (*worse*). The `1.91e-6` figure is the new FP32-exact `ieee` mode — a real achievement, but not an 8,000× improvement on the same metric.

**P2‑I — Committed generator does not reproduce the committed raw artifact (disclosed).** `REPORT.md:119` states the frozen run used fresh unfused outputs and rounded-`speedup_x` geomeans, while `modal:1487,1530` now pre-allocate `out=` and aggregate unrounded ratios. Verified numerically harmless: unrounded geomean ≈1.38838 vs rounded-input ≈1.38843, both → `1.3884` (<1e‑4 as claimed); the change makes the *baseline* faster, i.e. more conservative on future runs.

**P2‑J — Test/coverage hardening gaps.** `test_round5.py:578‑581` asserts on runner **source substrings** (`"out=out_bf16_unfused.view(-1, 64)"`, `"exact_sp = statistics.mean"`) rather than behavior — passes even if surrounding logic breaks. `run_cpu_selftest` (`modal:1919`, which validates Kronecker-butterfly ↔ dense `U_64` ≤1e‑5, quantizers, selector, mock NVML) is invoked by neither `test_round5.py` nor the `README.md:70‑84` quickstart. `run_r5_negative_controls` (`verify.py:1309‑1450`) has no control for `hardware`/`hf_id`/`shape` tamper, `NVML_PHYSICS`/`NVML_GBJ_PARITY`/`NVML_TOTAL_TOKENS_PARITY`, or `RESULTS_JSON_MISMATCH` (those exist only in `test_round5.py`). Comment `# R5-29..34` (`verify.py:1429`) spans 7 controls.

---

## 3. Verdict Rationale

The scientific core is sound and honestly reported: all seven gates re-derive exactly from raw per-projection data, the three falsifications are genuine edge-clause misses with no goal-post movement, the `GSR-64`/`Block-H16` "combined operator-structure + pass-fusion" framing is disclosed in all three docs, the R5 inverse erratum is correctly located and correctly resolved, and the NVML/byte-accounting caveats are self-disclosed. Sign-off is blocked only by **P1‑A**: the two entry-point documents attach the 9-cell `D^*+U_64` range to the 27-cell win count, and the parity verifier's substring contract structurally blesses that mislabel.

```
VERDICT: REVISE
COUNTS: P0=0 | P1=1 | P2=10
```
