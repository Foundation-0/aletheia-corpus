# Stage M2b-v2 — `aletheia-vacuity-radar` Train / Ablate / Quantize / Verify (SEALED)

Track S254 / EXP-Q122 · CPU-only (`CUDA_VISIBLE_DEVICES=""`) · torch via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` · `WEIGHTS=0` / `ELF=0` in `expedition/` (binaries live only under `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Every number below matches `STAGE_M2_VERDICT.json` (schema `m2-vacuity-radar-stage-m2b-v2`, generated `2026-12-01T20:54:18Z`, promoted seed **42**); corpus numbers match `dataset_manifest.json` (corpus SHA-256 `72e864ffb6d8e5bb8a5b865bcca3b5d7332915ec19e4b7858e80a0034731781f`).

## Data integrity (corpus v2, fail-closed)
- **1,915** examples · train/val/test = **637/639/639** · **143** track groups · genuine `real_audit_catch` Lean escapes **192/64/64** (track-group-stratified ~60/20/20, per-group catch cap 8) — v2 fixes both v1 Law-3 defects (positional prediction misalignment + val-only audit concentration).
- Zero track/file/content overlap across splits; deterministic rebuild; builder suite **14/14 ×3 `-I` PASS**.
- All slice metrics are **id-aligned**: `test_predictions_aligned.jsonl` (SHA-256 `dd7188cc8515e26fea6d405c44ca0c8bfbbc468433435a8c650ae29bb09977e7`) is re-derived ≤1e-4 by `t_live_metric_reproduction`, plus live INT8/FP32 id-for-id reproduction from the exported checkpoints. **Zero retraining in this seal.**

## Held-out test table (n=639 · obfuscated n=182 · real_audit_catch n=64 · real_clean n=211 · line-span n=428)

| Model | macro-F1 | macro-AUROC | obf recall | obf F1 | obf precision | audit recall (test, n=64) | audit F1 | clean FPR | line Top-3 | params |
|---|---|---|---|---|---|---|---|---|---|---|
| `B0_regex` | 0.4610 | 0.6981 | 0.1154 (keyword) | 0.1538 | 0.2308 | 0.6875 (keyword) | 0.4944 | 0.3318 | 0.8528 | — |
| `B1_tfidf_linear` | 0.5130 | 0.9703 | 0.5824 | 0.7186 | 0.9381 | 0.9844 | 0.9403 | 0.0332 | n/a | — |
| `B2_struct_mlp` | 0.4096 | 0.8442 | 0.2692 | 0.3131 | 0.3740 | 1.0000 | 0.6095 | 0.3886 | n/a | 141,133 |
| `M2_vacuity_radar` | **0.9109** | **0.9928** | **0.9451** | **0.8709** | 0.8075 | 0.9688 | 0.7425 | 0.1943 | **0.9907** | 667,215 |

Metric definitions (verbatim from verdict): macro-F1 over classes with test support; macro-AUROC one-vs-rest; slice recall = correct-class (`y_pred==y_true`); slice precision/F1 = correct-class TP vs `real_clean` false alarms (FPR-aware); B0 `keyword_recall` = class-conditional frozen null; line Top-3 over examples with spans (B1/B2 n/a: no learned line head). Seed val macro-F1: **42 → 0.9282 (promoted)**, 137 → 0.9142, 2026 → 0.8833. Train wall 35.95 s · feature extraction 5.4 s.

### Honest ablation notes
- M2 beats every baseline on macro-F1 (0.9109 vs B0 0.4610 / B1 0.5130 / B2 0.4096), macro-AUROC (0.9928), obfuscated F1 (0.8709) and line Top-3 (0.9907), and adds learned line-span + abstention heads.
- **Caveats (Law-3):** on the aligned real-audit slice B1 is stronger (F1 0.9403, precision 0.9000 vs M2 0.7425 / 0.6019) and has a far lower clean false-alarm rate (FPR 0.0332 vs 0.1943). M2's edge is synthetic/obfuscated vacuity + class-level tagging + line localization, not real-world Lean escape precision. Tier-0 Lean kernel checks remain the sole accept authority.

## Kill gates
- **KG-1 (lift): PARTIAL — `pass=false`, honestly recorded.** obf lift vs B0 frozen keyword null **+0.8297** (≥ +0.40 ✓) · obf recall 0.9451 ≥ 0.70 ✓ · **obf precision 0.8075 < 0.85 stretch ✗** · macro-F1 0.9109 ≥ B1 0.5130 ✓ · obf F1 0.8709 ≥ B1 0.7186 ✓ · line Top-3 0.9907 ≥ 0.65 ✓ · audit recall 0.9688 ≥ 0.50 ✓ · clean FPR 0.1943 ≤ 0.25 ✓. 6/7 sub-gates + lift pass; the precision stretch fails on held-out test.
- **Val-only threshold check (this seal; ZERO test tuning):** val predictions were not exported, so they were derived live, id-aligned, from the SHA-verified frozen INT8 checkpoint on the **val split only** (`scratch/m2_val_threshold_check.py`, zero retrain). Default shipped `t_suspect=0.50`: val obf **P 0.9574 / R 0.9278 / F1 0.9424**, val macro-F1 **0.9282** (= seed-42 selection metric). Sweeping tighter `p_vacuous` gates 0.55→0.95 raises val obf precision (0.9624→0.9759, already ≥0.85 at default) but **strictly lowers val macro-F1 at every step** (0.9258→0.9008). ⇒ **No tighter threshold buys precision without hurting val macro-F1**; the test obf-P 0.8075 shortfall is an honest generalization gap, not a calibration artifact. Verdict and shipped calibration left **unchanged**; KG-1 stays **PARTIAL (obf-F1 0.8709, lift +0.8297 vs B0, obf-P 0.8075 < 0.85 stretch)**.
- **KG-2 (footprint): PASS.** INT8 **0.6592 MiB** (≤4) · CPU p50 **3.06 ms** / p99 **7.23 ms** (≤15) · INT8↔FP32 max_abs_err **0.006188** (≤0.05) · label agreement **1.0** (≥0.98) · **0 GPU**.
- **KG-3 (verification/R5): PASS.** Shuffled-label null macro-F1 **0.0418** (<0.15, collapses) · CLI `--self-test` rc **0** · corrupted-SHA fail-closed rc **1** (manifest + SHA256SUMS + meta joint-swap all fail closed) · clean-vs-injected obfuscated V01/V05/V10 live CLI smoke in `test_vacuity_radar.py`.

## Abstention head (calibrated on val, shipped unchanged)
- CLEAN if `p_vacuous` ≤ **0.20**; SUSPECT if ≥ **0.50**; else UNCERTAIN (also UNCERTAIN if max-prob < **0.40**). `val_suspect_precision` **0.9774**; `val_clean_purity` null (no grid threshold reached 0.98 purity).

## Latency / size / SHA-256
- INT8 CPU p50 **3.0611 ms** / p99 **7.2306 ms** (verdict `latency_ms`).
- INT8 checkpoint `m2_radar_int8.pt`: **691,245 B = 0.6592 MiB**, per-channel weights-only symmetric INT8 (biases/norms FP32); FP32 reference `m2_radar_fp32.pt` 2,677,391 B.
- `SHA256SUMS` **6/6 OK** (`sha256sum -c`): `m2_radar_int8.pt` `26c613417b2dbb7a43e7083626c50d2b89ace781e72fa64e9eb7eac4177c713d` · `m2_radar_fp32.pt` `b0945fe9428b9fc797fd90a6bc1c67f92a88bc23d1cf1380c6a824389a8144e5` · `test_predictions_aligned.jsonl` `dd7188cc8515e26fea6d405c44ca0c8bfbbc468433435a8c650ae29bb09977e7` · `data/vacuity_corpus_v2.jsonl` `72e864ffb6d8e5bb8a5b865bcca3b5d7332915ec19e4b7858e80a0034731781f` · `model_manifest.json` + `config.json` (hashes in export `SHA256SUMS`).

## Verification commands (this seal — all PASS)
```
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B      test_build_vacuity_corpus.py   # 14/14, also -I -O -B and -I -B -W error
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B      test_vacuity_radar.py          # 15/15, also -I -O -B and -I -B -W error
PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan
(cd $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar && sha256sum -c SHA256SUMS)
```
Seal fix: `t_live_metric_reproduction` now reads `test_predictions_aligned.jsonl` (1,003,177 B) with an explicit bounded **8 MiB** call-site cap in `vi.safe_read_bytes` (`O_NOFOLLOW` + bounded read preserved), resolving `RuntimeError: input too large` against the 1 MB default. Radar suite re-run **15/15 ×3 `-I`** after this report rewrite; `audit-check --safety-scan` **status=PASS** (11 files, 0 safety/path findings, 0 bare asserts).

Advisory only: Tier-0 `aletheia audit-check` / `mutate` / `gate-v2` and Lean kernel checks remain the sole accept authority; the radar never vetoes or replaces them.
