# AUDIT-206-GPU-CLAUDE — Independent Cross-Family Verification of `Track S106` Phase 1B + Phase 2 Blind Held-Out RTX 3080 Gauntlet

- **Report ID:** `AUDIT-206-GPU-CLAUDE`
- **Date:** 2026-11-25
- **Target:** `track-s106-sphere-denom-pi-forces/gpu_eval/` (`10` frozen files, `0` subdirs; verified 10/10 SHA-256 unchanged pre/post following `#2865` strict kill-gate update)
- **External Collaborator Provenance:** Anthropic Claude Code (`claude 2.1.332`, `claude-opus-5-5`, `--effort medium`, session `e2107559-4ea1-4d8e-9cea-9b883eeb5368`, strict read-only `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk --permission-prompts none`, CPU-only `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** — All 10 frozen files verified intact pre/post (`REPORT_GPU_EVAL.md` §5 9/9 match disk), 3-mode `-I` verifier + R5 (`5/5`) + `aletheia audit-check` (`PASS`, 0 findings) pass cleanly, all 117/117 arms (`exact_bpw` max deviation `0.0`), inner digests, causal anti-snooping, and strict verdicts (`H1=FALSIFIED, H2a=FALSIFIED, H3a=PARTIAL, H3b=FALSIFIED, H3c=FALSIFIED, H4=FALSIFIED`) match from-scratch recomputation. Resolved `rt_err = 3.57e-13` as fp32 relative squared error (`3.569e-13`; max abs `2.7e-6`), and caught key technical nits (Layers 1–5 ALL drive `dc_max` up to `61.9` rather than Layer 1 alone; H4 omitted `Q4_K_M@16` and flipped pilot Hodge/pow07 flags; report §1/§2/§3 minor prose discrepancies; none change any strict verdict).

---

# S106 GPU Eval Audit: **VERIFIED_WITH_NITS**

The bundle checks out. All files are intact, every hash and `exact_bpw` value reproduces exactly, there's no sign of snooping, and the report's **strict** verdict column matches my from-scratch reading of the prereg: H1 **FALSIFIED**, H2a **FALSIFIED**, H3a **PARTIAL**, H3b **FALSIFIED**, H3c **FALSIFIED**, H4 **FALSIFIED**. Layer 1 reproduces to the decimal. The problems are in code-vs-prereg leniency and some report wording. None of them changes a verdict, but nit 1 below is the one that matters most.

## 1. Integrity (before and after)

All 10 files were identical before and after: same SHA-256, bytes, lines and modes. There were 0 `__pycache__`/`.pyc` files and 0 `.safetensors/.bin/.pt` files.

| File | SHA-256 (first 16) | Bytes | Lines | Mode |
|---|---|---|---|---|
| `mlos_zone_b_gauntlet_receipt.json` | `d645834d0d8c596d` | 2627 | 91 | 600 |
| `mlos_zone_b_pilot_receipt.json` | `b5e57872f3fe1b5e` | 2630 | 91 | 600 |
| **`REPORT_GPU_EVAL.md`** | **`4dd2c659c9fdec60`** (full: `4dd2c659c9fdec600ab2640bed552ed3bbdff649fee35112601f92777390f393`) | 20853 | 176 | 644 |
| `s106_blind_gauntlet_results.json` | `ec49d4a76008e1ab` | 85198 | 1 | 600 |
| `s106_frozen_pilot_params.json` | `b075337a70367408` | 44105 | 1 | 600 |
| `s106_phase1b_pilot_lock.py` | `137c6a72be373df3` | 22329 | 523 | 644 |
| `s106_phase2_blind_gauntlet.py` | `f066f28b632e83a0` | 54421 | 1202 | 644 |
| `s106_quant_ops.py` | `9eebf4843f294f7d` | 33725 | 816 | 644 |
| `test_s106_gpu_eval_r5.py` | `17f24dc4afb19a5e` | 7341 | 161 | 644 |
| `verify_s106_gpu_eval.py` | `af45d8785ab3c687` | 22415 | 473 | 644 |

- **Report §5 hashes:** all 9 match the files on disk exactly, and so do the line, byte and mode columns.
- **Scratch files:** my `/tmp` files are deleted and the tests' temporary directories were cleaned up.
- **Unrelated changes:** files under `publish/exoplanets-frontier-audit-fixes/` were modified during the audit window. None of my commands touched that path, so it was a separate process.

## 2. Verifier, tests and audit CLI

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` |
|---|---|---|---|
| `verify_s106_gpu_eval.py` | rc=0, `S106_GPU_EVAL_OK arms=117` | rc=0 | rc=0 |
| `test_s106_gpu_eval_r5.py` | 5/5 OK | 5/5 OK | 5/5 OK |

- **Hygiene scan:** 0 bare `assert`, 0 `eval`/`exec`, 0 bidirectional/zero-width characters, 0 CRLF, 0 tabs, 0 `/home/` or `~/` paths. The only non-ASCII is typographic (`±`, `§°±×—∈≥`).
- **`aletheia audit-check`:** `status=PASS`, 10 files, 2 of 2 scripts passed, all finding counts 0, rc=0.
  - Note: `--scripts` takes greedy `nargs="*"`, so it swallows the target path if placed before the positional argument; verified cleanly with the path placed before `--scripts`.

## 3. Raw JSON audit (independent, without importing the verifier)

- **Hashes:** prereg `ac3e6211…` matches. `pilot_params_sha256` (`26a40bee…`), `result_sha256` (`dab0b4fd…`) and both receipts' `receipt_sha256` all recompute from canonical JSON with the digest field removed. Both JSON files on disk equal their canonical form plus a newline. The cross-file links all match: pilot file and inner hashes, `pilot_locked_utc`, seed, and the stdlib hash.
- **Timeline:** pilot start `10:57:58Z` → pilot lock `11:04:41Z` → pilot end `11:04:42Z` → gauntlet start `12:23:51Z` → gauntlet completed `13:26:23Z` → gauntlet end `13:26:25Z`.
  - **One ordering check fails literally:** the pilot receipt ends 1 s *after* `locked_utc`. That's expected, since the lock is written inside the run before the process exits, and it doesn't affect anti-snooping (there's a 79-minute gap before the gauntlet starts).
- **Anti-snooping:** `held_out_models_touched=[]`, and the pilot used only synthetic `N(0,1)` data plus `Qwen/Qwen2.5-0.5B`, with no overlap with the held-out models.
- **Hardware receipts:** both show `clean=true`, `anomalies=[]`, `exit=0`, Zone B, VRAM `0→0`, no throttling at start or end, the same profile hash, and 0 GPU processes.

## 4. Bit accounting

- **Integrity counts:** all 117 arms (`39 × 3`) have 0 syndrome errors, 0 out-of-bounds groups and 0 non-block diffs.
- **Model shapes:** layer counts, matrix counts and total weights computed from `config.json` match the JSON for all 3 models.
- **Formula:** `exact_bpw = payload + Σ16(m+n+1)/Σmn + codebook_bytes·8/total_weights`.
- **Result:** recomputation matches all 117 arms exactly (max deviation `0.0`).

| Arm (`Qwen2.5-3B`) | Payload | + row/col/RMS scales | + codebook | Expected | JSON |
|---|---|---|---|---|---|
| `p128_A16_3b` | `2.87403 + 0.125` | — | — | `2.99903` | `2.99903` ✓ |
| `sp_E8_lin_3b` | `2.96510` | `0.0107901` | `0` | `2.97589` | `2.97589` ✓ |
| `sp_A16_128_3b` | `2.96938` | `0.0107901` | `0` | `2.98017` | `2.98017` ✓ |
| `sp_s3_eq_leo_2b` | `2.0` | `0.0107901` | `0` | `2.01079` | `2.01079` ✓ |
| `sp_s3_eq_leo_25b` | `2.5` | `0.0107901` | `0` | `2.51079` | `2.51079` ✓ |
| `sp_CartLM_2b` | `2.0` | `0.0107901` | `0` | `2.01079` | `2.01079` ✓ |
| `sp_s3_kmeans_25b` | `2.5` | `0.0107901` | `5.9e-6` | `2.51080` | `2.5108` ✓ |

The row/col scale overhead is `0.02762 bpw` for `SmolLM2-360M` and `0.01410 bpw` for `Qwen2.5-1.5B`.

The Hodge 5-α search happens only in the encoder (the decoder uses `qa/use_s`), so it needs no side bits. Throughput ratios recompute correctly: GPU `2.5292 / 1.8661 = 1.355` ✓, CPU `1.111` ✓, L1-table `19.7×` ✓.

## 5. Verdicts, derived independently

| Hypothesis | Key raw evidence (`SmolLM2` / `1.5B` / `3B`) | JSON runner | Literal prereg (independent) | Verifier strict |
|---|---|---|---|---|
| **H1** | Best SphereMap arm vs p128: `−132%` / `−82%` / `−2940%` KL. B368 bpw saving `0.097` / `0.111` / `0.114` but KL doesn't match. $\rho$ recomputed: `(−0.435, −0.534)` / `(+0.332, +0.329)` / `(−0.164, −0.099)` | `F` | **`F`** | `F` |
| **H2a** | EQ loses KL to CartLM at `2.0 bpw` on `3/3` (kill gate fires). Gain over numerator-$\pi$ grid is `+0.85 dB` at `2.0 bpw`, `+2.2 dB` at `2.5 bpw` | `PARTIAL` | **`F`** | `F` |
| **H3a** | Typical-layer SNR `+0.25` on `3/3`. Heavy-layer best `+0.27` / `+0.37` / `+0.35 < 0.40` (fails `3/3`). KL `≥3%` at `≥2 SE` on `2/3` | `PARTIAL` | **`PARTIAL`** (KL-only) | `PARTIAL` |
| **H3b** | Significant KL win only for `SmolLM2 A16` (`+12.0%` / `+13.0%`); no significant gain on `1.5B` or `3B` | `PARTIAL` | **`F`** | `F` |
| **H3c @2.5b** | Yukawa ties or trails k-means on `SmolLM2` (Python `−16%`) and `1.5B`; full win on `3B` only | `PARTIAL` | **`F`** | `F` |
| **H4** | The best single arm (`sp_E8_pow07_3b`) beats both conjunction variants on `3/3`; never Pareto-better than `p128` | `F` | **`F`** | `F` |

## 6. Layer-1 diagnosis (CPU only, one tensor at a time from offline snapshot)

Loaded `model.layers.1.mlp.gate_proj.weight` (`11008×2048`, `bf16`) and reproduced the exact transform: 8 Sinkhorn iterations, FP16 `dr`/`dc`, then `H_64`.

| Metric | Measured | Report |
|---|---|---|
| Kurtosis raw → post | `25.891` → `3.064` | `25.9` → `3.06` ✓ |
| `dr` range | `[8.571e-5, 9.937e-2]`, `1159×` | ✓ (`1,160×`) |
| `dc` range | `[1.189e-2, 44.28]`, **`3725×`** | `44.3` ✓; report says `3,722×` (nit) |
| `dc_max²` | **`1960.8`** | `"1,962×"` (from rounded `44.3`; vs RMS column it's only `783×`) |
| Round-trip error | fp32 relative squared error **`3.569e-13`** (max abs `2.7e-6`); fp64 `1.3e-30` | `3.57e-13` ✓ |
| Single-layer KL | L0 `0.014` → **L1 `15.81`** | ✓ |

## 7. Nits and Discrepancies

1. **The runner's grader in `s106_phase2_blind_gauntlet.py` is more lenient than `PREREG_SPHERE_PI_FORCES_V1.md`** in several places:
   - Returns `PARTIAL` for H2a, H3b and H3c even though the kill gates fire.
   - H1 is graded `PARTIAL` if only P2 passes, while the prereg kill gate depends on P1 alone.
   - H1-P2 takes the larger of two $\rho$ statistics and needs only 2/3 models, whereas prereg says "each model".
   - The bpw-saving threshold is `0.099` rather than `0.10`.
   - H2a's pass condition uses `-0.15 dB` instead of the `0.10 dB` match criterion.
   - H3c grades only the `2.5b` arms, not the prereg's `2.0–2.5` range.
   - H4 averages the two corpora, uses `≥2/3` instead of "all 3", tests only `3b`, and has **no `Q4_K_M@16` control arm** even though prereg requires one.
   *(Frozen JSON holds the lenient verdicts; `REPORT_GPU_EVAL.md` §1 flags this openly and `verify_s106_gpu_eval.py::_strict_kill_gate_verdicts` corrects H2a, H3b, and H3c to `FALSIFIED`.)*
2. **The H4 conjunction contradicts locked pilot settings:** the pilot locked `h4_use_hodge=False, h4_use_pow07=True`, yet H4 is graded on `h4_sp_A16_128_hodge_3b` (Hodge on, no `pow07`). Falsified under either variant.
3. **Verifier gaps (`verify_s106_gpu_eval.py`):**
   - Never checks receipt timestamps against `locked_utc`.
   - `receipt_sha256` is only checked for 64-hex format, not recomputed.
   - Prereg SHA check is silently skipped if the default file path isn't found.
   - Strict H1 ignores the "match KL at `0.10 bpw` lower" path (no effect here).
4. **CS-08 leftovers, all under `1e-6 bpw`:**
   - Shell lookup tables, gain codebooks and Lloyd-Max levels aren't counted.
   - Codebooks are charged as FP16 (`2048*8`) but stored/used as FP32.
   - Codebook cost is spread over the whole model, while prereg wording says "over tensor size".
   - The `2.0-bpw` SphereMap/S³/CartLM arms actually sit at `2.011–2.028 bpw`.
5. **Report §2 overstates "single-layer culprit":** Layers 1–5 **each** independently push single-layer KL to `14.9–17.9`. `gate_proj` `dc_max` is `40.6` at layer 3, `42.4` at layer 4, and **`61.9` at layer 5**, all comparable to or larger than layer 1's `44.3`. The column-scale amplification mechanism holds; attributing it to Layer 1 alone does not.
6. **Report §2 numbers vs JSON:** `"WikiKL 15.6..21.4"` vs actual `15.18–20.65` (lattice) or `14.54–22.90` (all SphereMap arms); `"PPL > 5×10⁷"` vs min `2.1e7` (`3.6e7` lattice); `"p128 PPL 16.27"` vs JSON `16.298`.
7. **Report §1 H3b wording:** `SmolLM2` quoted `-12.1% / -13.3%` vs actual `-11.96% / -13.03%`; `1.5B` and `3B` sign convention flips relative to H3a (`3B A16` is `-0.07%` improvement, not `+0.07%`; `1.5B A16` Python `-4.6%` is improvement, not degradation).
8. **Other report details:** H2a §1 quotes `2.5b` SNR gains and omits `2.0b` `+0.85 dB` (`< +1.5 dB`); throughput script uses hardcoded-radius Hopf-Hex rather than locked Leopardi and reimplements `hampack`; `"3.0141 bpw"` for `CartLM-3b` is the `1.5B` value (`Smol=3.02762`, `3B=3.01079`); `9` of `39` arms per model are omitted from §3 tables. All `90` shown table rows match raw JSON with `0` mismatches at printed precision; base PPL, mJ/tok, counts, `3,754.8 s` duration, and `56→66 °C` envelope check out.
