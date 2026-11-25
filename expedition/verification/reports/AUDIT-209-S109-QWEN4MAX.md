# AUDIT-209-S109-QWEN4MAX: Track S109 Dual External-CLI Audit (Auditor A)

- **Audit ID:** `AUDIT-209-S109-EXT` (`#3034`, Auditor A)
- **Date (UTC):** `2026-11-25`
- **Target:** `track-s109-minimal-medium-terracore/` (`13` files, `REPORT_S109_GPU_EVAL.md` SHA-256 `80091975df4df4cc720bd53f6851f3b3586096d9aa540bab859c792d54387ed0`)
- **Provenance:** `qwen 0.28.4` (`-m qwen4-max --advisor off --approval-mode yolo --exclude-tools edit write_file enter_worktree agent save_memory manage_memory`, session `bfed3e07-1df8-45fc-ad2d-39544de502e5`, resumed cleanly post `--max-wall-time 410` after `7/7 OK ×3` preflight), strictly read-only, CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`VERIFIED_WITH_NITS`** (`0` substantive defects; `N1–N7` minor wording/rounding/control nits)

---

## Verdict

**VERIFIED_WITH_NITS**

All integrity gates, preregistration pins, kill-gate verdicts, and headline statistics independently reproduce from the raw artifacts. No substantive defect invalidates any result; seven minor nits (wording/rounding/one degenerate control implementation) are listed below.

## Executive Summary

- **Zero mutations:** post-audit SHA-256 matches the pre-audit baseline for **13/13** files; exactly 13 files, **0** weight files, **0** `__pycache__`, **0** `/home/` leaks, **0** bare `assert`s; all 6 `gpu_results_*` files are `0o600`.
- **Gates green:** `aletheia audit-check --strict-ancestors --safety-scan --scripts` → `PASS` (exit 0); `s109_cpu_preflight.py` → **7/7 OK ×3** (`-I -B`, `-I -O -B`, `-I -B -W error`), exit 0, 0 volatile stdout bytes.
- **Pins exact:** all 4 prereg/amendment SHA-256 hashes match the on-disk specs, the report, `s109_terracore_models.py` constants, and the v2/terracore locked protocols + results. The preserved prototype `gpu_results_h9a/` legitimately pins only parent+AMD1+AMD2 (pre-Amendment-3 baseline, per AMD3 §5).
- **Verdicts supported:** `H9a` CONFIRMED (with honest CoT dissection), `H9b`/`H9c`/`H9d` FALSIFIED — every paired Δ/z/CI, the `15.0M` triple parity, the `114`-model count, and `3/3` clean Zone-B receipts reproduce exactly.

## Integrity, Gate & Preflight Verification

| Check | Result |
|---|---|
| Pre/post SHA-256 (13 files) | **13/13 match** (exit 0) |
| File inventory | 13 files; weights **0**; `__pycache__` **0**; symlinks 0 |
| `/home/` leaks / bare `assert` (AST) | **0 / 0** |
| `gpu_results_*` permissions | `0o600` (all 6) |
| `audit-check` (lean-gates-v2) | `passed:true, status:PASS`, exit **0**; `files_scanned:13, py:3, json:9`; `crlf:0, pycache:0, leak:0, bare_assert:0, syntax_error:0, json_error:0`; `r4_scripts_passed:1/1`; `ancestor_permission_findings:0` (6 dirs); `safety_findings:0`; `pinned_mismatch:0` |
| R4 stdout parity | `stdout_bit_identical:true`, 0 bytes in all 3 modes |
| Preflight `-I -B` | exit **0**, `Ran 7 tests … OK`, 0 stdout bytes |
| Preflight `-I -O -B` | exit **0**, `Ran 7 tests … OK`, 0 stdout bytes |
| Preflight `-I -B -W error` | exit **0**, `Ran 7 tests … OK`, 0 stdout bytes |
| Prereg file pins (4) | `[True, True, True, True]`; report + model constants contain all 4 |
| Result/protocol self-hash | `gpu_results_h9a` `187e348d…` ✓, `h9a_v2` `1f3c01d5…` ✓, `terracore` `7e5fce10…` ✓ (recomputed `result_sha256` + `protocol_sha256` all True) |

Note: preflight `test_07` uses a self-cleaning `tempfile.TemporaryDirectory` (transient only); post-audit hashes confirm no persistent repository/`/tmp` mutation.

## Code & Protocol Alignment Review

**Fidelity confirmed (source-inspected):**
- `ViscoplasticAsthenosphere`: `YIELD_SWEEP_VALUES=(0.0,0.25,0.5,0.75,1.0)` (`s109_terracore_models.py:49`); hard 96-bit cap `k≤32, 3bpw, k*bits≤96` (`:48,:365`); two-sided ReLU Bingham with `Y=1→r≡0`, `Y=0→pass-through`; QR-based orthogonal Poloidal/Toroidal Hodge split + matched-rank 75%-shared-span `NoHodge`; STE 3-bpw quantizer; `Y_0.50_NoHodge` ablation present.
- `SteelmanCore` (`RigidInnerCore`): non-antipodal clock `phi=π(r+1)/(2R+1)` (`:513`), `0.02`-scaled `loop_emb` (`:489`), `alpha_raw=-1.2`, causal last-non-pad `<EOS>` pooling, `h^(mid)` inter supervision `mid_idx=n_loops//2-1` (`:557`); SHA-256 freeze/pin + Stage-2 stop-grad (`s109_train_eval.py` raises on any Core grad / SHA drift).
- `MHPlate`: multi-head cross-attention (`ir_len+1` queries), `ext_out_head` takes **only** Core logits (`:619`); `verify_zero_skip_paths` gradient check (`:819`) → `max_skip_grad=0.0`.
- Arm A genuine 2-step CoT, **eval self-predicted** (`teacher_inter=None`, `s109_train_eval.py:212`), teacher-forced first 50% only (`:258`); Arm A'/B non-CoT; Stage-2 zero oracle-modifier labels; dataset SHA-256 partition → 0% tuple overlap, 6144/2048 split, all surfaces ≤128 B.

**Defects:** none substantive (D# — none).

**Nits:**
- **N1** `s109_train_eval.py:1268` — CB-1 "Identity Core" is implemented as `ir_pred[:,1] % 16`, a *constant* predictor (IR slot 1 is always `"("`), not the prereg's literal identity pass-through. It collapses to chance (0.0640) as claimed and CB-2 (frozen-random Core) carries the substantive converter-only control; no verdict impact.
- **N2** `s109_terracore_models.py:779` — CoT split is `n_layers//2 = 3` (layers 0..2 → inter, 3..6 → ans); report §3.3 / AMD3 prose says "layers 0..3 → 4..6". Off-by-one in prose only.
- **N3** Report §3.3 "94.1%" Seed-42 DPI recovery vs recomputed **93.98% (≈94.0%)**; 94.1% arises only from rounded-input arithmetic.
- **N4** Report §3.2 VRAM "+15.8 MiB increments" — actual steps 15.6–16.1 MiB (endpoints 689.7→768.9 correct).
- **N5** Report header "114 (3 seeds × 18 + 18 + 78 + 18 routers…)" — `114 = 18+18+78` **excludes** the 18 routers; the "3 seeds ×" prefix is redundant (18/18/78 are already 3-seed totals) and "+18 routers" inside the sum is misleading (18+18+78+18=132).
- **N6** `s109_cpu_preflight.py:54,66` — prereg-pin assertions are conditional on file existence (silent skip if notes absent); mitigated here by `--strict-ancestors` + independent hash verification.
- **N7** Report attributes `weights_saved==False` to Zone-B receipts; that field lives in results/protocols (verified `=0`), not the receipts. Post-run `gpu-lease held=false / 58 °C` and "0 GitHub pushes" are not verifiable from in-scope artifacts.

## Raw JSON Recomputation vs REPORT_S109_GPU_EVAL.md

All values below independently recomputed (stdlib; paired bootstrap reproduced with `Random(109)`, 2000 resamples, percentile `[50],[1949]`). **Every headline check PASS.**

| Metric | Recomputed | Report | ✓ |
|---|---|---|---|
| **H9a v2** Arm A R1/R2 | 1.0000 / 0.9982 | 1.0000 / 0.9982 | ✓ |
| Arm A′ R1/R2 | 0.1517 / 0.0804 | 0.1517 / 0.0804 | ✓ |
| Arm B R1/R2 | 0.1416 / 0.0711 | 0.1416 / 0.0711 | ✓ |
| A−B R1 Δ/SE/z/CI | +85.84 / 1.68 / +51.13 / [83.01,88.82] | same | ✓ |
| A−B R2 Δ/SE/z/CI | +92.71 / 0.58 / +160.40 / [91.55,93.31] | same | ✓ |
| A−A′ R1 / R2 z | +30.85 / +540.16 | +30.85 / +540.16 | ✓ |
| A′−B R1/R2 | +1.01 / +0.93 pp | +1.01 / +0.93 | ✓ |
| Decompressor R1 byte/exact | 0.8351 / 0.0020 | 83.51% / 0.20% | ✓ |
| Decompressor R2 byte/exact | 0.5582 / **0.0 (0/6144)** | 55.82% / 0.00% | ✓ |
| Probe-LM en/df bits/bit | 0.0436±0.0005 / 0.6088±0.0044 | same | ✓ |
| Probe-LM jump | **13.95×** | 13.95× | ✓ |
| Entropy H₂ en/df | 4.5324 / 7.5466 (Δ 3.468/0.453; 7.65×) | 4.532 / 7.547 | ✓ |
| Latency A R1/R2; VRAM | 0.2113 / 0.2129 ms; 862.1 MiB | same | ✓ |
| **H9a v1** A R1/R2 | 0.0757±0.0078 / 0.0684±0.0020 | 7.57% / 6.84% | ✓ |
| v1 A′ / B | 0.0713/0.0685 ; 0.0781/0.0643 | same | ✓ |
| v1 A−B R1/R2 | −0.24 / +0.41 pp | same | ✓ |
| v1 decomp / probe jump | 0.8451/0.0052, 0.7149/0.0 ; 11.19× | same | ✓ |
| **H9b** native R1 | 0.1509±0.0754 (seeds 29.64/11.23/4.39%) | same | ✓ |
| H9b Δ/z vs Arm A | −84.91 pp / −11.26 | same | ✓ |
| H9b speed / VRAM ratio | 1.614× / 2.46× (349.8 vs 862.1) | 1.614× / 2.46× | ✓ |
| MHPlate IR exact (en R1/R2 + ar, 3×6) | **all 1.0000** | 100.00% | ✓ |
| **H9c** best Arm D R2 (Y0.25) | 0.1230 vs 0.9982 → −87.52 pp / z −18.05 | same | ✓ |
| H9c R2 speed ratio | 0.759× (0.2806 vs 0.2129) | 0.759× | ✓ |
| Audit faith range / shifted / mono | 16.63–18.15% / 16.5–17.8% / 26.68% | same | ✓ |
| DPI recovery Y0.25 mean / Seed42 | 100% / 93.98% | 100% / 94.1% (N3) | ✓* |
| **H9d** flux Y0..1 / NoHodge | 1.000/0.1173/0.0625/0.0625/0.000 / 0.1562 | same | ✓ |
| Hodge orth max / NoHodge | ≤4.06e-3 / 0.9387 | ≤4.06e-3 / 0.939 | ✓ |
| Darboux rank/dark/err | 32 / 448 / ≤3.37e-15 | same | ✓ |
| Cocycle err / route | ≤1.79e-7 / 99.95–100% | same | ✓ |
| Y050−Y000 R2 / leak | −1.29 pp z−0.79 / −0.26 pp z−1.53 | same | ✓ |
| Y050−NoHodge stream / mixed | −0.16 pp z−0.47 / −0.16 pp z−0.51 | same | ✓ |
| Security flags (all Y) | SHA-unchanged True / skip True / leak False; max leak +0.0068; skip-grad 0.0 | same | ✓ |
| CB-1..CB-6 | 0.0640/0.0658/0.0618/0.0623&0.1108/0.1509&0.1230/0.0513 (all ≤ chance+5pp) | same | ✓ |
| **15.0M parity** P_mono / P_terra | 15,023,648 / 15,003,063 (ratio 0.9986) | same | ✓ |
| P_core/ext_in/ext_out/audit | 10,576,934 / 4,146,785 / 272 / 279,072 | same | ✓ |
| F_infer mono / terra (ratio) | 4,022,337,536 / 4,002,016,288 (0.9949) | same | ✓ |
| F_train mono / terra | 3.0892e15 / 3.0735e15 | same | ✓ |
| JSON `resource_ledger` vs analytic | all equal | — | ✓ |
| **Model count** | 18 (h9a) + 18 (v2) + 78 (terracore) = **114**; +18 routers, 72 plates, 0/18 CS21 leak | 114 | ✓ (N5) |
| **Zone-B receipts** | 3/3 `clean=True`, `anomalies=[]`, VRAM 0→0; sha pins match; 1402.721+1956.129+3901.000 = **7259.850 s** | 3/3, 7259.85 s | ✓ |

\* N3 rounding-path only. Coverage note: a few secondary disclosures (v1 inter-accs 25.5%/23.7%, Arm D-mono 0.2073 ms, Seed-42 Y0 Arabic 21.92%) were not separately reprinted but are consistent with the stored aggregates; all paired statistics, tables, and headline claims above were recomputed from per-seed raw values.

## Exact Verification Commands Executed

All commands exported `CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`; CPU-only, read-only, no `set -e`/`rm`/`cp`/`mv`/redirection; interpreter `.venvs/aletheia-gpu/bin/python -B`.

1. `sha256sum` of the 13 track files (baseline) + `wc -l` of the 3 `.py` files → exit 0.
2. `sha256sum` of the 4 `notes/…/PREREG_S109_*.md` specs → exit 0; all match report pins.
3. `python -B -m aletheia audit-check track-s109-minimal-medium-terracore --strict-ancestors --safety-scan --scripts s109_cpu_preflight.py --json` (PYTHONPATH=`publish/aletheia-fix-lean-gates-v2`) → exit 0, `PASS`.
4. `python -B -c` wrapper running `s109_cpu_preflight.py` in `-I -B`, `-I -O -B`, `-I -B -W error` → exit 0 each, 7/7 OK ×3, 0 stdout bytes.
5. `python -B -c` stdlib recomputation: 13-file post-SHA-256 (13/13), inventory/leaks/AST-asserts/modes, 4 prereg pins, 3 suite result/protocol self-hashes, 3 Zone-B receipts, H9a v1+v2 means/paired-z/CI/decomp/probe/entropy, H9b/H9c/H9d sweep+paired+security+Darboux+cocycle, analytic 15.0M parity vs JSON ledgers, 114-model breakdown, 13 headline PASS checks → exit 0.
6. `grep_search` for `/home/` leaks, bare asserts, and citation line numbers → 0 leaks / 0 asserts.

**Bottom line:** the track is internally consistent, prereg-faithful, and fully reproducible from its raw JSON; the four kill-gate verdicts stand. Remaining items are cosmetic/rounding nits (N1–N7), none affecting correctness of the reported science.
