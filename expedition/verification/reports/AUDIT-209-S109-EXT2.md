# AUDIT-209-S109-EXT2: Track S109 Dual External-CLI Audit (Auditor B)

- **Audit ID:** `AUDIT-209-S109-EXT` (`#3034`, Auditor B)
- **Date (UTC):** `2026-11-25`
- **Target:** `track-s109-minimal-medium-terracore/` (`13` files, `REPORT_S109_GPU_EVAL.md` SHA-256 `80091975df4df4cc720bd53f6851f3b3586096d9aa540bab859c792d54387ed0`)
- **Provenance:** `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --no-subagents --max-turns 14 --always-approve --no-memory --disallowed-tools search_replace`, hit turn cap immediately upon completing report output; coordinator post-check independently verified `13/13` SHA-256 unchanged), strictly read-only, CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`VERIFIED_WITH_NITS`** (`0` metric-changing defects; `2` documentation/wording nits)

---

## Verdict

**VERIFIED_WITH_NITS**

The three Zone-B receipts, the preserved `gpu_results_h9a/` baseline, and the Amendment-3 steelman runs match the report’s H9a–H9d verdicts. Metrics recomputed from the raw per-seed JSON agree with the quoted means, paired z-scores, and bootstrap intervals. Two documentation nits do not change those verdicts.

## Executive Summary

`PREREG-S109` and Amendments 1–3 hash-pin correctly in code, locked protocols, and on disk (`AMENDMENT3` = `e441b07a…`). Static audit is `PASS` (13 files, 0 leaks, 0 bare asserts, 0 `__pycache__`). The preflight embedded in that audit is `7/7 OK` in all three interpreter modes. All 13 track files have identical SHA-256 before and after this read-only pass. `WEIGHTS=0`.

Independent recomputation supports **H9a CONFIRMED** (with the report’s own CoT caveat), and **H9b, H9c, and H9d FALSIFIED**. Train/eval tuple overlap is 0/0 on every seed. TerraCore / monolithic parity in the stored ledgers is `P_total` 15,003,063 / 15,023,648 (`P_ratio` 0.9986) and `F_ratio` 0.9949.

## Static Gate, Preflight & Integrity Results

| Check | Result |
| :--- | :--- |
| Files | 13 regular files; 0 `__pycache__` / `*.pyc`; 0 weight artifacts; 0 `/home/` strings |
| Bare `assert` | 0 (the only hit is a comment in `s109_terracore_models.py:26`) |
| `aletheia audit-check --strict-ancestors --safety-scan --scripts s109_cpu_preflight.py` | `passed: true`. `files_scanned=13`, `bare_assert=0`, `crlf=0`, `leak=0`, `pycache=0`, `safety_findings=0`, `ancestors=0`, `r4_scripts_passed=1/1` |
| Preflight (`-I -B`, `-I -O -B`, `-I -B -W error`) | `Ran 7 tests … OK` each mode; stdout 0 bytes (SHA-256 `e3b0c442…`); stderr-only. Executed inside that audit’s R4 script runner on the aletheia-gpu interpreter |
| Pre = post SHA-256 | 13/13 unchanged |

Pre/post digests:

| File | SHA-256 |
| :--- | :--- |
| `track-s109-minimal-medium-terracore/s109_terracore_models.py` | `ab963170f550f46ebb72f5cf5f24c8f3f5b5928e0d36d865f5c295d78862a48e` |
| `track-s109-minimal-medium-terracore/s109_train_eval.py` | `e6c76deca5b3d5a99993ee2a777c15d75c0f6cc28b7c103d9786a24062ea9ff2` |
| `track-s109-minimal-medium-terracore/s109_cpu_preflight.py` | `6dadcea166e4bba0379aab9db10139d6a0c69c37bc75a807c3f31ec41c6fe46c` |
| `track-s109-minimal-medium-terracore/REPORT_S109_GPU_EVAL.md` | `80091975df4df4cc720bd53f6851f3b3586096d9aa540bab859c792d54387ed0` |
| `track-s109-minimal-medium-terracore/mlos_zone_b_s109_h9a.json` | `12493f817dd96ec16894f205b8272f951d234853ae0af4e13c4a8a987e39e6b7` |
| `track-s109-minimal-medium-terracore/mlos_zone_b_s109_h9a_v2.json` | `a2a4aee5d255b6a765aeee8534d7648173737ef98a9cdb5c7cf7348dff4bb38b` |
| `track-s109-minimal-medium-terracore/mlos_zone_b_s109_terracore.json` | `585fa3e330013d877aefc9bbbd178787dcebd0c03346635b5700ad1c4e49e2d7` |
| `track-s109-minimal-medium-terracore/gpu_results_h9a/s109_gpu_full_results.json` | `552dd6a17ddb06db637f5e4b7ca190e5422f4e9ece2ac1f261e6dc0a4dce5c0f` |
| `track-s109-minimal-medium-terracore/gpu_results_h9a/s109_locked_protocol.json` | `4fb82022200f81e25ac29e93a44557ea7fe1b6b228bf8b8ae999c2346fe50502` |
| `track-s109-minimal-medium-terracore/gpu_results_h9a_v2/s109_gpu_full_results.json` | `d5fb96a2cbfc3672c8e615e2a657d481c71b213949ee1058772c6e411c606874` |
| `track-s109-minimal-medium-terracore/gpu_results_h9a_v2/s109_locked_protocol.json` | `07efb689c87c46a1d2b676398f0274e87a01c41e07b66359cd3e8523` |
| `track-s109-minimal-medium-terracore/gpu_results_terracore/s109_gpu_full_results.json` | `fcdad643b01a7554533ea7d5c40d684fca7ac1c63d2453fc8ef27aeb74b5d6a4` |
| `track-s109-minimal-medium-terracore/gpu_results_terracore/s109_locked_protocol.json` | `3cdc06f18e16f0bd90e7a024148b2e95f2cb7708fcfbb67d7be6ac574a7cc31c` |

Prereg pins (file bytes vs `s109_terracore_models.py:41–44` and the v2/terracore protocols): parent `1ca8a38f…`, Amendment 1 `6f3d1e0b…`, Amendment 2 `faf22506…`, Amendment 3 `e441b07a97205f857a65f1b232b373cdcdc60fa6526d044d5c6fef856761e70e`. The preserved `gpu_results_h9a/` protocol correctly has no Amendment-3 field.

## Code & Protocol Review (Defects vs Nits with file:line citations)

**No metric-changing defects.**

Implemented as specified:

- Stop-gradient: Stage-2 Core is frozen and SHA-pinned; `ans_logits.detach()` feeds `ext_out`; a Core grad raises (`s109_train_eval.py:614–634`, `s109_terracore_models.py:504–508`, `819–838`).
- Bingham two-sided ReLU and Y∈{0, 0.25, 0.5, 0.75, 1}, plus Hodge QR split vs matched-rank NoHodge (`s109_terracore_models.py:295–428`).
- Non-antipodal Hopf `phi_r = π(r+1)/(2R+1)`, `loop_emb * 0.02`, causal last-non-pad pooling (`s109_terracore_models.py:58–61`, `489`, `511–559`).
- `MHPlate` cross-attention: `ir_len+1` queries, separate IR and residual heads (`s109_terracore_models.py:609–645`).
- Arm A teacher-forces the intermediate for the first half of steps, then uses its own prediction; eval passes `teacher_inter=None`. Arm A′ and Arm B share the backbone with `use_cot_conditioning=False` (`s109_train_eval.py:257–260`, `s109_terracore_models.py:758–789`).
- Tuple split is SHA-256 bucketed; recorded overlap is `{regime1: 0, regime2: 0}` on all 9 seed records (`s109_terracore_models.py:167–177`, `s109_train_eval.py:1161–1169`).
- Stored ledgers: `P_mono=15,023,648`, `P_terra=15,003,063` (`P_core=10,576,934`, `P_ext_in=4,146,785`, `P_ext_out=272`, `P_audit=279,072`), `F_infer` 4,022,337,536 vs 4,002,016,288 (`F_ratio=0.9949`).

**Nit 1 — layer-index wording.** Amendment 3 and `REPORT_S109_GPU_EVAL.md` §3.3 say Arm A uses layers `0..3` then `4..6`. The code sets `split = n_layers // 2`, which for 7 layers is 3, so the first block is layers 0–2 and the second is 3–6 (`s109_terracore_models.py:779–788`). The run is still 2-step CoT. The index sentence is wrong.

**Nit 2 — “114 models” parenthesis.** Call graph is 6 trainings × 3 seeds = 18 for prototype H9a and 18 for H9a v2, plus terracore 26 × 3 = 78 (Stage-1 core+audit, Arm D-mono, and 6 yields × 4 plates) = **114**, and **18** `PlateSeamRouter`s on top (`s109_train_eval.py:1036–1091`, `1175–1222`). The report parenthesis adds the 18 routers inside the same “114” list (`REPORT_S109_GPU_EVAL.md:14`), which sums to 132 if those routers are counted as the same kind of training.

`weights_saved` is the integer `0` in every results and protocol JSON, not a JSON boolean. That matches `WEIGHTS=0`.

## Independent Raw JSON Recomputation vs Report Claims

Hardware: `clean_hardware_run=true` and `anomalies=[]` on all three MLOS receipts. Wall times 1,402.721 s + 1,956.129 s + 3,901.000 s = 7,259.85 s. `weights_saved=0` everywhere. `gpu_results_h9a/` has no Amendment-3 pin and its result SHA-256 is `187e348d19e2f78824dc63dc51bbd23dd291781cbf1f907b9e79c4fe6e14b282`.

**H9a v2 (CONFIRMED).** Arm A R1/R2 = 1.0000 / 0.998210 (per seed R2 0.998535, 0.996094, 1.0000). Arm B = 0.141601 / 0.071126. Paired A−B: R1 +0.8584, SE 0.0168, z +51.13, CI [+0.8301, +0.8882]; R2 +0.9271, SE 0.0058, z +160.40, CI [+0.9155, +0.9331]. Arm A′ = 0.151693 / 0.080404. A−A′ z = +30.85 (R1) and +540.16 (R2). A′−B is only +1.01 / +0.93 pp. Decompressor exact-string accuracy 0.001953 / **0.000** (0 of 6,144 Regime-II strings). Probe-LM 0.608846 / 0.043634 = **13.95×**. English vs deflate redundancy 3.467567 / 0.453431. The report’s CoT caveat matches these gaps.

**Prototype H9a (preserved).** Arm A 0.075683 / 0.068360; A′ 0.071289 / 0.068522; B 0.078125 / 0.064290. Decompressor byte/exact: R1 0.8451 / 0.00521, R2 0.7149 / 0.000. Probe-LM ratio 11.19×.

**H9b (FALSIFIED).** Native R1 at Y=1.00 is 0.296387 / 0.112305 / 0.043945, mean **0.150879** (±0.0754). Versus Arm A 1.0: delta −0.8491, z −11.26. Latency 0.2113 / 0.13093 ms = **1.614×**. VRAM 862.12 / 349.814 MiB = **2.46×**. IR exact match is 1.0 on English and Arabic for all 6 yield arms × 3 seeds.

**H9c (FALSIFIED).** Security flags hold: core SHA unchanged and zero-skip true on all 6×3 arms; CS21 leak triggered on 0/18; max leak above chance **+0.006836**. Best plate R2 is Y=0.25 mean **0.123047** vs Arm A 0.998210: **−87.52 pp, z −18.05**. R2 latency 0.2129 / 0.2806 ms = **0.759×**. Audit faithfulness means span **0.1663–0.1815**. CB-1..CB-6 means match the report, including CB-6 0.052246 / 0.057617 / 0.043945 (mean 0.0513).

**H9d (FALSIFIED).** Active flux means 1.000, 0.1173, 0.0625, 0.0625, 0.000. Max Hodge orthogonality error **4.06e-3** (NoHodge **0.939**). Max Darboux intertwine error **3.37e-15**, rank 32, dark dim 448. Cocycle error ≤ **1.79e-7**; route accuracy 0.9995–1.000. Y=0.00 R2 0.1208 beats Y=0.50 0.1079 (paired z **−0.79**) with leak +0.0015 and Arabic §SWAP drop **−0.02 pp**. Y=0.50 vs NoHodge stream accuracy delta **−0.00163, z −0.47**. Seed 42: CB-5 hybrid 0.220703 vs symbolic 0.180176; Y=0 and Y=0.25 plate R2 both 0.218262 (Arabic 0.219238 and 0.217773); Y=0.25 flux on that seed 0.1643.

## Check Ledger

| # | Check | Status |
| :--- | :--- | :--- |
| 1 | 13-file pre/post SHA-256, WEIGHTS=0, 0 pycache, 0 `/home/` leaks, 0 bare asserts | Pass |
| 2 | `audit-check` strict + safety + R4 preflight | Pass (`7/7 ×3`) |
| 3 | Prereg SHA-256 pins including `e441b07a…` | Pass |
| 4 | Stop-grad, Bingham/Hodge, Hopf, `<EOS>`, `loop_emb` 0.02, MHPlate, Arm A/A′/B, 0% overlap, 15.0M parity | Pass (layer-index wording nit) |
| 5 | 3/3 clean MLOS, empty anomalies, h9a unmodified, weights 0 | Pass |
| 6 | H9a / H9b / H9c / H9d numbers and verdicts vs raw JSON | Pass |
| 7 | “114” parenthetical vs 114 model trainings + 18 routers | Nit only |

---

## Staging Delta Sign-Off (`AUDIT-209-STAGE-EXT`, `2026-11-25`)

- **Target:** `publish/aletheia-s109-minimal-medium-terracore` (`Foundation-0/aletheia`, branch `feat/evidence-track-s109-minimal-medium-terracore` @ `9630bcd3e58f878b33f5afa1ebc4e08ac69bb33d`, parent `origin/main @ 4924dbc9800b`)
- **Provenance:** `vibe 3.1.4` (`--model zai-glm-5-3 --trust --auto-approve --disabled-tools edit --disabled-tools write_file`), strictly read-only, CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt; all claims cross-verified against raw session journal `0000000000000001.jsonl` (`outcome: finished`). (Initial `zai-glm-5-3-flash` attempt confirmed `13/13` source + `4/4` `PREREG` byte-parity and `REPORT_S109_GPU_EVAL.md` lines prior to turn-budget switch; coordinator also directly verified `cmp -s` on `gpu_harnesses/s109_*.py`.)
- **Staging Verdict:** **`VERIFIED`** (`PASS`, **ready to push** as non-draft PR)

### Hygiene, DCO, Merge-Tree & `13 + 4` Source Parity
- `HEAD == 9630bcd3e58f878b33f5afa1ebc4e08ac69bb33d`, `git status --short` empty before & after, `Signed-off-by:` present (`DCO=1`), `0` `__pycache__` / `*.pyc` before & after.
- Strictly `21` additive files (`+5,509 / -0`) under `evidence/track-s109-minimal-medium-terracore/`, `0` off-track edits, `0` weights, `HOME_LEAKS=0`, `0` `AUDIT-*` tags inside track files, `0` bare `assert`s (AST across all `5` `.py` files).
- `git merge-tree --write-tree` **`RC=0`** vs `origin/main`, `origin/feat/evidence-track-s107-hypersphere-transformer`, and `origin/feat/evidence-track-s108-tokenizer-looping-bridge`.
- **`13/13` source files** (`10` root + `3` in `gpu_harnesses/`) and **`4/4` `PREREG_S109*.md` docs** match source track/notes byte-for-byte (`cmp -s`).

### Precision Nits Closure Review (`REPORT_S109_GPU_EVAL.md`)
- Line `14`: disambiguates `114` full neural model trainings (`18` + `18` + `78`) from `+ 18` `PlateSeamRouter` calibrations.
- Line `105`: clarifies `Arm A` `split = n_layers // 2 = 3` runs layers `0..2 -> 3..6` vs Amendment-3 prose `0..3 -> 4..6`.
- Lines `24, 107`: exact Seed-42 DPI recovery `93.98%` (`+3.8086 / +4.0527`, replacing rounded `94.1%`).
- Lines `9, 89, 92–93, 120`: `CB-1` (`ir_pred[:,1] % 16`) vs `CB-2` converter-only control, VRAM steps `+15.6` to `+16.1 MiB` (mean `+15.8 MiB`), and `weights_saved = 0` attribution across `6` protocol/results JSONs.

### Stock Pure-Stdlib `/usr/bin/python3`, `twin-check` & `audit-check` Receipts
- `evidence/track-s109-minimal-medium-terracore/s109_terracore_audit.py --check s109_terracore_certificate.json`: **`RC=0` across `-I -B`, `-I -O -B`, `-I -B -W error`**, `193`-byte stdout bit-identical (`OK track-s109-minimal-medium-terracore models=114 routers=18 H9a=CONFIRMED H9b=FALSIFIED H9c=FALSIFIED H9d=FALSIFIED cert_sha256=32c8eb5b...`).
- `test_s109_terracore_audit_r5.py`: **`10/10 OK ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0`, `0` stdout bytes.
- CI `evidence-tracks` contract: **`43/43`** `evidence/*/*_certificate.json` PASS (`1` `*_audit.py` each, `multi=0`, all `--check RC=0`).
- `tests/run_all.py`: **`180/180 OK ×3 -I`** (`13/13` mutants killed, `100.0%`).
- `aletheia twin-check --json`: `aletheia.cites_known_audits = OK` (`unknown=0`; only pre-existing cave sync drift).
- `aletheia audit-check . --json`: `passed=true` (`533` files, `194` `.py`, `0` leaks/CRLF/pycache/bare_asserts/unseeded).
- External strict venv `aletheia audit-check .../evidence/track-s109-minimal-medium-terracore --strict-ancestors --safety-scan --scripts s109_terracore_audit.py test_s109_terracore_audit_r5.py --json`: **`passed=true`**, **`r4_scripts_passed=2/2`**, `leak_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0` (`9` dirs).
