# Blinded European Independent Read-Only Audit — `VIBE-E39` (`Moissanite-Labs/siliquant#181`)

- **Audit ID:** `VIBE-E39-SILIQUANT-PR181-DEC14`
- **Date (UTC):** `2026-12-14 10:55Z`
- **Target PR:** [`Moissanite-Labs/siliquant#181`](https://github.com/Moissanite-Labs/siliquant/pull/181) (*Add SiliGoedel-V3.3 sleep consolidation and mean-centered FWHT ablation study (calibration-only Pass@4 41/80 vs K=2 mode sharpening)*)
- **Branch / Base / Head Commit:** `feat/siligoedel-v33-sleep-fwht` -> `main@065718fc48e6f0ecc0bd0b6cc5bf6a578a65fe69` | Head `6e9f98b17d679f5c806b002c7114130bd99169c8` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `13` added files, `+12,561` / `-0` lines, `507,650 B`, `WEIGHTS=0`)
- **Blinded Reviewer Harness:** `vibe` (`3.2.1`) / `mistral-large-4-0` invoked via canonical plugin `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --thinking low --timeout 360 --read-only` (`--enabled-tools read_file`, `--max-turns 48`, `--time-limit 360`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`)
- **Blinding Guarantee (`SOP-11`):** Zero model, vendor, tier, or CLI names, zero internal IDs (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`), and zero host paths in blinded prompt (`6,618 B`, SHA-256 `9495490b1b57c4342e4289b822e060c84ab4393a229ba9be262bb92d245e1266`, mechanically verified `0` leaks).
- **Resource Envelope (`K-06`):** `$0` cloud spend, `0` local GPU, `0` local `lake build`, `0` local PyTorch, `45.57 MiB` peak child RSS across all offline 3-mode Python parity and mutant checks (`0` `__pycache__`/`.pyc` artifacts).
- **Isolated Snapshot Lifecycle:** Exported exact `13` PR files from git commit `6e9f98b17d679f5c806b002c7114130bd99169c8` + `PR_181_BODY.md` (`14` files, `12,594` lines, `513,619 B`) into read-only (`chmod -R a-w`) `$HOME/.cache/aletheia-snaps/siliquant_pr181_audit/`, verified `0` git-blob-SHA mismatches vs GitHub PR API and `11/11 OK` `sha256sum -c SHA256SUMS`, then unlocked (`chmod -R u+w`) and purged completely post-verdict (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`). Zero edits to `Moissanite-Labs/siliquant` (`git status --porcelain` empty).
- **Live GitHub Actions CI Status (`gh pr checks 181 --repo Moissanite-Labs/siliquant`, checked `2026-12-14 10:49Z`):** **`12/12` GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `verify siligoedel v33 sleep fwht study / offline-verify`, `CI / cpu-parity-and-hygiene` (`3.11`/`3.12`/`3.13`), `CodeQL / Analyze (actions, c-cpp, python)` + `CodeQL`, `site hub check / hub-check`, and `3` sibling verifiers.

---

## 1. Verdict & Severity Summary

| Channel | Verdict | `BLOCKER (B)` | `MAJOR (M)` | `MINOR (m)` | `NIT (N)` | Notes |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`, RO)** | **`PASS_WITH_NITS`** | `0` | `0` | `0` | `3` | `20` `file_system.read_file` calls (`0` bash/write), **`14/14`** unique staged files read end-to-end (`100%` PR coverage + `PR_181_BODY.md`), `rc=0`, `114.3 s` elapsed (`110.20 s` internal span) |
| **Independent Offline Mechanical + Source Cross-Check** | **`PASS_WITH_MINOR`** | `0` | `0` | `1` | `2` | Caught Arm 1 covariance chunk count overstatement in `STUDY.md:12` (`189` vs actual `64` chunks at `run_v33_cloud_experiment.py:1546-1547`) + Arm 1 `pure_init_masked` ceiling omission in prose (`N2`) + unreceipted billing/25.3s provenance (`N3`); `45.57 MiB` peak RSS |
| **Combined `VIBE-E39` Adjudication** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`1`** | **`4`** | **Zero mathematical, statistical, verifier, Lean-axiom, or release-gate blockers.** `PARTIAL_HOLD_V32_FLAGSHIP` (`go_publish_hf=False`) is honestly enforced, `12/12` CI GREEN; safe to merge (recommend quick polish on `m1` & `N1` pre-merge or in immediate follow-up). |

---

## 2. Staged PR #181 File Manifest & Cryptographic Integrity (`13` PR Files + `PR_181_BODY.md`)

Every PR file was verified bit-exact against both commit `6e9f98b17d679f5c806b002c7114130bd99169c8` `git ls-tree` and GitHub PR #181 API blob SHA-1s (`blob_mismatches = 0`). Inside `studies/siligoedel-v33-sleep-fwht/`, `sha256sum -c SHA256SUMS` returned **`11/11 OK`** (`RC=0`, `0 B` stderr). All three sealed JSON receipts pass canonical self-seal verification bit-exact (`lean_eval_80_report.json` `receipt_sha256 = f5b7c5571631bcec8d37748bb43996696ed2c896a0493c22db80783c438b9c82`, `STAGE1_VERDICT.json` `receipt_sha256 = 7ee05b293b733aff5699f1d4d8c10ee0e3c7c30837129245e281327b54de778f` with `ensure_ascii=False`; `v33_cloud_receipt.json` `receipt_sha256 = 9139801bb3077b163dbb99d26e7c72115b9553f353b0ca71cf9db77e6728b430` with `ensure_ascii=True`).

| File Path | Mode | Lines | Bytes | Git Blob SHA-1 (12) | SHA-256 (16) | In `SHA256SUMS` | Blinded Read |
| --- | :---: | ---: | ---: | --- | --- | :---: | :---: |
| `.github/workflows/verify-siligoedel-v33-sleep-fwht.yml` | `100644` | `35` | `908` | `0a535d5c190d` | `f78805bfb4f78f37` | — | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/PREREG_SILIGOEDEL_V33.json` | `100644` | `123` | `5,225` | `9cc1c8430b90` | `0ed8bda75f68daac` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/SHA256SUMS` | `100644` | `11` | `983` | `e266eaad6782` | `ce6551adeef11574` | self | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/STUDY.md` | `100644` | `113` | `16,988` | `7c0869b1cf18` | `00e8dd7892ab29f9` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/check.sh` | `100755` | `28` | `750` | `5c7688a0ab63` | `630affa2fcce9de1` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/grade_v33_receipts.py` | `100755` | `739` | `32,622` | `79f742ea7a54` | `8b25259caabd65f7` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/receipts/STAGE1_VERDICT.json` | `100644` | `1,932` | `55,874` | `fa4801609326` | `5ead470a2b018d8c` | `OK` | Direct (`2x`, full) |
| `studies/siligoedel-v33-sleep-fwht/receipts/lean_eval_80_report.json` | `100644` | `518` | `15,386` | `c1986f9c4497` | `4545791dc095e1d5` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/receipts/v33_cloud_receipt.json` | `100644` | `1,521` | `50,647` | `beba7a793c26` | `b97d1c1a920650d2` | `OK` | Direct (`2x`, full) |
| `studies/siligoedel-v33-sleep-fwht/run_v33_cloud_experiment.py` | `100644` | `2,263` | `100,179` | `d0a6dc025387` | `3aaa07fc455551bf` | `OK` | Direct (`3x`, full) |
| `studies/siligoedel-v33-sleep-fwht/siligoedel_v32b_core.py` | `100644` | `4,026` | `169,774` | `92313be399c5` | `dbf4fe3385b98198` | `OK` | Direct (`3x`, full) |
| `studies/siligoedel-v33-sleep-fwht/siligoedel_v33_core.py` | `100644` | `700` | `31,343` | `ce3499126ab3` | `5e1360bb15a10333` | `OK` | Direct (`1x`, full) |
| `studies/siligoedel-v33-sleep-fwht/verify_study_cpu.py` | `100755` | `552` | `26,971` | `416dd337a985` | `24f32adb32b05488` | `OK` | Direct (`1x`, full) |
| `PR_181_BODY.md` *(staged PR description)* | `100444` | `33` | `5,969` | — | `bc76c6c3ed22e2a2` | — | Direct (`1x`, full) |

---

## 3. Exact Statistical & Causal Verification

### 3.1 Independent First-Principles Two-Sided Exact McNemar Check (`fractions.Fraction` / `math.comb`)

Formula: $p = \min\!\left(1,\; 2 \sum_{i=0}^{\min(b,c)} \binom{b+c}{i} / 2^{b+c}\right)$. All discordant counts were verified directly from `solved_record_ids` and `pass1_record_ids` in `lean_eval_80_report.json` (`lean_eval_80_report.json` and `STAGE1_VERDICT.json` match identically across all 4 arms).

| Comparison | Metric | Discordant (`+b / -c`) | Exact Rational | Decimal | `STUDY.md` / `STAGE1_VERDICT.json` | Match |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `Arm 1` vs `Arm 0` (`V3.2`) | `Pass@4` | `+6 / -2` | `37 / 128` | `0.28906250` | `0.2891` / `0.2890625` | `EXACT` |
| `Arm 1` vs `Arm 0` (`V3.2`) | `Pass@1` | `+3 / -4` | `1` | `1.00000000` | `1.0` / `1.0` | `EXACT` |
| `Arm 1` vs `Arm 2` (`Arm 2 ⊂ Arm 1`) | `Pass@4` | `+8 / -0` | `1 / 128` | `0.00781250` | `0.0078125` / `0.0078125` | `EXACT` |
| `Arm 2` vs `Arm 1` | `Pass@1` | `+15 / -7` | `35075 / 262144` | `0.13380051` | `0.1338` / `0.13380051` | `EXACT` |
| `Arm 1` vs `Arm 3` (`Arm 3 ⊂ Arm 1`) | `Pass@4` | `+8 / -0` | `1 / 128` | `0.00781250` | `0.0078125` / `0.0078125` | `EXACT` |
| `Arm 3` vs `Arm 1` | `Pass@1` | `+15 / -6` | `5135 / 65536` | `0.07835388` | `0.0784` / `0.07835388` | `EXACT` |
| `Arm 2` vs `Arm 3` | `Pass@4` | `+1 / -1` | `1` | `1.00000000` | `1.0` / `1.0` | `EXACT` |
| `Arm 2` vs `Arm 3` | `Pass@1` | `+0 / -1` | `1` | `1.00000000` | `1.0` / `1.0` | `EXACT` |

Subset containment verified directly: `Arm 2 ⊂ Arm 1` (`union = 41/80`), `Arm 3 ⊂ Arm 1` (`union = 41/80`). Every table entry in `STUDY.md` and `PR_181_BODY.md` — `Pass@1` (`19, 18, 26, 27 / 80`), `Pass@4` (`37, 41, 33, 33 / 80`), `Verified / 320` (`73, 75, 81, 81`), `Att / Solved` (`1.973, 1.829, 2.455, 2.455`), `p6` (`2/6, 2/6, 4/6, 4/6`), `Unique / 4` (`3.825 [11], 3.813 [12], 3.475 [28], 3.513 [27]`), greedy len (`361.7, 347.1, 184.4, 182.7 tok`), loops (`4, 3, 4, 3`), Schmitt (`38/7/0, 36/6/1, 116/22/2, 91/18/2`), all `5` per-module splits, all `7` error-code counts, all `4` held-out NLL/KLD columns + BF16 teacher, cold-reload `delta_max_abs = 0.0` (`52.89 / 52.92 / 52.69 s`), and all `10 Hz` NVML rows (`323.88 / 328.36 / 328.35 / 329.27 W`, `7825–7904` samples, `9.99 Hz`) — reconciles cleanly against the sealed JSON receipts.

### 3.2 Causal Ordering, Calibration-Drift Ratios & Release-Gate Honesty

- **Exact 5-Way Validation Ordering (`a = 0.05, g = 0.70`, centered $H_{c,V}$):** `USWS-MLP (0.679859, -0.000520) < Bilateral (0.680017, -0.000362) < V3.2 Anchor (0.680379) < RandSpecNull (0.680392, +0.000013) < USWS-Attn (0.680565, +0.000186)` — exact match with `v33_cloud_receipt.json` (`causal_controls_at_selected`).
- **Centered vs Uncentered Gain:** `-0.000520 / -0.000209 = 2.4880×` (documented `2.5×`).
- **Calibration-Drift Ratios (`RandSpecNull / WT-NREM`):**
  - Arm 1 (`a=0.05, g=0.70`, identical Frobenius `0.145722`): `0.014802 / 0.000079 = 187.3671×` (doc `187.4×`).
  - Arm 2 `nrem_1` (best nontrivial `a=0.02, g=0.85`): `0.001562 / 0.000007 = 223.1429×` (doc `223×`).
  - Arm 2 `nrem_2` (best nontrivial `a=0.05, g=0.75`): `0.011933 / 0.000072 = 165.7361×` (doc `166×`; note `nrem_2` selected identity `gamma=1.0` at `val_nll = 0.662117` while comparing `rand_spec_null_at_best_nontrivial` against `a=0.05, g=0.75`).
  - Max AC DC-leakage across Arm 2 NREM grid: `5.20417e-18` (rounds to `5.20e-18` at 3 sig figs); lossless `r = 32` adapter fold error `3.72529e-09` matches `r32_adapter_max_fold_err` (`r32_fold_logits_max_abs_diff = 0.15625` BF16 64-layer accumulation vs cold-reload `delta_max_abs = 0.0`).
- **Release Gate Honesty (`PARTIAL_HOLD_V32_FLAGSHIP`, `go_publish_hf = false`, `winning_arm = null`):** Strictly enforced against `PREREG_SILIGOEDEL_V33.json` (`SHA-256 = 0ed8bda75f68daac373fc7f5154914ce06e6ecdd4bd319ac24eb580d1f99381f`) with zero post-hoc threshold relaxation: Arm 1 cleared `Pass@4 >= 41` (`41/80`) but failed `verified_attempts >= 80` (`75/320`), `schmitt_fp == 0` (`1`, `621d8559ab99b99d`), and NLL ceilings (`numina_masked +0.000202`, `pure_init_masked +0.000027`); Arms 2 and 3 cleared `verified_attempts >= 80` (`81/320`) and all NLL ceilings but failed `Pass@4 >= 41` (`33/80`) and `schmitt_fp == 0` (`2`).

---

## 4. Independent Offline Mechanical Verification (`45.57 MiB` Peak RSS, `0` GPU, `0` `lake build`)

Executed directly on the read-only staged snapshot (`chmod -R a-w`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`):

1. **3-Mode Isolated Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `verify_study_cpu.py`: `RC = 0 / 0 / 0`, byte-identical `164 B` stdout, `0 B` stderr, `SHA-256 = 3ca11e0f7cc5263e...` (`hygiene=CLEAN, wt_q=EXACT, fwht64_q=EXACT, mcnemar_subset=EXACT_P_0.0078125, decision=PARTIAL_HOLD_V32_FLAGSHIP, mutants=12/12`).
   - `grade_v33_receipts.py --unit-selftest-only`: `RC = 0 / 0 / 0`, byte-identical `84 B` stdout, `0 B` stderr, `SHA-256 = 8b0ae267541fc2ce...` (`12/12 promote-gate + Schmitt audit boundaries verified`).
   - Full `bash check.sh`: `RC = 0`, `754 B` stdout, `0 B` stderr, `SHA-256 = 03f19abc2a1be5ef...`, `SILIGOEDEL_V33_CHECK_SH_3MODE_PASS=1`.
   - Peak child RSS: **`45.57 MiB`** (`<50 MiB`); `0` `__pycache__`/`.pyc` artifacts created.
2. **AST, Duplicate-Key, NVML & Hygiene Audit (`13/13` PR Files + `PR_181_BODY.md`):**
   - `0` bare `assert` statements across all `5` Python files (`739 + 2,263 + 4,026 + 700 + 552 = 8,280` lines).
   - `0` duplicate JSON keys across all `4` JSON files; `WEIGHTS=0`, `SYMLINKS=0`, `CRLF=0`.
   - `0` secrets/tokens, `0` `/home/<user>` or `/Users/<user>` paths, `0` AI/vendor/CLI names, `0` `EXP-*`/`LPI-*`/`SOP-*`/`VIBE-*`/`Track S*`/`CS-*`/`KG-*`/`AUDIT-*` IDs, `0` `TODO`/`FIXME`. (One minor internal directive comment noted at `N1`.)
   - Verbatim NVML energy disclaimer present in `PR_181_BODY.md` (`1x`), `STUDY.md:100` (`1x`), and `v33_cloud_receipt.json` (`5x`: top-level + all 4 arms).

---

## 5. Merged Findings & Nits (`0 BLOCKER / 0 MAJOR / 1 MINOR / 4 NIT`)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **m1** | **MINOR** | Mech | `STUDY.md:12` vs `run_v33_cloud_experiment.py:1546-1547` (and `L1618-1619`) | **Arm 1 covariance chunk count overstated in prose (`189` vs `64`):** `STUDY.md:12` states *"Using the `189`-chunk training-only corpus (`25.3 s` accumulation), we collected centered input activation covariances $H_{c,V}$ for the `192` LoRA adapters..."*, whereas `run_v33_cloud_experiment.py:1546-1547` passes `gram_cal_chunks = list(numina["cal_masked_chunks"][:32]) + list(pure_cal_masked["chunks"][:32])` (`64` chunks — `32` Numina + `32` Pure-Init, a strictly disjoint training-only subset of the `189`-chunk training pool; Arm 2 interleaved NREM similarly uses `48` chunks at `L1618-1619`). Disjointness (`0/0` held-out overlap) and all sealed receipts are unaffected, but `STUDY.md:12` should say "`64` chunks (`32` Numina + `32` Pure-Init) drawn from the `189`-chunk training-only corpus" for exact reproducibility. |
| **N1** | **NIT** | Blinded | `run_v33_cloud_experiment.py:1263` *(blinded report cited `:1339`)* vs `verify_study_cpu.py:275-287` | **Internal directive phrasing in code comment:** `# 1. Download live ahrazzle/SiliGoedel-V3.2@06726556 directly (PI Directive #70!)`. Not a secret, host path, or vendor name; missed by `verify_repo_hygiene()` because it scans only `STUDY.md` and JSON files and does not match `PI Directive`. Trivial to strip before or after merge. |
| **N2** | **NIT** | Mech *(also noted in Blinded §6)* | `STUDY.md:5`, `PR_181_BODY.md:5` vs `receipts/STAGE1_VERDICT.json` (`release_decision.arm_checks.Arm_V32_SNREM_USWS.no_nll_regression_vs_v32.details.pure_init_masked`) | **Second Arm 1 NLL ceiling miss omitted from summary sentence:** `STUDY.md:5` and `PR_181_BODY.md:5` cite Arm 1's `+0.000202` drift above the preregistered `V3.2` `Numina` masked NLL ceiling (`0.754073` vs `0.753871`), omitting that `pure_init_masked` also exceeded the preregistered ceiling by `+0.000027` (`0.352472` vs `0.352445`, `ok: false` in `STAGE1_VERDICT.json`, though beating cloud-reproduced `Arm 0` `0.352829`). Release decision (`PARTIAL_HOLD_V32_FLAGSHIP`) is unchanged and accurately sealed in JSON. |
| **N3** | **NIT** | Blinded + Mech | `STUDY.md:3,12,18`, `PR_181_BODY.md:1` vs `receipts/v33_cloud_receipt.json` | **Cloud billing / `25.3 s` Gram timing not serialized in JSON receipt:** `STUDY.md:18` cites job IDs (`6b1fa949cc12545d65692bf5`, `5,765 s`, `$4.0035`; aborted `6b1fa806cc12545d6569281c`, `83 s`, `$0.0576`; `$4.0611` total) and `STUDY.md:3,12` / `PR_181_BODY.md:1` cite `25.3 s` calibration accumulation time; `v33_cloud_receipt.json` stores `total_wall_seconds = 5743.02` and `arm1_snrem_usws_selection.selection_wall_seconds = 104.91` without breaking out container billing or Gram-pass wall time. Consistent (~22 s container overhead, Gram pass inside 104.91 s selection), merely unverified from committed JSON alone. |
| **N4** | **NIT** | Blinded | `grade_v33_receipts.py:402,410` *(blinded report cited `:361`)* vs `PREREG_SILIGOEDEL_V33.json:99-115` | **Additive promote gate `diversity_gate = bool(p4 > p1)`:** `grade_v33_receipts.py:402` enforces `Pass@4 > Pass@1` in addition to the 9 preregistered gates in `PREREG_SILIGOEDEL_V33.json`. Strictly additive (not a relaxation) and non-binding here since all three candidate arms satisfy `Pass@4 > Pass@1`. |

---

## 6. Post-Audit Cleanup Confirmation

- Read-only staged snapshot `$HOME/.cache/aletheia-snaps/siliquant_pr181_audit` unlocked (`chmod -R u+w`) and completely deleted (`SNAPSHOT_REMOVED_OK`).
- Parent directory `$HOME/.cache/aletheia-snaps` removed (`PARENT_DIR_REMOVED_OK`).
- Target repository checkout untouched (`git status --porcelain` empty, `HEAD = 6e9f98b17d679f5c806b002c7114130bd99169c8`).
