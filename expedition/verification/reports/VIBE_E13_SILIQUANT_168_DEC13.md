# Blinded Adversarial Audit Report — `Moissanite-Labs/siliquant#168` (`VIBE-E13`)

- **Target PR:** `Moissanite-Labs/siliquant#168` (`feat/sleep-consolidation-nanbeige43-part2b`)
- **Audited Commit:** `52c913d98b299a08653cfe3bc48f1c7a71e80dd1`
- **Target Scope:** `studies/sleep-consolidation-nanbeige43-part2b/` (16 files, 15 in `SHA256SUMS`) + `.github/workflows/sleep-consolidation-part2b-ci.yml`
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` invoked via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` against an isolated `chmod -R a-w` snapshot (`$HOME/.cache/aletheia-snaps/sq168_audit/`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
  - **Blinded Prompt Hygiene:** Verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks prior to launch.
  - **Execution Telemetry:** `rc=0`, `elapsed=105.4s`, `28` `file_system.read_file` tool calls across `6` turns, `0` bash/write calls.
  - **Snapshot Teardown:** `chmod -R u+w`, `rm -rf`, and `rmdir` completed and verified (`$HOME/.cache/aletheia-snaps` removed).
- **Overall Verdict:** **`PASS WITH NITS`** (Blinded reviewer: `PASS WITH NITS`, 0 blockers; combined mechanical receipt cross-check confirms all 9 preregistered gates, emergent finding, cryptographic receipts, mutation suite, and CI/CodeQL are 100% sound, while surfacing **13 non-gate transcription mismatches** in secondary `STUDY.md` table/prose cells that are strongly recommended to patch in a 1-commit doc fix before merge).

---

## 1. GitHub Actions CI & CodeQL Status

Verified via `gh pr checks 168 -R Moissanite-Labs/siliquant` and `gh pr view 168`: **`12/12` `COMPLETED / SUCCESS`**, `state: OPEN`, `mergeStateStatus: CLEAN`, `0` failing / `0` cancelled / `0` pending.

| Workflow | Check Name | Status / Conclusion |
| --- | --- | --- |
| `Verify Sleep-Consolidation Nanbeige4.3-3B Part 2B Study` | `3-Mode Isolated Receipt Verification & AST Mutation Suite` | `COMPLETED / SUCCESS` (37s) |
| `CodeQL` | `Analyze (python)` | `COMPLETED / SUCCESS` (1m44s) |
| `CodeQL` | `Analyze (c-cpp)` | `COMPLETED / SUCCESS` (1m27s) |
| `CodeQL` | `Analyze (actions)` | `COMPLETED / SUCCESS` (42s) |
| `CodeQL` | `CodeQL` (summary gate) | `COMPLETED / SUCCESS` (2s) |
| `CI` | `cpu-parity-and-hygiene (3.11 / 3.12 / 3.13)` | `COMPLETED / SUCCESS` (29s / 22s / 18s) |
| `Verify BF16 TBE & bf16x Codec Study` | `CPU + ASan/UBSan + 3-Mode Python Parity` | `COMPLETED / SUCCESS` (21s) |
| `Verify Gemma Ball Runner, Analyzer & Integrity Checks` | `Gemma Ball Tests & Repo Checks (3x -I -B)` | `COMPLETED / SUCCESS` (1m11s) |
| `Verify H8-D Commutator Fix, Top-2% G&A Allocator & CW(3840,100) Study` | `3x Isolated Python Parity (-I -B / -I -O -B / -I -B -W error)` | `COMPLETED / SUCCESS` (27s) |
| `site hub check` | `hub-check` | `COMPLETED / SUCCESS` (9s) |

---

## 2. Gate-by-Gate & Emergent Finding Verification

Both the blinded `vibe/mistral-large-4-0` audit and independent exact recomputation directly against the five sealed JSON receipts (`stage_p0_parity.json`, `stage_p2_rem_ladder.json`, `stage_p1c_uncapped_rtn.json`, `stage_p1c_pcwsc_uncapped.json`, `stage_p3_braid.json`) confirm **10/10 exact matches** on every preregistered gate and the emergent finding:

| Gate / Condition | Verdict | `STUDY.md` Claim | Raw Sealed Receipt Evidence | Recomputed Check | Status |
| --- | --- | --- | --- | --- | --- |
| `P0_parity` | **VERIFIED** | `WT2 PPL=31.7334`, `9/16`, `Hol=5.341537`, `DreamAmp=0.571383`, `AdvAmp=0.366706`, `cos=0.014497`, `gen_cond=3987.656`, `orth_leak=4.10e-8`, `min_k_eff=64/64`, `5/5 AM-GM max_r=0.8173` | `stage_p0_parity.json`: `wt2_ppl=31.7334`, `n_correct=9`, `holonomy=5.341537`, `dream=0.571383`, `adv=0.366706`, `cos=0.014497`, `gen_cond=3987.655518`, `max_v_rem_orth_leak=4.0978e-8`, `min_k_eff=64`; `stage_p1c_uncapped_rtn.json`: `max_r=0.81732916` | `gen_cond` rel diff `7.71e-6 <= 1e-3`; all tolerances satisfied | **MATCH** |
| `P2a_therapeutic_window` | **VERIFIED** | `eps*=0.30`, `PPL=31.2269`, `KLD=0.022246 <= 0.05`, `9/16`, `DreamAmp -9.58%`, `AdvAmp -10.71%` (mean `-10.14%`), beats `null_rand_rem_orth` (`DreamAmp +3.7%`, mean `7.45%`) and `null_rand_raw` (`KLD 0.0735`, `+7.8%`, `+4.2%`) | `stage_p2_rem_ladder.json`: `eps_star=0.3`, `rem_kld=0.022246`, `rem_prompts=9`, `dred=0.095815`, `ared=0.107064`, `mean=0.10144`; `orth`: `dred=-0.0372`, `mean=0.074533`; `raw`: `kld=0.073526`, `dred=-0.0781`, `ared=-0.0424` | `-9.58%`, `-10.71%`, `-10.14%` exact; `strict_5pct_pass=true` | **MATCH** |
| `P2b_live_overdose_cliff` | **VERIFIED** | `KLD 0.1391->0.3686->0.6864 (4.94x)->1.5312 (11.01x)`, `PPL 31.03->92.88 (2.93x)`, `7/16->2/16`, `AdvAmp -46.1%->+363.5%` | `stage_p2_rem_ladder.json`: `kld_at=0.139073/0.368595/0.686398/1.531171`, `ppl=31.0304->92.8776`, `prompts=7->2`, `adv=0.1976->1.699623` | `1.531171/0.139073=11.0098x`, `0.686398/0.139073=4.9355x`, `92.8776/31.7334=2.9268x`, `AdvAmp -46.12% -> +363.48%` | **MATCH** |
| `P1b_uncapped_3b_vs_hard_shy` | **PARTIAL** | All 4 Gibbs-free (`max_abs=1.4219 <= 1.45`); `wt_a5e-2_g0.35` `KLD=2.2396`, `PPL=120.91` beats base (`3.5907`) and Part-2 capped (`2.3375`) but not Hard-SHY (`1.6794 / 76.45`) | `stage_p1c_uncapped_rtn.json`: all 4 `global_max_abs=1.421875`; best `wt_a5e-2_g0.35` `kld=2.239585`, `ppl=120.905552` | `2.239585 < 2.28749` (Part-2 capped `- 0.05` margin), `> 1.6794` -> `PARTIAL` | **MATCH** |
| `torpor_freeze_anti_example` | **PARTIAL** | 3-bit passes (`2.2396 < 3.9491`; `2.4781 < 4.7758`); 4-bit fails BF16 KLD (`0.0503 > 0.0305`) while beating 4b RTN (`0.4583 < 0.4748`) | `stage_p1c_uncapped_rtn.json`: `best_3b=2.239585 < torpor_3b=3.949146`, `wt15=2.478078 < null_unif=4.775808`; `wt_s1_bf16=0.05031 > torp_4b_bf16=0.030472`, `wt_s1_4b_rtn=0.458336 < torp_4b_rtn=0.474819` | `torpor_3b_pass=True`, `torpor_4b_pass=False` -> `PARTIAL` | **MATCH** |
| `P1c_4b_pcwsc_drq` | **FALSIFIED** | `base` (`0.19454, 31.76, 8/16`) beats `wt_safe_1` (`0.20114, 32.51, 9/16`, `+0.00660`) and `torpor_4b` (`0.19651, 32.84, 11/16`) | `stage_p1c_pcwsc_uncapped.json`: `base=0.19454`, `wt_safe_1=0.201137`, `torpor_4b=0.196512` | `delta_wt_minus_base = +0.006597`, `wt > torpor` -> `FALSIFIED` | **MATCH** |
| `P1c_3b_pcwsc_drq` | **FALSIFIED** | `base` (`1.15698, 58.66, 2/16`) beats `best_wt_3b` (`1.66406, 93.50, 2/16`, `+0.50708`) and `torpor_3b` (`1.45222, 83.59, 2/16`, `+0.29524`) | `stage_p1c_pcwsc_uncapped.json`: `base=1.156981`, `best_wt_3b=1.664064`, `torpor_3b=1.452216` | `delta_wt_minus_base = +0.507083`, `wt > torpor` -> `FALSIFIED` | **MATCH** |
| `P3_braid` | **FALSIFIED** | `rel_frob=0.001580`, BF16 `0.070256 > 0.06` (`int=-0.002300`), 4b PC-WSC+DRQ `0.210010 > 0.194540` (`int=+0.006062`) | `stage_p3_braid.json`: `rel_frob_commutator=0.0015803`, `bf16_wr=0.070256`, `bf16_int=-0.0023`, `pc4_wr=0.21001`, `pc4_base=0.19454`, `pc4_int=+0.006062` | Fails both `bf16 <= 0.06` and `pc4_wr < pc4_base` -> `FALSIFIED` | **MATCH** |
| `zero_drift` | **VERIFIED** | `sha_after == sha_before == f013136a...1fdc415` | `stage_p3_braid.json`: `exact_bit_match=true`, both SHAs identical | Exact bit match across 154 decoder linear weights | **MATCH** |
| **Emergent** `rem_only(0.30) + 4b PC-WSC+DRQ` | Exploratory (framed as secondary signal) | `KLD 0.19735` (`+0.00281` vs `0.19454`), `PPL 31.8948`, `DreamAmp 0.5368 (-10.0% vs 0.5963)`, `AdvAmp 0.2564 (-3.6% vs 0.2661)` | `stage_p3_braid.json` `braid_4b_pcwsc_drq.rem_only`: `kld=0.197351`, `ppl=31.894836`, `dream=0.536773`, `adv=0.256405`; `base`: `kld=0.19454`, `dream=0.596297`, `adv=0.266052` | `+0.002811`, `-9.98%`, `-3.63%` — exact | **MATCH** |

Also verified exact: compute spend arithmetic (`1312*0.8/3600 = $0.291556`, `1269*0.8/3600 = $0.282000`, `1188*0.8/3600 = $0.264000`, productive `$0.573556`, total `$0.837556`), all Stage 1 & Stage 2 NVML telemetry fields (`61.438 W / 77.464 W / 15.97045 Wh / 9,276 samples`, `63.174 W / 79.080 W / 21.78540 Wh / 12,320 samples`), `462/462` fp16 Z-cache tensors, `667.4s` ONE-PASS PC-WSC+DRQ runtime, and all Stage P3 2x2 factorial table entries.

---

## 3. Verifier, Mutation Suite, Packaging & Leak Audit

- **`verify_sleep_part2b_receipts.py` (798 lines):** Fail-closed `require()` checks throughout, `0` bare `assert`s. Independently recomputes canonical preregistration SHA-256, all 5 receipt self-hashes, Stage-1 vs Stage-2 script SHAs (`3b837909...` vs `631bad91...`), Stage-2 cryptographic resume links, `eps*` selection, `best_wt_3b` selection, all 9 gate verdicts from raw metrics (never trusting stored verdict booleans), factorial interactions, spend arithmetic, NVML methodology disclaimer, and neutral-tree scan (`16` files checked).
- **`test_mutants.py` (532 lines):** Independently executed locally via `bash check.sh` on a writable temp copy across `-I -B`, `-I -O -B`, and `-I -B -W error`:
  - **`23/23` tamper fixtures (`100.0%` killed, `0` survivors):** Genuine single-field attacks, most resealed with valid `receipt_sha256` so only semantic verifier logic can catch them.
  - **`215/215` single-site AST mutants (`100.0%` killed, `0` survivors):** Genuine Compare/BoolOp inversions and boundary flips (`<` vs `<=`) killed via boundary oracles, clean study, and tamper fixtures.
  - Byte-identical JSON output confirmed across all 3 isolated Python modes.
- **Packaging & Hygiene:**
  - `15/15` `SHA256SUMS` entries pass `sha256sum -c SHA256SUMS` (covering all study files except `SHA256SUMS` itself).
  - `0` bare `assert`s across all 3 Python scripts.
  - `0` model weights or binary blobs committed; `0` `__pycache__` / `.pyc` artifacts.
  - `0` secrets, tokens, host `/home/` paths, internal tracking IDs, or assistant/vendor name leaks found across all 17 PR files (`Qwen4-35B-A3B` in `STUDY.md:137` is a public open-weight follow-on target model name, not a leak).

---

## 4. Security & Static-Analysis Findings

- **Deserialization & Execution:** All `6` `torch.load(...)` calls in `python/run_sleep_part2b.py` (lines `624, 636, 707, 1584, 2715, 3035`) explicitly enforce `weights_only=True`. No `pickle`, `yaml.load`, `subprocess`, `os.system`, or `eval`. The single `exec(code, ns)` at `python/test_mutants.py:40` executes only locally AST-mutated `verify_sleep_part2b_receipts.py` from `THIS_DIR` (test-harness only; no untrusted input). Atomic receipt writes use tmp+`fsync`+`os.replace`.
- **CI Workflow (`.github/workflows/sleep-consolidation-part2b-ci.yml`):** Both actions pinned to full 40-char commit SHAs (`actions/checkout@11d5960...`, `actions/setup-python@a26af69...`), least-privilege `permissions: contents: read`, `persist-credentials: false`, `timeout-minutes: 10`, clean working tree check (`test -z "$(git status --porcelain)"`), `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. CodeQL Python / C-C++ / Actions all `SUCCESS`.
- **Residual Security/Reproducibility Nit:** `python/run_sleep_part2b.py:3511-3517` calls `AutoTokenizer.from_pretrained(MODEL_ID, trust_remote_code=True)` and `AutoModelForCausalLM.from_pretrained(MODEL_ID, ..., trust_remote_code=True)` (and `hf_hub_download` at line `1506`) without a pinned HF `revision=` commit SHA. While the loaded tensor weights are cryptographically gated afterward by `weights_sha256_before` and the datasets by parquet SHA-256, remote Python modeling code executes prior to the weight check. Pinning `revision=` in a follow-on (or pre-merge) closes this residual supply-chain gap.

---

## 5. Prose & Framing Assessment (`STUDY.md`)

- **Voice & Honesty:** Direct, technically dense, British spelling (`orthogonalised`, `regulariser`, `quantisation`, `quantiser`), free of generic filler or boilerplate. All `3 FALSIFIED` and `2 PARTIAL` outcomes are highlighted prominently with mechanistic explanations. NVML power methodology disclaimer and model/split/probe scope limits are explicit.
- **Framing Nit (from blinded reviewer):** `rem_only(0.30) + 4b PC-WSC+DRQ` is accurately framed as one of "Two contrasting secondary signals" (`STUDY.md:104-107`) rather than a preregistered verdict; adding one explicit clause noting it is *exploratory / post-hoc* would make the preregistered-vs-exploratory boundary unmistakable.

---

## 6. Blockers

**None** for cryptographic integrity, gate correctness, verifier/mutant soundness, or CI/CodeQL security.

---

## 7. Nits & Strongly Recommended Pre-Merge Doc Fixes

### A. `STUDY.md` Secondary-Cell Transcription Discrepancies (13 non-gate cells — strongly recommended quick fix pre-merge)

None of these cells enter any preregistered gate classifier or change any verdict, but correcting them + refreshing the `STUDY.md` entry in `SHA256SUMS` ensures 100% verbatim receipt fidelity across every single table cell and prose number:

| Location (`STUDY.md`) | Row / Field | Current `STUDY.md` Value | Exact Sealed Receipt Value | Source |
| --- | --- | --- | --- | --- |
| Line `47` | `null_rand_rem_orth eps=0.30` Holonomy | `5.3534` | **`5.3436`** (`5.343623`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `48` | `null_rand_rem_orth eps=1.00` Holonomy | `5.3672` | **`5.3505`** (`5.350545`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `49` | `null_rand_rem_orth eps=2.00` Holonomy | `5.4460` | **`5.3682`** (`5.368240`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `50` | `null_rand_raw eps=0.30` Holonomy | `5.3834` | **`5.3967`** (`5.396654`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `51` | `null_rand_raw eps=1.00` Holonomy | `5.4480` | **`5.5155`** (`5.515546`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `52` | `null_rand_raw eps=2.00` Holonomy | `5.3847` | **`5.4911`** (`5.491127`) | `stage_p2_rem_ladder.json` *(caught by blinded reviewer)* |
| Line `67` | `wt_safe_1` 4-Bit RTN PPL | `0.45834 (35.12)` | **`0.45834 (35.80)`** (`35.798656`) | `stage_p1c_uncapped_rtn.json` `rtn_4b.wt_safe_1` |
| Line `67` | `wt_safe_1` 3-Bit RTN PPL & Prompts | `2.91735 (201.96, 1/16)` | **`2.91735 (251.75, 0/16)`** (`251.751608, 0/16`) | `stage_p1c_uncapped_rtn.json` `rtn_3b.wt_safe_1` |
| Line `68` | `torpor_freeze_4b` `global_max_abs` | `1.3850` | **`1.3828`** (`1.382812`) | `stage_p1c_uncapped_rtn.json` `bf16_arms.torpor_freeze_4b` |
| Line `70` & `89` | `best_wt_3b` (`wt_a5e-2_g0.35`) BF16 KLD | `0.67461` (L70) / `0.6746` (L89) | **`1.31885`** (`1.318849`; `1.3188` in L89) | `stage_p1c_uncapped_rtn.json` `uncapped_3b_curve.wt_a5e-2_g0.35.bf16_eval` |
| Line `72` | `wt_a1.5e-1_g0.35` BF16 KLD | `1.97049` | **`2.86693`** (`2.866928`) | `stage_p1c_uncapped_rtn.json` `uncapped_3b_curve.wt_a1.5e-1_g0.35.bf16_eval` |
| Line `73` | `torpor_freeze_3b` `global_max_abs` | `1.1961` | **`1.1953`** (`1.195312`) | `stage_p1c_uncapped_rtn.json` `bf16_arms.torpor_freeze_3b` |
| Line `74` | `null_unif(1.5e-1, 0.50)` `global_max_abs` | `1.3828` | **`0.8906`** (`0.890625`) | `stage_p1c_uncapped_rtn.json` `bf16_arms.null_unif_a1.5e-1_g0.50` |

### B. Other Non-Blocking Nits

1. **`python/run_sleep_part2b.py:1506,3511-3517`:** Pin explicit HF `revision=` commit SHAs on `from_pretrained(..., trust_remote_code=True)` and `hf_hub_download` (mitigated for weights/datasets by SHA-256 verification, but closes remote modeling-code supply-chain drift).
2. **`python/test_mutants.py:62-67` (`copy_study_tree`):** When `STUDY_DIR` is mounted/chmod'd read-only (`chmod -R a-w`), `shutil.copytree` preserves read-only mode bits on the temporary fixture tree, raising `PermissionError` at line `83` (`p.write_text(...)`). Adding a `u+w` pass on `dst` after `copytree` makes `check.sh` portable to read-only checkouts (passes cleanly on writable checkouts & CI).
3. **`STUDY.md:107`:** Optionally add "exploratory / not preregistered" explicitly alongside "secondary signals" for `rem_only(0.30) + 4b PC-WSC+DRQ`.
4. **`preregistration.json:96`:** Reference anchor `base_4b_pcwsc_drq_kld: 0.19311` vs live Part-2B `0.19454` is informational/unused by any gate (harmless).
