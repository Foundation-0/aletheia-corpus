# VIBE-E14 Blinded European Read-Only Adversarial Audit — `Moissanite-Labs/siliquant#169`

- **Date (UTC):** `2026-12-13`
- **Target PR:** `Moissanite-Labs/siliquant#169` (`feat/inkling-2-mini-loop-rem-usws`, HEAD `6a8332d23ada3c19b3d2e769f028b7305747b384`, `OPEN`)
- **Scope:** `studies/inkling-2-mini-loop-rem-usws/` (14 sealed files + `.gitignore`) and `.github/workflows/inkling-2-mini-loop-rem-usws-ci.yml`
- **External Blinded Reviewer:** `vibe / mistral-large-4-0` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, 0 bash, 9 assistant turns, 36 parallel `read_file` tool events, `rc=0`, `89.6s` wall, isolated `chmod -R a-w` snapshot cleaned up post-verdict)
- **Independent Companion Verification:** Zero-shared-code Python stdlib exact reconciliation of every `STUDY.md` table cell, inline figure, SHA-256, NVML identity, cloud spend, leak scan, and full `check.sh` 3-mode parity + `24/24` mutant run
- **GitHub Actions & CodeQL CI Status:** **12/12 PASS** (`0` failing, `0` skipped, `0` pending)
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `5` warnings/nits)
- **Combined Audit Verdict:** **`PASS_WITH_RECOMMENDED_STUDY_MD_FIX`** — All 4 preregistered gates, `NO_GO` publish verdict, sealed receipts, verifier, `24/24` mutants, CI, and hygiene are **100% sound (`0` gate/code/security blockers)**; however, independent full-item reconciliation caught **1 factual prose transcription error in `STUDY.md:108`** (`1,769` recovery tokens vs actual `2,554` for `p12/p13/p16` or `3,458` across all 5 cut prompts) and **4 minor 1-ULP table rounding drifts in `STUDY.md:65, 66, 73`** that should be corrected (with `SHA256SUMS` resynced) before merge.

---

## 1. GitHub Actions CI & CodeQL Status (`gh pr checks 169 -R Moissanite-Labs/siliquant`)

All **12/12** checks passed on commit `6a8332d23ada3c19b3d2e769f028b7305747b384`:

| Workflow | Check | State |
| :--- | :--- | :---: |
| `Verify Inkling-2-Mini Looped-MoE REM & USWS Study` | `3-Mode Isolated Receipt Verification & AST Mutation Suite` | **PASS** |
| `CodeQL` | `CodeQL` | **PASS** |
| `CodeQL` | `Analyze (python)` | **PASS** |
| `CodeQL` | `Analyze (c-cpp)` | **PASS** |
| `CodeQL` | `Analyze (actions)` | **PASS** |
| `CI` | `cpu-parity-and-hygiene (3.11 / 3.12 / 3.13)` (3 checks) | **PASS** |
| `Verify H8-D Commutator Fix, Top-2% G&A Allocator & CW(3840,100) Study` | `3x Isolated Python Parity (-I -B / -I -O -B / -I -B -W error)` | **PASS** |
| `Verify BF16 TBE & bf16x Codec Study` | `CPU + ASan/UBSan + 3-Mode Python Parity` | **PASS** |
| `Verify Gemma Ball Runner, Analyzer & Integrity Checks` | `Gemma Ball Tests & Repo Checks (3x -I -B)` | **PASS** |
| `site hub check` | `hub-check` | **PASS** |

---

## 2. Findings Summary (Blinded Reviewer + Zero-Shared-Code Reconciliation)

### A. Recommended Fixes Before Merge (Transcription Drift in `STUDY.md` Only — Zero Impact on Receipts/Gates/`NO_GO`)

1. **[Factual Prose Transcription Error] `STUDY.md:108` — `1,769` recovery tokens does not exist in `receipts/stage_b2_schmitt_pac.json`:**
   - **Text in `STUDY.md:108`:** *"the controller caught all three stalled baseline prompts live (`p12`, `p13`, `p16`), cutting their pre-cutoff reasoning tokens from `4,931` to `2,850` (`-42.2%`), but because a black-box streaming CLI cannot inject a closing think-tag mid-stream, terminating the stream and issuing a second-turn answer recovery call added **`1,769`** recovery tokens (`+6.436%` net)."*
   - **Exact raw-receipt proof (`stage_b2_schmitt_pac.json`):**
     - `p12`: `base=1,542`, `pre_cutoff=787`, `recovery=521`, `live_total=1,308` (`-234`)
     - `p13`: `base=1,613`, `pre_cutoff=1,131`, `recovery=744`, `live_total=1,875` (`+262`)
     - `p16`: `base=1,776`, `pre_cutoff=932`, `recovery=1,289`, `live_total=2,221` (`+445`)
     - **Sum for `p12 + p13 + p16`:** `base = 4,931` (exact), `pre_cutoff = 2,850` (`-2,081`, `-42.20%`, exact), **`recovery_tokens = 2,554`** (NOT `1,769`), net `+473` on those 3 prompts.
     - **Sum across all 5 live-interrupted prompts (`p04: 556`, `p11: 348`, `p12: 521`, `p13: 744`, `p16: 1,289`):** `base = 6,558`, `pre_cutoff = 3,840`, **`recovery_tokens = 3,458`** (NOT `1,769`), net `+740`.
     - **Sum across all 20 prompts:** `13,876 -> 14,769` (`+893` tokens = `+6.436%` net).
     - `1,769` does not appear anywhere in `stage_b2_schmitt_pac.json`, matches no subset sum of `recovery_tokens`, and is internally inconsistent with `-2,081` pre-cutoff savings producing a net token increase (likely a typo dropping the `4` from `14,769`).
   - **Fix:** Replace `1,769` with `2,554` recovery tokens across those three prompts (and/or `3,458` across all five interrupted prompts, yielding `+893` / `+6.436%` net across all 20 prompts), and re-hash `STUDY.md` in `SHA256SUMS`.

2. **[4 Minor 1-ULP Table Rounding Drifts] `STUDY.md:65, 66, 73` (`Stage B1-2` Table):**
   - `STUDY.md:65` (`rem_full_eps_0p3`, `Rel dW`): printed `0.0490`; receipt `rel_frob_delta = 0.048947` -> rounds to **`0.0489`** (double-rounding `0.048947 -> 0.04895 -> 0.0490`).
   - `STUDY.md:65` (`rem_full_eps_0p3`, `AdvRed`): printed `-15.37%`; exact `(6.322672 - adv)/6.322672 = -15.375019%` (receipt `-0.15375`, `hf_job_stdout.log:65` `-0.1538`) -> rounds to **`-15.38%`**.
   - `STUDY.md:66` (`rem_full_eps_0p5`, `Rel dW`): printed `0.0816`; receipt `rel_frob_delta = 0.081549` -> rounds to **`0.0815`** (double-rounding).
   - `STUDY.md:73` (`rem_attn_plus_ctrl_no_router`, `Rel dW`): printed `0.0815`; receipt `rel_frob_delta = 0.081446` -> rounds to **`0.0814`** (double-rounding).

### B. Non-Blocking Warnings / Nits (Blinded Reviewer + Local Verification)

1. **`verify_inkling2_receipts.py` scope gap (Vibe Nit #3):** Verifier independently recomputes all gated quantities from raw arrays, but does not cross-check `STUDY.md` tables or prose claims — which is why `STUDY.md:108` (`1,769`) and the 4 table rounding drifts passed CI undetected.
2. **`STUDY.md:40` (Vibe Nit #2):** States pairwise co-activation Gini sits `5.5x` above uniform-routing null; exact 48-step mean ratio is `0.849875 / 0.149608 = 5.68x` (unweighted segment mean `5.62x`; per-segment `4.90x–5.88x`). Conservative understatement, non-blocking.
3. **`STUDY.md:3` (Vibe Nit #1):** `24.5B / 26.4B = 92.80%` vs stated `92.7%` (reflects rounded `~24.5B` over `~26.43B` exact total).
4. **`receipts/stage_b1_1_usws.json:151` (Vibe Nit #5):** `n_steps_fiedler_beats_null = 23` out of `48` steps (uniform-routing null Fiedler `rho_usws ~ 0.617` sits below `core_p1/p2/p3/post_loop`). `STUDY.md` accurately cites only `n_steps_fiedler_beats_random = 48/48` (`24/24` physical layers) per preregistration — no misstatement, worth noting for completeness.
5. **`STUDY.md:44, 46, 50`:** `pre_loop` (`0.5686` vs unrounded `per_step` mean `0.56865017 -> 0.5687`) and `core_p2` (`0.6351` vs unrounded `0.63515008 -> 0.6352`) reflect IEEE-754 round-half-to-even applied to the 5-decimal `by_pass_summary` values (`0.56865`, `0.63515`).
6. **`python/test_mutants.py:255, 281` (RO-tree edge case):** `shutil.copytree(study_dir, work)` preserves read-only file modes when executed against a `chmod -R a-w` checkout, throwing `PermissionError` in `m01_script_sha_tamper`. Normal writable checkouts and GitHub Actions pass `24/24` cleanly (`1.0` kill rate across `-I -B`, `-I -O -B`, `-I -B -W error`). Adding a `chmod u+w` pass on `work` makes it RO-checkout safe.
7. **`STUDY.md:90` (minor British spelling consistency):** Uses American `canceled` alongside British `totalled`, `dequantise`, `regularised`, `normalised`, and `sanitised`.
8. **`.github/workflows/inkling-2-mini-loop-rem-usws-ci.yml:48` (Vibe Nit #4):** Calls repo-level `site/build_hub.py --check` outside the study folder (confirmed **PASS** on live GitHub Actions `site hub check / hub-check` and `Verify Inkling-2-Mini ...`).

---

## 3. Gate-by-Gate & Numerical Reconciliation (100% Verified)

| Gate / Section | Preregistered Criterion | Sealed Receipt Exact Value | Verdict | Match? |
| :--- | :--- | :--- | :---: | :---: |
| **Gate 1 — Looped-MoE USWS** | `max_err <= 1e-8`, Fiedler beats rand `>=18/24` phys layers, `p1_p2_over_null > 1.0` | `max_err = 0.0` vs `Fraction(7, 2032)`, Fiedler beats rand **`48/48` steps (`24/24` phys layers)**, `mean_p1_p2_over_null = 0.543` (`0.61607 / 1.13525 = 0.54267`) | **FAIL** | **EXACT** (`run_b1:1765` confirms `half_cut = (16+12)//2 = 14` unstratified split) |
| **Gate 2 — Control-Plane REM** | At `eps*` (`WT2 KLD<=0.05`, `Concise KLD<=0.05`): `mean_supp > 0.05`, beats both nulls, zero-drift, experts untouched | `eps* = 0.50`: `WT2 KLD = 0.012245`, `Concise KLD = 0.038521`, `mean_supp = -0.009541` (`DreamRed = -1.6008%`, `AdvRed = -0.3074%`), trails `null_rand_rem_orth` (`+2.6080%`); zero-drift `(True, True)`; experts SHA unchanged (`93613470...`) | **FAIL** | **EXACT** (causal isolation confirmed: untouched `3,072` experts; router sign-flip `+0.87%`/`+0.79%` -> `-1.60%`; `loop_controllers_only` `1/8 -> 3/8` trap, `8/12 -> 9/12` concise, `14,155,776` params = `0.0536%`) |
| **Gate 3 — Overdose Cliff** | `KLD(1.5)/KLD(0.3) >= 2.0` OR `KLD(2.0)/KLD(0.3) >= 4.0` | `0.056487 / 0.007269 = 7.770945x`; `0.090807 / 0.007269 = 12.492365x` | **PASS** | **EXACT** |
| **Gate 4 — Schmitt-PAC (`$0` GPU)** | Clean FPR `<= 0.25`, `0` dwell violations, acc drop `<= 10.0 pp`, non-negative chatter cut vs mid | Clean FPR `0/4` (`0.0%`), `0` dwell violations (20 live + 20 replay; `ceil((0.50-0.26)/0.20) = 2`, `dwell_required = 3`), live acc `20/20 -> 20/20` (`0.0 pp`), stalls `3/20 -> 1/20` (`-66.7%`), chatter `5` vs `30` (`-83.33%`) and `18` (`-72.22%`), KV replay `-7.839%` (`p12 -61.73%`, `p13 -25.00%`, `p16 -48.91%`) | **PASS** | **EXACT** (except `STUDY.md:108` `1,769` prose typo noted in §2A) |
| **Checkpoint Release Gate** | Gate 2 PASS + accuracy + zero-drift for `ahrazzle/Inkling-2-Mini-LoopREM` | Gate 2 failed | **`NO_GO`** | **EXACT** |
| **NVML & Cloud Spend** | Real 10 Hz NVML + `<= $3.75` hard cap | `262,012.331 J / 3600 = 72.7812 Wh`, `/ 949.14 s = 276.052 W`, `/ 169,592 tok = 1.544957 J/tok` (`0.647267 tok/J`); final H200 `980 s` = `$1.3611`, 9-attempt cumulative `3,209.0 s` = `$2.9092 <= $3.75` | **PASS** | **EXACT** |

---

## 4. Verifier, Mutation Suite, Hygiene & Prose Audit

- **Integrity & Parity (`check.sh` on writable copy):**
  - `0` bare `assert`s across all 4 Python files (`ast.Assert` walk).
  - B2 pure-Python `--selftest`: **PASS**.
  - `sha256sum -c SHA256SUMS`: **`14/14` OK** (covers every study file except `.gitignore`).
  - `verify_inkling2_receipts.py` 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): **byte-identical**, independently recomputing `Fraction(7, 2032)`, `math.comb` macro-half, 48-step USWS counts, 12-layer cross-pass Hessian means, per-arm REM suppression, `eps*` selection, overdose ratios, cross-stage SHA-256 chain, NVML physical identities, Schmitt `min_dwell_theorem`, and all 4 gate verdicts + `NO_GO`.
  - `test_mutants.py` 3-mode parity: **`24/24` (`100%`) killed** (`18` receipt/preregistration tamper mutants + `6` AST verifier logic mutants proving non-vacuity), byte-identical across all 3 Python modes.
  - Bytecode cleanliness: `0` `__pycache__` / `.pyc` files.
- **Hygiene & Leak Scan (all 17 PR files):**
  - `0` secrets/API keys/tokens, `0` `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]` host paths, `0` internal tracking IDs (`SOP-*`/`EXP-*`/`LPI-*`/`CS-*`/`KG-*`/`AUDIT-*`/`Track S*`), `0` AI/vendor/assistant attribution leaks, `0` model weight files (`*.safetensors`/`*.bin`/`*.pt`/`*.gguf` only referenced in `.gitignore` and HF download log).
  - Note: `commandcode` appears in the filename `python/run_b2_schmitt_pac_commandcode.py` (and its manifest references in `SHA256SUMS`, `check.sh`, `preregistration.json`) as the runtime runner name; `STUDY.md` itself remains neutral ("black-box streaming CLI").
- **Prose Quality (`STUDY.md`):** Direct, disciplined, honest negative-result framing (locks Gate 1 & Gate 2 `FAIL` and `NO_GO` without post-hoc rationalization), clear NVML methodology disclaimer, strong causal isolation; only the `1,769` typo (L108), 4 double-rounded table cells (L65/66/73), and `canceled` (L90) need polish.

---

## 5. Blinded Reviewer Raw Trace Reference

- Blinded prompt (neutral, zero vendor/model/tier/CLI/internal-ID strings): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_BLINDED_SQ169_DEC13.md`
- Raw Vibe JSON transcript (`288,088 B`, `rc=0`, `89.6s`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E14_SQ169_RAW.json`
- Extracted Vibe final response (`5,369 B`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/VIBE_E14_FINAL_RESPONSE.md`
- Read-only snapshot `$HOME/.cache/aletheia-snaps/sq169_audit/` verified completely deleted (`chmod -R u+w && rm -rf`).
