All required files have been read. Here is the audit report.

# Independent Read-Only Audit Report

## 1. Verdict Summary

| Study | Verdict |
|---|---|
| `pr1_siliquant160/` | **PASS** |
| `pr2_siliquant161/` | **PASS_WITH_CAVEATS** (hygiene leaks in committed receipts: host mount path `/mnt/lpi58_gpu/...` and internal `LPI58` experiment/prereg IDs) |

---

## 2. Findings for `pr1_siliquant160/`

No BLOCKER or MAJOR findings. MINOR/NOTE only:

- **NOTE — Lean soundness surface is narrow but clean.** `lean/AffineBiasCert.lean:1-3` uses only `prelude` + `Init.Core`/`Init.Tactics`/`Init.Data.Int.Basic`; I read all 1,776 lines and found zero `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `partial`, `extern`, or `implemented_by`. `check.sh:36-44` independently re-scans the source for those tokens and fails closed. Public theorems are universally quantified over `Int`/`Nat`/`List` with non-vacuous hypotheses (e.g. the alignment guard `hAlign : 0 ≤ dot2 ew eb` at `AffineBiasCert.lean:1447` in `aligned_bias_error_strictly_inflates_normSq`), matching the guarded-claim discussion in `STUDY.md:36-39`. `lean/lake-manifest.json:3` has `"packages": []` — genuinely zero-dependency.
- **NOTE — Toolchain consistent.** `lean/lean-toolchain:1` = `leanprover/lean4:v4.36.0`, matching `STUDY.md:13` ("Lean 4.36.0"). Lockfiles contain no local paths or host metadata.
- **NOTE — Fail-closed verification everywhere.** Python uses `require()` raising `VerificationError` (`verify_affine_bias.py:37-40`); zero bare `assert` (also AST-enforced at `check.sh:94-97`). C11 uses `require_cond`/`die` (`src/affine_bias_cert.c:57-67`), no `assert.h`; all arithmetic is overflow-checked `__int128`. The benchmark loop (`affine_bias_cert.c:790-826`) perturbs input per iteration from a checksum, checks an invariant each iteration, and sinks into `volatile uint64_t sink` — not compiler-eliminable.
- **NOTE — Read-only default confirmed.** `verify_affine_bias.py:916-925`: writes only under explicit `--write`; otherwise validates `certificate.json` byte-for-byte against `--emit-json` output. `check.sh` never writes into the study tree (temp dir + `trap rm`, `check.sh:10-11`).
- **NOTE — Cross-language consistency.** `certificate.json` (23,159 bytes, `file_size_bytes` confirmed) matches the STUDY.md-claimed size and SHA-256 constant (`STUDY.md:48`); the same fixture constants appear verbatim in Python (`verify_affine_bias.py:230-258`) and C (`affine_bias_cert.c:399-430`). The 88-mutant suite (`verify_affine_bias.py:700-870`) covers 9 fault classes including trap hypotheses (unguarded bias floor, unrotated extremiser) with `require(rejected == total)` fail-closed (`verify_affine_bias.py:866-868`).
- **NOTE — Not independently verifiable read-only:** the measured metrics in `STUDY.md:44-49` (peak RSS, `leanchecker` RC, sink `9819031748243539668`, SHA-256 `b9039846...`) are claims about executions; the static artifacts are consistent with them but I could not recompute hashes without a shell.

---

## 3. Findings for `pr2_siliquant161/`

- **MINOR — Host filesystem path leak in committed receipt.** `receipts/strikeB_stage_3.json` contains three `png_path` values pointing at a container/host mount: `/mnt/lpi58_gpu/strikeB_receipts/eot_adv_vs_D1_box_2x2.png`, `.../eot_adv_vs_D5b_svd_rank_16.png` (both in lines 1-500, ≈ lines 77 and 134), and `.../v_ctrl_steer_benign.png` (≈ line 1678). This contradicts `STUDY.md:26`, which claims only "container default `--out-dir` paths were scrubbed", and the audit requirement of zero host paths.
- **MINOR — Internal experiment/track IDs in committed summary.** `receipts/strikeB_summary.json:2` = `"experiment_id": "EXP-LPI58-GPU"` and `strikeB_summary.json:20` = `"prereg_id": "PREREG-LPI58-GPU-STRIKEB-DEC13"`. The `LPI58` token looks like an internal track/queue identifier, conflicting with the `hygiene_note` in `prereg/prereg_strikeA.json:9` and `prereg/prereg_strikeB.json:11` ("internal queue IDs ... scrubbed"). Additionally, `run_strikeB_qwen4_genjutsu.py:3690` writes `"experiment_id": "qwen4-35b-a3b-live-control-plane-tomography"` and `prereg_id: "prereg-qwen4-35b-a3b-strikeB-2026-12-13"`, so the committed summary was not regenerated from the scrubbed script (or was hand-edited) — a provenance inconsistency.
- **NOTE — Otherwise strong.** Verifier is fail-closed throughout: `check()`/`check_close()` raise `VerificationError` (`python/verify_gpu_receipts.py:38-52`), zero bare asserts (AST-enforced at `check.sh:27-30`); strict RFC-8259 parsing with `parse_constant` rejecting `NaN`/`Infinity` (`verify_gpu_receipts.py:99-108`, `check.sh:44-54`); SHA-256 pinned for all 8 receipts plus bijective raw-H200 inverse hashes for the two NaN-normalised Strike A receipts (`verify_gpu_receipts.py:60-71, 117-131`); genuine leaf-to-headline recomputation (per-probe means, OCR row counts, 30/10 GDN-QSA weighting, NVML J/Wh/J-tok all recomputed from leaves, e.g. `verify_gpu_receipts.py:217-224, 279-300, 160-186`); 36-mutation suite covering SHA tamper, NaN injection, verdict smuggling, hidden witnesses, cliff sign flips (`verify_gpu_receipts.py:952-1040`). Falsifications are reported plainly (`STUDY.md:88-93` FALSIFIED for D2a/D2b/spectral-SVD, `:125` PARTIAL, `:139-146` SPLIT/FALSIFIED for B3b, `:148-150` steer 0/6), and Strike A's abort + NaN→null normalisation is disclosed (`STUDY.md:24-25`). NVML disclaimer present in `STUDY.md:151`, both prereg files (`:30`, `:64-66`), every receipt's `nvml` block, and both scripts (`NVML_DISCLAIMER`, e.g. `run_strikeA_qwen4_genjutsu.py:68-72`); verifier enforces it (`verify_gpu_receipts.py:143-147`). `WEIGHTS=0` stated in `STUDY.md:17` and `prereg_strikeA.json:31` / `prereg_strikeB.json:66`; `.gitignore:1-9` excludes `*.safetensors/*.gguf/*.bin/*.pt/*.pth` and receipt output dirs. No secrets, tokens, or AI-attribution strings found in any file read.

---

## 4. Checklist Verification Matrix

### pr1_siliquant160

| Check | Status | Evidence |
|---|---|---|
| No sorry/axiom/admit/native_decide/unsafe escapes in Lean | VERIFIED | `AffineBiasCert.lean:1-3,1776` (full read); re-scan `check.sh:36-44` |
| Pure core/Std, zero Mathlib/external imports | VERIFIED | `AffineBiasCert.lean:1-3`; `lake-manifest.json:3` `"packages": []` |
| No vacuous/tautological theorem statements | VERIFIED | e.g. `AffineBiasCert.lean:1447-1448` guard hypothesis; STUDY.md:36-39 matches proved guard |
| Neutral lockfiles, no host metadata | VERIFIED | `lean-toolchain:1`, `lakefile.toml:1-9`, `lake-manifest.json:1-6` |
| Toolchain version consistency | VERIFIED | `lean-toolchain:1` = `STUDY.md:13` (v4.36.0) |
| No hardcoded pass flags / dead loops in C11 | VERIFIED | `affine_bias_cert.c:790-826` volatile sink + per-iter invariant; `die`/`require_cond:57-67` |
| No bare assert (Python) / C assert for verification | VERIFIED | `verify_affine_bias.py:37-40` + `check.sh:94-97` AST gate; no `assert.h` in `affine_bias_cert.c:10-19` |
| Read-only default, explicit opt-in to write | VERIFIED | `verify_affine_bias.py:916-925` (`--write`); `check.sh` uses `mktemp` only |
| Integer/exact verification consistent across cert/Python/C/Lean | VERIFIED | `certificate.json` (721 lines) ↔ `verify_affine_bias.py:230-530` ↔ `affine_bias_cert.c:399-450` shared fixture; byte-parity enforced `check.sh:143-163` |
| STUDY.md honest scope/limitations | VERIFIED | `STUDY.md:70-74` explicit non-claims |
| Hygiene (no paths/secrets/IDs) | VERIFIED | all 10 files read; clean |

### pr2_siliquant161

| Check | Status | Evidence |
|---|---|---|
| Zero bare asserts, fail-closed non-zero exit | VERIFIED | `verify_gpu_receipts.py:38-52`; AST gate `check.sh:27-30`; all 3 files read |
| Genuine leaf-to-headline recomputation | VERIFIED | `verify_gpu_receipts.py:279-300, 217-224, 160-186, 435-470` |
| Mutation/negative tests cover meaningful failure modes | VERIFIED | 36 mutants incl. SHA flip, NaN injection, verdict smuggle, cliff sign flip `verify_gpu_receipts.py:952-1040` |
| Strict JSON (parse_constant, schema checks) | VERIFIED | `verify_gpu_receipts.py:99-108`; `check.sh:44-54` |
| SHA-256 + prereg integrity across prereg/receipts | VERIFIED | `verify_gpu_receipts.py:60-131` (8 receipt hashes + 2 raw inverse hashes); prereg PNG hashes match `prereg_strikeA.json:16-20` / `prereg_strikeB.json:14-18` |
| Honest falsification reporting, no goalpost moving | VERIFIED | `STUDY.md:24-25, 88-93, 125, 139-150` vs gates in `prereg_strikeB.json:58-93` |
| WEIGHTS=0, .gitignore blocks weights | VERIFIED | `STUDY.md:17`; `prereg_strikeA.json:31`; `.gitignore:1-9` |
| NVML disclaimer accurate (board-level, 10 Hz, non-wall-plug) | VERIFIED | `STUDY.md:151`; receipt `nvml_methodology_disclaimer` fields; `run_strikeA_qwen4_genjutsu.py:68-72, 176-184` trapezoidal 10 Hz |
| Zero host paths / internal IDs / secrets / AI attribution | CAVEAT | `/mnt/lpi58_gpu/...` png_path ×3 in `strikeB_stage_3.json`; `EXP-LPI58-GPU` / `PREREG-LPI58-GPU-STRIKEB-DEC13` in `strikeB_summary.json:2,20`; no secrets or AI-attribution strings found |