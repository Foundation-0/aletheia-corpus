# VIBE-E7c Blinded European RO Audit — `Moissanite-Labs/siliquant#163`

- **Target:** `Moissanite-Labs/siliquant#163` (`feat/gemma4-26b-cross-arch-router-cliff-spectral-vctrl`, commit `2fa909ce444a9a6c70d040331bba8262e82363ac`, 11 added files)
- **Auditor / Run:** `vibe/mistral-large-4-0 --read-only` (`--thinking low --enabled-tools read_file --time-limit 300`, 0 bash tools, blinded prompt with 0 model/vendor/tier/CLI names, `50.3s`, `rc=0`, 11/11 files read with `wasTruncated=False`) + independent local `check.sh` / AST / arithmetic cross-check (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)
- **Blinded Vibe Verdict:** `PASS` | **Combined Verdict:** `MINOR_POLISH` (**0 BLOCKERs**; merge-safe as-is)

## 1. Empirical & Receipt Integrity
- **PASS (Core):** `SHA256SUMS` (`9/9` OK), `prereg_sha256` (`de5b90ba...`) chain across all 5 receipts, and prereg scorecard (`9/13 VERIFIED`, `3/13 FALSIFIED [G0b, G1c, G2c]`, `1/13 UNRUN_WALL_TIME_GUARD [G3c]`) reconcile honestly with zero post-hoc threshold shifting; executed-script hash (`a3856776...` vs prereg `b93c1462...`) and preflight param delta (`2,334`) are transparently disclosed.
- **MINOR_POLISH — `STUDY.md:66` vs `receipts/stageG1.json:695`:** `G1_rtr_only` Non-Emb effective BPW reads `15.9950` in `STUDY.md:66` vs `15.9949` in `receipts/stageG1.json:695` (and verifier recomputation).
- **MINOR_POLISH — `STUDY.md:130` vs `receipts/summary.json:13`:** NVML disclaimer is labeled `(verbatim from receipts)` at `STUDY.md:130` but omits `(trapezoidal integration over wall time)` and `overhead`, and inserts `system ` before `DRAM`.
- **MINOR_POLISH — `STUDY.md:3,74` vs `receipts/stageG0.json:200-202`:** Attributes `0.0422%` (all `routers_params = 10,901,760`) to "the thirty `router.proj` matrices alone" (`router_proj_params = 10,813,440` = `0.0419%`, used at `python/verify_gemma4_receipts.py:134`).

## 2. Verifier & 48-Mutant Integrity
- **PASS (Core):** `check.sh` passes end-to-end: `0` bare `assert`s (AST-verified), strict RFC-8259 JSON (`6/6`), 3-mode isolated parity (`-I -B` / `-I -O -B` / `-I -B -W error`), and `48/48` distinct mutants killed (`100.0%`).
- **MINOR_POLISH — `python/verify_gemma4_receipts.py:44,305-309`:** `EXPECTED_PREREG_SCRIPT_SHA256` is defined at line 44 but unused (line 307 only checks `HEX64_RE`).
- **MINOR_POLISH — `python/verify_gemma4_receipts.py:848-850`:** `M29_g2_d0_clean_ocr_drift_vs_g0` shifts `mean_erank` without shifting leaf `per_task` eranks, so it kills on `_verify_ocr_block` (line 483) before reaching the G2-vs-G0 cross-check (line 499).
- **MINOR_POLISH — `python/verify_gemma4_receipts.py:576-581`:** `summary.json["stageG3_highlights"]["max_adv_frob_ratio"]` is not cross-checked against `stageG3.json["max_adv_frob_ratio_all"]`.

## 3. Public Release Hygiene
- **PASS:** Across all 11 files: `0` internal workflow IDs (`LPI-*`/`EXP-*`/`SOP-*`/`S227`/`Track S*`/`CS-*`/`KG-*`/`AUDIT-*`), `0` local/mount paths (`/home/`, `/mnt/`, `/Users/`, `/root/`, `/tmp/`), `0` AI/CLI/harness names, `0` secrets, and `0` model weights (`public_model_publish_allowed = false`).
- **NOTE — `prereg/prereg.json:9`:** Untouched raw prereg retains public HF bucket URI `hf://buckets/ahrazzle/jobs-artifacts/striked_gemma4_receipts/` (and `run_striked_gemma4.py` at `STUDY.md:17`, `prereg/prereg.json:61`, `receipts/stageG0.json:213`, `receipts/summary.json:67`); benign public provenance, leave untouched to preserve SHA-256 chain.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/w13_e7c_audit/` unlocked (`chmod -R u+w`), purged, and `rmdir` verified.
