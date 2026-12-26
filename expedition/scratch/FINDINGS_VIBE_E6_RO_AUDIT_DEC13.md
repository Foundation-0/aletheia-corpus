# Blinded European RO Audit Digest (`VIBE-E6`, `vibe/mistral-large-4-0 --read-only`)
- **Date / Run:** 2026-12-13 | `cli=vibe`, `model=mistral-large-4-0`, `rc=0`, `118.0s`, `8` turns, `35` parallel `read_file` calls.
- **Staged Commits:** `Moissanite-Labs/siliquant#160` @ `877f9a9a` (10/10 files 100% read); `#161` @ `f12d8fa6` (16/16 files inspected).
- **Prompt / Log / Parsed:** `scratch/PROMPT_VIBE_E6_RO_AUDIT_DEC13.md` (blind check clean), `scratch/vibe_e6_ro_audit_dec13.log`, `scratch/vibe_e6_ro_audit_dec13_parsed.md`.

## Verdicts
- **`Moissanite-Labs/siliquant#160` (`studies/affine-bias-factorization-vctrl/`): `PASS`** (0 BLOCKER, 0 MAJOR, 0 MINOR).
- **`Moissanite-Labs/siliquant#161` (`studies/qwen4-35b-a3b-live-control-plane-tomography/`): `PASS_WITH_CAVEATS`** (0 BLOCKER, 0 MAJOR, 2 MINOR hygiene leaks in verbatim H200 receipts).

## PR #160 Verified Controls (All Clean)
- **Lean 4:** `lean/AffineBiasCert.lean:1-1776` pure `prelude`+`Init.*`, 0 `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/`partial`/Mathlib (`lake-manifest.json:3` `"packages": []`), non-vacuous guarded theorems (e.g. `:1447` `hAlign`), toolchain `v4.36.0` consistent (`lean-toolchain:1` = `STUDY.md:13`).
- **Python/C11/Docs:** 0 bare `assert`s (`verify_affine_bias.py:37-40`, `check.sh:94-97` AST gate, no `assert.h` in `affine_bias_cert.c:10-19`); overflow-checked `__int128` + non-hoistable `volatile uint64_t sink` (`affine_bias_cert.c:790-826`); read-only default (`--write` opt-in, `verify_affine_bias.py:916-925`); 88 mutants; honest scope (`STUDY.md:70-74`); 0 hygiene leaks.

## PR #161 Findings & Verified Controls
- **MINOR-1 (Container mount path leak):** `receipts/strikeB_stage_3.json:82,191,1643` retain `"png_path": "/mnt/lpi58_gpu/strikeB_receipts/{eot_adv_vs_D1_box_2x2,eot_adv_vs_D5b_svd_rank_16,v_ctrl_steer_benign}.png"` from verbatim H200 receipts (`STUDY.md:14,16`).
- **MINOR-2 (Internal queue/prereg IDs + script mismatch):** `receipts/strikeB_summary.json:2` (`"experiment_id": "EXP-LPI58-GPU"`) and `:23` (`"prereg_id": "PREREG-LPI58-GPU-STRIKEB-DEC13"`) retain internal `LPI58` IDs, diverging from scrubbed `prereg/prereg_strikeB.json:2,8` and `scripts/run_strikeB_qwen4_genjutsu.py:3672,3674`.
- **Verifier Integrity:** 0 bare `assert`s (`verify_gpu_receipts.py:38-52`, `check.sh:27-30`); strict RFC-8259 JSON (`parse_constant` rejects `NaN`/`Infinity`, `:99-108`); genuine leaf-to-headline recomputation (`:160-186,217-224,279-300`); 8 receipt SHA-256 + 2 raw-H200 inverse hashes (`:60-71,117-131`); 36-mutant suite (`:952-1040`).
- **Empirical Honesty & Hygiene:** Falsifications reported plainly (`STUDY.md:13,88-93,125,139-150`); `WEIGHTS=0` + `.gitignore:1-9`; NVML 10 Hz board-power disclaimer in `STUDY.md:137`, preregs, receipts, and scripts (`run_strikeA_qwen4_genjutsu.py:68-72`, enforced `verify_gpu_receipts.py:143-147`); 0 secrets or AI-attribution leaks.
- **Note:** Both MINOR items stem from committing Strike B receipts byte-for-byte verbatim (`STUDY.md:14`); fixable via bijective scrub+inverse-SHA-256 (matching Strike A) or explicit disclosure.
