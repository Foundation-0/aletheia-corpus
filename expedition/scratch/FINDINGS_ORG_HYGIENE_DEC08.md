# Org Hygiene Surgical PR Fixes Receipt (2026-12-08)

- **Posture:** Strict H4 (`0` Claude), mandatory `apros` prose, `SOP-11b` non-destructive org PRs (`0` force-push, `0` HF/3rd-party pushes), `0` secrets/host paths, `PYCACHE=0`.

## 1. `Moissanite-Labs/siliquant#143` -> Stacked Fix PR `#145`
- **PR:** https://github.com/Moissanite-Labs/siliquant/pull/145 (`fix/pr143-host-paths-and-gguf-spec` -> `exp/gemma-27b-1e`, head `89a26d9e5c9cca74df70737da1f5c7365d7c54a0`, `MERGEABLE`, GHA `2/2` PASS).
- **#143 Comment:** https://github.com/Moissanite-Labs/siliquant/pull/143#issuecomment-7526056098 (links `#145` and summarizes verified binary GGUF v3 header facts).
- **Fixes (`notes/experimenter-m1-15b0964-2026-11-24.md`, `experiments/model-output-gemma-ball-2026-11-23/PREREG-1E-2026-11-24.md`):**
  - Redacted `L555` & `L576` macOS user-home paths to `<REBUILD_OUT_DIR>`; fixed `L118` `PPL(base)=7.2990`, `L360-361` `hEBG128:b496s16` PPL `7.4886`/`3.8841`, and `L273/412/512` + `PREREG-1E:148` `file:Q4_0@16` tilt `0.207` combined SE (`0.000728/sqrt(0.002470^2+0.002512^2)`).
  - Replaced false fork/layout text (`L545-585`): `7fe450e19` is vanilla upstream `llama.cpp` v0.5.0; `49.09 GiB` GGUF has `0` packed BG128 blocks and `434` unpacked `F16` linears (`248` attn `7.63 GiB` + `186` FFN `40.05 GiB`) + `1` `Q8_0` (`1.39 GiB`, text-only `vocab=262208`) + `373` `F32` norms (`5.17 MiB`), belonging in Standard Stack (vs `~14.82 GiB` packed); `hA16BG128:b560s16` uses `p=0.25` diagonal imatrix scaling (`0` Hadamard), `128` weights/ball, `560` code bits/ball, and `-9.47` SE / `-42.40%` vs matched `file:Q4_K_M-imat@16` (`ngl 4`); queued HF card fixes (drop `.gitattributes` from `SHA256SUMS`, `license: gemma`, Unsloth KV note).
- **Checks:** `aletheia audit-check --safety-scan` PASS on both modified files (`0` leaks/paths); `3x -I -B` PASS (`test_analyze.py` 12/12, `test_results_receipts.py` 1/1, `site/test_build_hub.py` 12/12, `site/build_hub.py --check`, `checks/{plan_before_data,claim_ledger,number_trace}.py` byte-identical; `test_run.py` lacks `gguf` in local venv -> 19/21 pass).

## 2. `Foundation-0/gravity` `D5` Law-4 Caveat -> PR `#32`
- **PR:** https://github.com/Foundation-0/gravity/pull/32 (`docs/readme-kids1000-law4-caveat` -> `main`, head `726a39b5261e842fb4e45a837708f63fbadd6f28`, `MERGEABLE`).
- **Fix (`README.md:L12`, `SHA256SUMS`):** Added out-of-sample disjoint KiDS-1000 `1 Mpc` (`KIDS_WL_ALL_1000KPC`) failure inline beside SPARC `d_s = 0.94 +/- 0.02`: `chi^2 = 75.5` for `(0.94, 1.25e-10)` (`74.95` at `1.253e-10`) vs `chi^2 = 31.5` for `(1.00, 1.18e-10)` (`31.66` at `1.179e-10`), `Delta chi^2 = +43.98`; updated `README.md` SHA-256 (`165a79c9d0c157da4de6f656fa6b8d9b51615ff458fd1868272c789ef86ebe8f`).
- **Checks:** `sha256sum -c SHA256SUMS` PASS; `aletheia audit-check --safety-scan` PASS (`README.md`, `SHA256SUMS`); `wave3_empirical_audit.py --check` `3x -I -B` byte-identical `CHECK OK` (`sha256_canonical=75f6df7cf8e64082a3d6097ddd4723b57ce87d75013d857f24447237b1856b93`).

## 3. `Foundation-0/0ld-ways#2` Triage -> Stacked Fix PR `#3`
- **PR:** https://github.com/Foundation-0/0ld-ways/pull/3 (`fix/pr2-check-yml-cya-gap-03` -> `bayan/exciting-einstein-fhbsz4`, head `36cf51bd7bb1b1d8eb3f83cc78d17d777a9d2b22`, `MERGEABLE`, GHA `3/3` PASS).
- **#2 Comment:** https://github.com/Foundation-0/0ld-ways/pull/2#issuecomment-7526083752 (links `#3` and notes unfilled PR template + unprotected `main`).
- **Fix (`.github/workflows/check.yml:38`):** Guarded `$TMP_DIR` deletion inside the `EXIT` trap using `${TMP_DIR:?}` (clears `CYA-GAP-03` `unguarded_rm_rf_variable`).
- **Checks:** `aletheia audit-check --safety-scan` PASS across all `154` files (`0` findings/leaks); `tools/oldways.py check` (`PASS 13 threads, 99 cases, 24 hypotheses`) byte-identical & `tools/test_oldways.py` `46/46` OK across `3x -I -B`. Note: live HF card/SHA256SUMS push for Gemma-3-27B remains gated on PI sign-off.
