Closes #4.

## Summary

Reconciles the cross-repository test total across `STATUS.md`, `UPDATES/2026-11-19-wave1-4-update.md`, and `OUTREACH-PLAYBOOK.md` from `175/175` to the exact **`174/174` distinct tests** at the pinned 2026-11-19 commits, restores the `-dev` suffix on `llama-server 0.5.0-dev (build 11146, commit 7fe450e19)`, and adds an explicit reproducibility-pinning boundary note for the live `Qwen2.5-1.5B-Instruct` runs.

### Independently Verified Per-Repo Distinct Test Counts (at Pinned SHAs)

| Repository | Pinned Commit | Distinct Tests | Breakdown |
| --- | --- | --- | --- |
| `siliconcordat/mde` | `52ce017` | `26` | `19` (`tests/conformance.rs`) + `7` (`tests/real_corpus_conformance.rs`) |
| `siliconcordat/exo` | `9d52aa1` | `40` | `38` offline + `2` sibling-gated (`tests/test_vertical_stack.py`) |
| `siliconcordat/warp` | `28f5654` | `54` | `53` offline + `1` live-gated (`tests/test_live_llama_smoke.py`) |
| `siliconcordat/weft` | `3d66f07` | `40` | `34` test functions with `1` 7-case `@pytest.mark.parametrize` (`tests/test_slab_wire.py`) = `40` pytest items (`39` offline + `1` live-gated E6) |
| `siliconcordat/loom` | `0214e87` | `14` | `7` (`verify_math.py`) + `3` (`verify_convergences.py`) + `4` (`verify_lattice.py`) |
| **Total** | — | **`174`** | **`171` pass / `3` skip / `0` fail offline; `174` distinct tests total** |

Why `175` was off by one: `weft`'s `tests/test_experiments.py::test_e6_env_gate_skips_offline_and_verifies_when_enabled` is already one of the `40` collected pytest items. When `WEFT_LIVE_BASE_GGUF` is unset, it asserts `res["skipped"] is True` and passes inside the offline `40/40` run rather than skipping; counting it again as `+ 1/1 live` double-counted that 40th test.

### Changes
- **`STATUS.md`**
  - Updated `L2 weft` row from `40/40 offline + 1/1 live pytest` to `40/40 distinct pytest: 39 offline + 1 live-gated E6`.
  - Updated cross-layer milestone total from `175/175` to `174/174` distinct tests (`26 + 40 + 54 + 40 + 14`) with a transparent correction note explaining the E6 double-count and the `171 pass / 3 skip / 0 fail` offline tally.
  - Restored `llama-server 0.5.0-dev` (with build `11146`, commit `7fe450e19`) across the `warp`, `weft`, and zero-mock live milestone entries.
  - Added an explicit **Live-Run Reproducibility Pinning Boundary** bullet acknowledging that the 2026-11-19 Darwin arm64 live passes did not pin GGUF filename/SHA-256, quant label, backend flags, machine spec, or sampling parameters in `STATUS.md`, and designating those five fields as required pins for future live-server status entries.
- **`UPDATES/2026-11-19-wave1-4-update.md` & `OUTREACH-PLAYBOOK.md`**
  - Aligned all repeated `175/175` totals, `weft` `40/40 offline + 1/1 live E6` wording, and `llama-server 0.5.0` version strings to `174/174` distinct tests and `llama-server 0.5.0-dev` for full cross-file consistency.

### Verification
- Verified zero remaining `175` claims (outside the explicit correction footnote in `STATUS.md`) and zero `0.5.0` strings lacking `-dev` across the repository.
- Confirmed zero duplicate Markdown link URLs within `STATUS.md` and `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` across the entire repository (`9` files, `0` leaks, `0` CRLF, `0` safety findings, `0` `.github/workflows/` changes).
