# Flagship #1 Publish Receipt: `ahrazzle/Silqing-2.0` & `Moissanite-Labs/silqing` PR #5

## 1. Hugging Face Release (`ahrazzle/Silqing-2.0`)
- **Model URL:** https://huggingface.co/ahrazzle/Silqing-2.0
- **Commit SHA:** `a876304691beb1c9758ba0e3c63c48ee9913ea15`
- **Visibility & Config:** `private = False`, `has_config = True`, `config.json` (`2,722` B, SHA-256 `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2`), `11` siblings (`9/9` manifest entries verified via `sha256sum -c SHA256SUMS`, plus `.gitattributes` and `SHA256SUMS`)
- **Live Hub Download Tracking:** `trackDownloads = true`, `untracked_banner = False`
- **Flagship Collection:** Registered in `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` (5 items total: `SiliQwen-2.0`, `SiliGemma-2.0`, `Silqing`, `SiliSphere`, `Silqing-2.0`)
- **v1 Status (`ahrazzle/Silqing`):** Verified `sha = 8102497a5f40966d0a48f156c46a94d22274e8ba`, `has_config = True`, `trackDownloads = true`
- **Archive & Staging Receipts:** `inkling2_formb.slqi` SHA-256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`; `silqing_verification_receipt.json` `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`; live HF `README.md` scan `0` internal IDs / `0` host leaks.

## 2. GitHub Companion PR (`Moissanite-Labs/silqing#5`)
- **PR URL:** https://github.com/Moissanite-Labs/silqing/pull/5 (non-draft, `silqing-2.0-release` -> `main`, supersedes `#2`, closes `#3` and `#4`)
- **Head Commit SHA (DCO signed-off):** `5381096`
- **CI & CodeQL Status (`7/7` GREEN):**
  - `CI/cpu-parity-and-hygiene` (Python `3.11`, `3.12`, `3.13`): `PASS`
  - `CodeQL/Analyze` (`actions`, `c-cpp`, `python`) + `CodeQL`: `PASS`
- **Local Pre-Push Verification:** `make compile-cpu compile-avx512`, `3x -I` bit-identical parity (`tests/test_silqing_cpu.py` + `verify_silqing.py --cpu-selftest` with `7` negative-control probes & `26` receipt-bound README tokens), `verify_silqing.py --check`, `make clean`, and `aletheia audit-check --safety-scan --include-host-hygiene` (`PASS`, `20` files, `0` leaks/findings).
- **Issue Comments Posted:**
  - `#4`: https://github.com/Moissanite-Labs/silqing/issues/4#issuecomment-7273006551
  - `#1` (Breakthrough Tracker): https://github.com/Moissanite-Labs/silqing/issues/1#issuecomment-7273007317
- **Workspace Cleanup:** Temporary PR clone removed cleanly.
