# Flagship #2 Publish Receipt: `ahrazzle/SiliGemma-3.0` & `Moissanite-Labs/siligemma#7`

- **Status:** `PASS` (CPU-only, `0` GPU runs, `0` Claude, `0` internal IDs in public outputs)
- **HF Repo:** `https://huggingface.co/ahrazzle/SiliGemma-3.0` (`private: false`, `sha: eb8dabfd5d85eec4e47b48a56f5db4b94781531b`)
- **HF Live Checks:** `config=True`, `config_json=True`, `trackDownloads=True`, `untracked_banner=False`, `9/9 SHA256SUMS` + `.gitattributes` + `siligemma_verification_receipt.json` (`12` siblings total)
- **Primary Artifact:** `gemma4_e4b_farkas_v4.slgb` (`3,042,551,676 B`, SHA-256 `6cab2be2f0a6280e0b693a7edaa65e09a92502bb9ee1f5eb7f19a25a69886dd5`)
- **HF Collection:** `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008` (`6` items total, `ahrazzle/SiliGemma-3.0` added)
- **GitHub PR:** `https://github.com/Moissanite-Labs/siligemma/pull/7` (`siligemma-3.0-release` @ `fe33f3e15a5b9a15b29c99eb5025859f0c86fad4`, non-draft, closes `#6`, relates to `#1`)
- **CI & CodeQL:** `3/3` GREEN (`CodeQL/Analyze (actions)` 39s, `CodeQL` 3s, `CI/r4-cpu-parity-and-hygiene` 32s)
- **Local Verification:** `3x -I` (`tests/test_siligemma_cpu.py` `5/5 OK`, `tests/test_siligemma_v3_cpu.py` `5/5 OK`), `make test-cpu && make clean` PASS, `aletheia audit-check` PASS (`28` files scanned, `0` leaks/CRLF/`__pycache__`/safety findings)
- **Issue Comments:**
  - `#6`: `https://github.com/Moissanite-Labs/siligemma/issues/6#issuecomment-7273214234`
  - `#1`: `https://github.com/Moissanite-Labs/siligemma/issues/1#issuecomment-7273215099`
- **Temp Clone Cleanup:** temporary clone removed cleanly
