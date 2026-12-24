# Worker Brief: `corpus-sync-126` — `SOP-8` `Foundation-0/aletheia-corpus#5` Pass `#126`

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` (mirror Pass `#125` `scratch/FINDINGS_CORPUS_SYNC_125_DEC08.md` flags & exclusions).
- **Hard Privacy & Security Exclusions (ZERO tolerance):** `0` WC HALO private files, `0` Meta `0600` raw outputs, `0` `chabi/*`/`.env`/SSH keys, `0` model weights/sqlite/pycache/home-paths, `SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining == 0`.
- Standalone `BypassSandbox: true` for `git push` / `gh` (no `&&`/`;`/`||`/`$(...)`).

## Mission (`SOP-8` Pass `#126`)
1. Run `tools/compile_aletheia_corpus.py` with `--swarm-max-seq 7344` into `Foundation-0/aletheia-corpus` `PR #5` (strict FF atop Pass `#125` `336fe0e36ad0`, DCO `-s`), capturing `LPI-14` (`OPERATOR_CATALOG_LPI14.json`, `Foundation-0/continuum#44`, `Foundation-0/math0#83` `388/388 []` Lean), `LPI-15` (`LPI15_CAUSAL_CURRENTS_CERT.json`), and Cycles 18–20.
2. Verify `3x -I --verify-only` bit-exact parity, `sha256sum -c SHA256SUMS` 100% OK, `SECRET_SCRUB_RECEIPT` `live_secrets=0`, max file `< 95 MiB`, `git merge-tree RC=0` vs `main` and `PR #2`, `PR #5` `PRIVATE`/`OPEN`/`MERGEABLE`/`CLEAN`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_126_DEC08.md` (`<=16L`), post `[done]` (`<=8L`, `<=1,500 B`) + `swarm_wait`.
