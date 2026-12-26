# Worker Brief: `corpus-sync-127` — `SOP-8` `Foundation-0/aletheia-corpus#5` Pass `#127`

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/corpus-compiler.md` (mirror Pass `#126` `scratch/FINDINGS_CORPUS_SYNC_126_DEC08.md` flags & exclusions).
- **CRITICAL PRIVACY TIGHTENING (ZERO WC/HALO PRIVATE LEAKS):**
  - Check `tools/compile_aletheia_corpus.py` exclusions and ensure `BRIEF_halo_*`, `BRIEF_wc_*`, `FINDINGS_HALO_*`, `FINDINGS_WC_HALO_*` are ALL hard-excluded from `aletheia-corpus`, along with `0` WC HALO private files, `0` Meta `0600` raw outputs, `0` `chabi/*`/`.env`/SSH keys, `0` model weights/sqlite/pycache/home-paths, and `SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining == 0`.
  - Also verify swarm-board sanitization / exclusion so zero private HALO competition details leak!
- Standalone `BypassSandbox: true` for `git push` / `gh` (no `&&`/`;`/`||`/`$(...)`).

## Mission (`SOP-8` Pass `#127`)
1. Run `tools/compile_aletheia_corpus.py` with `--swarm-max-seq 7354` into `Foundation-0/aletheia-corpus` `PR #5` (strict FF atop Pass `#126` `ac127b61480c`, DCO `-s`), capturing Cycle 21 convergence braiding (`FINDINGS_CONVERGENCE_BRAID_DEC08.md`, `CONVERGENCE_BRAIDS_DEC08_CERT.json`), `Moissanite-Labs/pc-wsc#7` (`FINDINGS_ML_WAVE_TECH_DEC08.md`), and Cycle 22 folds.
2. Verify `3x -I --verify-only` bit-exact parity, `sha256sum -c SHA256SUMS` 100% OK, `SECRET_SCRUB_RECEIPT` `live_secrets=0`, max file `< 95 MiB`, `WC_PRIV=0`, `git merge-tree RC=0` vs `main` and `PR #2`, `PR #5` `PRIVATE`/`OPEN`/`MERGEABLE`/`CLEAN`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_127_DEC08.md` (`<=16L`), post `[done]` (`<=8L`, `<=1,500 B`) + `swarm_wait`.
