You are a bounded verification, aggregation, and repository hygiene engineer working on `Foundation-0/math0`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition`, and `Foundation-0/aletheia-corpus`.

### Bounded Task (Do NOT Push — Stage Local Commits Only!)
1. **Sync `Foundation-0/math0#200` (`site/headliners-first`) with PRs `#244` through `#252`:**
   - Clone or update `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_site_headliners_sync` from `https://github.com/Foundation-0/math0.git` on branch `site/headliners-first` (`git fetch origin site/headliners-first && git checkout -B site/headliners-first origin/site/headliners-first`).
   - Collect the verified `HEADLINER_ENTRY.json` and `PR_BODY.md` metadata for PRs `#244`–`#252` (check `gh pr view <N> --repo Foundation-0/math0 --json number,title,headRefName,url` and `$HOME/Projects/expedition/scratch/lpi173_blitz/*/HEADLINER_ENTRY.json`):
     - `#244` (`feat/k5-spine-hyperbook-exact-frustration`)
     - `#245` (`feat/higher-frobenius-padic-and-schatten-2m-locks` — 224 public Pure-`Init` Lean theorems!)
     - `#246` (`feat/higher-order-padic-divided-difference-and-hankel-walls` — 180 public Pure-`Init` Lean theorems!)
     - `#247` (`feat/extremal-optimization-records-wave3` — candidate world record $C_{1d} \ge 10^{12}/749999999769$, +242.22% excess margin above $4/3$!)
     - `#248` (`feat/symmetric-laurent-jet-hankel-realization` — 27 Lean theorems)
     - `#249` (`feat/four-term-egyptian-5n-thresholds` — 16 Lean theorems)
     - `#250` (`feat/six-row-bipartite-ramsey-multiplicity` — 15 Lean theorems)
     - `#251` (`feat/interval-weighted-davenport-peak` — 14 Lean theorems)
     - `#252` (`feat/bessel-power-of-two-2adic-dichotomy` — 22 Lean theorems)
   - Add each missing PR to `site/records.json` (`headliners` array, matching the exact existing JSON schema, zero duplicates, clean `apros` British-English prose, ZERO internal IDs, ZERO model/CLI names, ZERO `[REDACTED_SECRET:unix_home_path]` paths).
   - Run the repository's site validator script (`python3 -I -B site/validate_site.py` or equivalent in `site/`) and confirm `0` errors / `0` duplicates / `0` leaks.
   - Commit locally on `site/headliners-first` with author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push!
2. **Update Living Ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`:**
   - Update `cartography/PI_IDEAS_LEDGER.md`: add `LPI-177` (Codex reset hit early — wind down Codex blitz, return to normal ops; CommandCode `deepseek/deepseek-v4.1-flash` verifier/non-frontier until 6h reset; Claude `claude-opus-5-5` frontier non-RL & `fable-5-2` extreme-only until 9.5h reset; `vibe/mistral-5-0-flash` post-Claude reset) and update `LPI-176` with shipped PRs `#244`–`#252` (51 live PRs today).
   - Append a concise, SHA-256 verified audit receipt for `#244`–`#252` & `LPI-177` to `verification/AUDIT_LOG.md`.
3. **Rule-8 `aletheia-corpus` Secret-Scrubbed Compile & Verify (Local Only — Do NOT Push!):**
   - Check the corpus compiler script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` (e.g. `compile_aletheia_corpus.py` or `sync_aletheia_corpus.py`) and run it cleanly to update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (or wherever the corpus clone lives), then verify `3× -I --verify-only`, `sha256sum -c SHA256SUMS`, and `SECRET_SCRUB_RECEIPT.json` (`0` secrets). Commit locally if updated; do NOT push!
4. **Output a crisp `<=25`-line summary** to stdout with:
   - New `site/records.json` headliner count, validator result, and local commit SHA on `site/headliners-first`
   - Ledger update status (`PI_IDEAS_LEDGER.md` + `AUDIT_LOG.md`)
   - Corpus verify status (`file_count`, `secrets=0`, local commit SHA & path if ready to push)
