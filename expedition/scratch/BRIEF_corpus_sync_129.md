# Brief: `corpus-sync-129` — `SOP-8` Pass `#129` (`Foundation-0/aletheia-corpus#5`, `$0` CPU)

## 1. Mission & Non-Negotiable Privacy / Safety Rules
Execute `SOP-8` Pass `#129` cleanly atop `d93fa27a0405fae5bcc4e56e70a2157f69f66574` on `Foundation-0/aletheia-corpus` PR `#5` (`branch: corpus-sync-123-dec08-harvest`, strict FF push with DCO `-s`, ZERO force push, verify `isPrivate: true`).
- **Snapshot Tag & Cutoff:** `sync-dec09-formalgen-geodesic-interp-c25-pass129`, `--swarm-max-seq 7392`.
- **Captures:** `LPI-16` FormalGen (`FINDINGS_ARXIV_2611_41809_DEC09.md`, `probe_arxiv_2611_41809.py`, `ARXIV_2611_41809_LINK_DAG.json`), `LPI-17` Geodesic-Interpretability (`FINDINGS_GEODESIC_INTERP_INTERPOSE_DEC09.md`, `probe_geodesic_interp_dec09.py`, `GEODESIC_INTERP_CERT_DEC09.json`, `INTERPOSE_GEODESIC_INTERP_{RAG,CAELIS,U5}.json`), Cycle 25 (`FINDINGS_KAIZEN_CYCLE25_DEC09.md`, updated `cartography/*`, `AUDIT_LOG.md`, `crystals/*`), and `FINDINGS_CORPUS_SYNC_128_DEC08.md`.
- **STRICT `WC_PRIV=0` & `BOARD_WC_PRIV=0` EXCLUSION (CRITICAL!):**
  - Inspect `$HOME/Projects/expedition/tools/compile_aletheia_corpus.py` exclusion rules BEFORE compiling!
  - Verify ALL private WC/HALO files are excluded (`BRIEF_halo_*`, `BRIEF_wc_*`, `FINDINGS_HALO_*`, `FINDINGS_WC_*`, any `*halo*`/`*wc_*` private receipts).
  - Verify ALL private WC/HALO swarm board messages in `7368..7392` are excluded (specifically `#7370..#7383`, `#7388..#7390`, plus any `halo-*`/`wc-*` agents or coordinator posts referencing private `halo-private`, `wc-showcase`, `wc-opti`, `wc-spec`, `ft-gemma`, `ft-meta`, `opt-gemma`, `opt-meta`, `opt-inkling`, or private HF model names!), while retaining clean non-private `#7368..#7369`, `#7384..#7387`, `#7391..#7392`! Update `compile_aletheia_corpus.py` cleanly if any of those seqs/patterns would otherwise slip through.
  - Also verify `0` raw Meta `HOLD_PRIVATE_TOS` `0600` dirs, `0` `chabi/*`/`.env`/SSH keys, `0` weights/SQLite/lake/olean/pycache/ELF/symlinks/`>95 MiB` files/`/home/` paths!
- **Host Guard (`K-06`):** `MemAvailable` is low (`~2.6 GiB`); run pure lightweight `python3 -I -B` (`PYTHONDONTWRITEBYTECODE=1`), no heavy parallel tools, keep context `<200K`. Remember to check `transcript_full.jsonl` size `< 95 MiB` (keep existing compiler truncation/guard intact if near 95 MiB!).

## 2. Mandatory `SOP-8` Verification Gates (ALL Must Pass Pre-Push!)
1. `3x` `--self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-exact `PASS`
2. Compile Pass `#129` into the `aletheia-corpus` worktree (`branch: corpus-sync-123-dec08-harvest`, strict FF atop `d93fa27a0405`)
3. `3x` `--verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-exact `valid: true`
4. `sha256sum -c SHA256SUMS --quiet` -> `RC=0`
5. `SECRET_SCRUB_RECEIPT.json` -> **`live_secrets_remaining: 0`**
6. Post-compile grep audit across ALL added/modified files + compiled board JSON/MD -> confirm **`WC_PRIV=BOARD_WC_PRIV=META_RAW=CHABI=WEIGHTS=PYCACHE=HOME_HITS=ELF=SQLITE_DB=LAKE=OLEAN=SYMLINKS=OVER_95MIB=0`**!
7. `git merge-tree --write-tree` clean vs `origin/main` and `origin/outside/pulse-check-prereg` (`PR #2`) -> `RC=0`
8. `$HOME/.local/bin/aletheia audit-check --safety-scan` on root manifests, `compile_aletheia_corpus.py`, modified `cartography/` files, new `scratch/` files, and `AUDIT_LOG.md` (`--safety-max-file-bytes 33554432`, skip `--include-host-hygiene` on `AUDIT_LOG.md`) -> `PASS`
9. DCO `-s` commit & strict FF push (`git push origin corpus-sync-123-dec08-harvest`), confirm `PR #5` `OPEN/MERGEABLE/CLEAN`, `isPrivate: true`.

## 3. Deliverables
- Write compact `<=20L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_129_DEC09.md` (matching Pass `#128` receipt format).
- Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with commit SHA, file count delta, `3x` hashes, `0`-leak check, and receipt SHA-256, then call `swarm_wait` in the same final turn.
