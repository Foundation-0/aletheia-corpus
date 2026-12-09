# Brief: `corpus-sync-130` — `SOP-8` Pass `#130` (`Foundation-0/aletheia-corpus#5`, `$0` CPU)

## 1. Mission & Non-Negotiable Privacy / Safety Rules
Execute `SOP-8` Pass `#130` cleanly atop `01efebac8761` on `Foundation-0/aletheia-corpus` PR `#5` (`branch: corpus-sync-123-dec08-harvest`, strict FF push with DCO `-s`, ZERO force push, verify `isPrivate: true`).
- **Snapshot Tag & Cutoff:** `sync-dec09-lpi17-lean-h200-sop23-c26-pass130`, `--swarm-max-seq 7407`.
- **Captures:**
  - `LPI-17` Pure-`Init` Lean `4.36.0` (`Foundation-0/math0#84` `208/208 []` axioms, `FINDINGS_LPI17_LEAN_MATH0_DEC09.md`)
  - `LPI-17` live 2-family Modal H200 GPU validation (`modal_lpi17_geodesic_interp_live.py`, `RESULTS_LPI17_GPU_DEC09.json`, `FINDINGS_LPI17_GPU_DEC09.md` — 100% public `WC_PRIV=0`)
  - `SOP-23` public upstream reports (`FINDINGS_UPSTREAM_SOP23_FILED_DEC09.md` -> `whitecircle/halo#460` & `lamm-mit/FormalGen#4`)
  - Cycle 26 (`FINDINGS_KAIZEN_CYCLE26_DEC09.md`, updated `cartography/*`, `AUDIT_LOG.md`, `crystals/*`) + `FINDINGS_CORPUS_SYNC_129_DEC09.md`.
- **STRICT `WC_PRIV=0` & `BOARD_WC_PRIV=0` EXCLUSION (CRITICAL!):**
  - Inspect `$HOME/Projects/expedition/tools/compile_aletheia_corpus.py` exclusion rules BEFORE compiling!
  - Verify ALL private WC/HALO files are excluded (`BRIEF_halo_*`, `BRIEF_wc_*`, `FINDINGS_HALO_*`, `FINDINGS_WC_*`, `HALO_X_POSTS_*`, `halo_hf_space_stage/*`).
  - Verify ALL private WC/HALO swarm board messages in `7393..7407` are excluded — specifically **`#7394`, `#7396`, `#7397`, `#7398`, `#7399`** (any `halo-*` agent or coordinator message naming `halo-private`, `wc-showcase`, `wc-opti`, `wc-spec`, `ft-gemma`, `ft-meta`, `opt-gemma`, `opt-meta`, `opt-inkling`, or private HF/Space staging!), while retaining clean non-private `#7393`, `#7395`, `#7400..#7407`! Update `compile_aletheia_corpus.py` cleanly if any of `#7394/#7396..#7399` would slip through.
  - Also verify `0` raw Meta `HOLD_PRIVATE_TOS` `0600` dirs, `0` `chabi/*`/`.env`/SSH keys, `0` weights/SQLite/lake/olean/pycache/ELF/symlinks/`>95 MiB` files/`/home/` paths! (Watch `transcript_full.jsonl` `< 95 MiB`!)

## 2. Mandatory `SOP-8` Verification Gates (ALL Must Pass Pre-Push!)
1. `3x` `--self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-exact `PASS`
2. Compile Pass `#130` cleanly atop `01efebac8761`
3. `3x` `--verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-exact `valid: true`
4. `sha256sum -c SHA256SUMS --quiet` -> `RC=0`
5. `SECRET_SCRUB_RECEIPT.json` -> **`live_secrets_remaining: 0`**
6. Post-compile grep audit across ALL added/modified files + compiled board -> confirm **`WC_PRIV=BOARD_WC_PRIV=META_RAW=CHABI=WEIGHTS=PYCACHE=HOME_HITS=ELF=SQLITE_DB=LAKE=OLEAN=SYMLINKS=OVER_95MIB=0`**!
7. `git merge-tree --write-tree` clean vs `origin/main` and `origin/outside/pulse-check-prereg` (`PR #2`) -> `RC=0`
8. `$HOME/.local/bin/aletheia audit-check --safety-scan` on root manifests, `compile_aletheia_corpus.py`, modified `cartography/` files, new `scratch/` files, and `AUDIT_LOG.md` (`--safety-max-file-bytes 33554432`, skip `--include-host-hygiene` on `AUDIT_LOG.md`) -> `PASS`
9. DCO `-s` commit & strict FF push (`git push origin corpus-sync-123-dec08-harvest`), confirm `PR #5` `OPEN/MERGEABLE/CLEAN`, `isPrivate: true`.

## 3. Deliverables
- Write compact `<=20L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_130_DEC09.md`.
- Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with commit SHA, file delta, `3x` hashes, `0`-leak check, and receipt SHA-256, then call `swarm_wait`.
