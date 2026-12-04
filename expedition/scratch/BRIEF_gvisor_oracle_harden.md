# Worker Brief: `gvisor-oracle-harden` (`EXP-GVISOR-NOFOLLOW-HARDEN` — Close Live `O_DIRECTORY|O_NOFOLLOW` gVisor Bypass)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. Zero modifications to `wc-opti/round_01..05/`!

## Urgent Security Context (`WC_SHOWCASE_PR1_EXCAVATION.md` #3 / `transverse-interp#5`)
Excavation of `wc-showcase#1` confirmed a live **`gVisor` `O_DIRECTORY|O_NOFOLLOW` symlink-traversal bypass** inside:
1. `$HOME/Projects/wc-opti/` (`verify_p393_p395.py` — check exact path inside `wc-opti`!)
2. `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/` (`zone_b_fuzzer.py` — check exact path!)
3. Future **HALO Dec-13 `Oracle-Lock` / `siliconcordat/mde` / Baseten & Modal sandbox verifiers** (which run inside gVisor/container runtimes!).

## Task
1. Inspect `$HOME/Projects/expedition/scratch/WC_SHOWCASE_PR1_EXCAVATION.md` (the `gVisor` finding section) and locate EVERY affected file across `wc-opti`, `aletheia-s168-velocity-engine`, and `expedition/studies/` (DO NOT touch `wc-opti/round_01..05/` which are frozen/audited!).
2. Build a reusable, zero-dependency hardened guard module **`$HOME/Projects/expedition/studies/gvisor_oracle_harden/oracle_lock_fs.py`** implementing fail-closed component-wise path walk + **`lstat` pre-check + `O_NOFOLLOW` open + `fstat` post-check (`st_dev`, `st_ino`, `S_ISDIR`/`S_ISREG`, `not S_ISLNK`) + `os.path.realpath` containment verification**, PLUS domain-valid R5 adversarial tests (real symlink dir, chained symlink, dangling symlink, FIFO/non-regular file, simulated gVisor-bypass where `O_NOFOLLOW` alone does not fail on symlink dir — proving our `lstat+fstat` guard STILL catches it 100%!).
3. Patch the confirmed live bypass in:
   - `aletheia-s168-velocity-engine` (`zone_b_fuzzer.py` + regression test; verify `pytest` + `3x -I`!),
   - `wc-opti` `verify_p393_p395.py` (ONLY if outside `round_01..05/`! Verify `3x -I` + `pytest` + `audit-check` `0`, commit & push cleanly to `Foundation-0/wc-opti` `main` per `SOP-11b`!).
4. Run full gates on `studies/gvisor_oracle_harden/`: `3x -I -B` bit-identical (`0` bare `assert`s), `aletheia mutate` **`100.0%` (`0` survivors)**, `audit-check --safety-scan` **`0` findings** (`PYCACHE=0`, `0` host paths, `0` secrets).
5. Write concise receipt to `$HOME/Projects/expedition/scratch/GVISOR_HARDEN_RECEIPT.md`.

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: exact files patched & pushed (confirming `DIFF_R15=0` on `wc-opti/round_01..05/`), `oracle_lock_fs.py` R5 bypass-simulation test count, `3x -I` + `mutate` kill % + `pytest` + `audit-check 0`, and `GVISOR_HARDEN_RECEIPT.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
