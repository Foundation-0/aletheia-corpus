# Brief: Fix 2 Corpus Scrubber Bugs + Fast Git-History Safety Check + Sync Dec 24 Trackers

## Constraints
- **NEVER copy or clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` anywhere** (`17 GiB`, in-place only!).
- **NEVER run `compile_aletheia_corpus.py` full compile inside this worker** — ONLY run `--self-test`! (Coordinator will launch the pure 0-LLM full compile immediately after you finish.)
- **NEVER use `git cat-file --batch` Python loops** — use native C `git rev-list --all` + `git grep -I -E` across the exact commit SHAs (fast, seconds!).
- **DO NOT touch `scratch/sprint_dec24/crystalline_context_s1/` or `hermitian_weft_s1/`** (active HF Jobs workers own those).
- Keep `EXPERIMENTATION_QUEUE.md` strictly `<= 25` open WIP rows (archive/close completed or killed rows 1-for-1!).

## Task 1: Fix the 2 Remaining `POST_SCRUB_SECRETS_REMAIN` Bugs in `publish/aletheia-corpus/tools/compile_aletheia_corpus.py`
The previous 0-LLM compile (`scratch/sprint_dec24/corpus_compile_dec24_run2.log`) fixed ALL `pass107` `excluded_recon_ref` leaks and failed on ONLY TWO files:
1. `expedition/scratch/b3_erdos23_girth7_cascade/neighbors_work/venv/lib/python3.12/site-packages/numpy/lib/_datasource.py` (`unix_home_path`, count 1)
2. `expedition/scratch/lpi173_blitz/cc_sync_corpus_rule8/run2.log` (`unix_home_path`, count 241)

Do:
1. Inspect `publish/aletheia-corpus/tools/compile_aletheia_corpus.py`:
   - Add `venv`, `.venv`, `site-packages`, `node_modules` to the directory exclusion set so virtualenvs inside `expedition/scratch/` are NEVER mirrored into the corpus.
   - Inspect why `expedition/scratch/lpi173_blitz/cc_sync_corpus_rule8/run2.log` retained `241` `unix_home_path` matches after scrub (check the actual matching pattern in that file AND the scrub regex/size limit/extension gate in `compile_aletheia_corpus.py`!). Fix the scrubber fail-closed so NO mirrored text/log file can slip past `unix_home_path` scrubbing (e.g., if `run2.log` exceeded a scrub size cap or contained an unmatched variant, fix the scrub rule or exclude huge raw `.log` scratch dumps consistently, whichever matches the compiler's design — prefer fixing the exact scrub gap so `--self-test` proves it!).
   - Clean out any already-staged `publish/aletheia-corpus/expedition/scratch/b3_erdos23_girth7_cascade/neighbors_work/venv` directory in-place.
   - Extend `--self-test` if appropriate and verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py --self-test` exits `0`.

## Task 2: Fast In-Place Full-History Safety Audit (`origin/main` + All Refs of `publish/aletheia-corpus`)
Check whether `Foundation-0/aletheia-corpus` is safe to flip **PUBLIC** (remember: Raz lifted the HALO/WC/B24 competition embargo, so ONLY live secrets & Meta `HOLD_PRIVATE_TOS` raw files block public visibility!):
1. List all commits in `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus log --all --oneline`.
2. Check all historical paths (`git rev-list --all | xargs ... ls-tree -r --name-only`) for: `chabi/`, `.env`, `id_rsa`, `id_ed25519`, `.pem`, `HOLD_PRIVATE_TOS`, or Meta raw weight/ToS restricted files.
3. Run fast native C `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus grep -I -E` across EVERY unique commit SHA (or unique tree SHAs) for real live secrets:
   - `ghp_[A-Za-z0-9]{20,}`
   - `github_pat_[A-Za-z0-9_]{20,}`
   - `hf_[A-Za-z0-9]{20,}`
   - `AKIA[0-9A-Z]{16}`
   - `AIzaSy[0-9A-Za-z_-]{30,}`
   - `sk-(proj-|live-|ant-)?[A-Za-z0-9_-]{24,}`
   - `-----BEGIN (RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----`
   Distinguish real live credentials vs synthetic self-test dummy strings in `compile_aletheia_corpus.py` / `SECRET_SCRUB_RECEIPT.json`!
4. Record exact verdict: `HISTORY_PUBLIC_SAFE: YES` or `HISTORY_PUBLIC_SAFE: NO` (with exact commit SHA + file:line for any real hit!).

## Task 3: Sync Dec 24 Trackers & Ledgers (Before Next Corpus Compile!)
Update cleanly (read exact existing format first):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md`: record verified live Hugging Face remaining balance = **`$7.50`** as of `2026-12-24 18:10Z` (replacing stale `$121.16` estimate), HALO Space `ahrazzle/Halo-OrthTriad-Writeup-mlabs` backed up locally & deleted (`2026-12-24 18:14Z`), and Track B + C Stage-1 cloud `l40sx1` runs capped at `<= $2.10` combined.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: record updates for:
   - `LPI-325e` (GPU V5 real 196-matrix `Qwen2.5-1.5B`: `3.034x`/`9.78x` EDP, `3.526x` fused SwiGLU, `600/600` Holm `p=0.009983`, Layer-26 Cholesky+W4 rescue `10,562 -> 84.55` PPL, overall `FAIL` on B=2 PMU phase-lock/free KL/wall sync, peeled via SOP-27)
   - `LPI-328a` (`SchurDiff-0.5B-Coder`: `STAGE1_FAIL` -> SOP-27 `HARD_KILL` at `$0`, T4 `<+2 pp` serial headroom wall)
   - `LPI-328b` (`Crystalline-Context-1.5B`: local `0x48` `HARDWARE_STOP` caused by orphaned `88C` CPU zombie -> now dispatched to HF Jobs `l40sx1` cap `$0.90`)
   - `LPI-328c` (`Hermitian-Weft-151M` `37.9M` pilot: CPU prep verified -> dispatched to HF Jobs `l40sx1` cap `$1.20`)
   - Shipped PRs/comments: `Moissanite-Labs/diffusion#10`, `mpai17/ankhdjet#1#issuecomment-8040790100`.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`: update statuses (`LPI-328a` CLOSED/KILLED, `LPI-325e` CLOSED/PEELED, `LPI-328b/c` RUNNING_CLOUD_S1) while keeping strictly `<= 25` open WIP rows.
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/claim_ledger.sqlite`: inspect schema first and insert/record `LPI-325e` (verified sub-claims + honest overall `FAIL`) and `LPI-328a` (`HARD_KILL` / `STAGE1_FAIL` at `$0`) cleanly using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B` (do NOT suppress or delete existing `DECOY_FAILED` entries!).

## Output
Write a concise `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_FIX_AND_TRACKERS.md` containing:
- Exact diff summary of `compile_aletheia_corpus.py` + `--self-test` exit code
- Exact git history audit summary (`commit count`, `HISTORY_PUBLIC_SAFE: YES/NO`, any hits)
- Exact tracker updates (`COMPUTE_CREDITS.md`, `PI_IDEAS_LEDGER.md`, `EXPERIMENTATION_QUEUE.md` open WIP count, `claim_ledger.sqlite` counts).
