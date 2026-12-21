You are completing the **SOP-8 `aletheia-corpus` Sync & `EXPERIMENTATION_QUEUE.md` WIP Cleanup** (`codex/gpt-6.2-sol`).

CRITICAL RULES:
- ZERO em dashes (`—`) in any text you write.
- Enforce `<= 25` open WIP rows in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
- NEVER touch `chabi/*`, `.env`, SSH keys, or Meta `HOLD_PRIVATE_TOS` raw files. Never commit weights.
- Verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets, `3x -I --verify-only` passes, and `sha256sum -c SHA256SUMS` passes with `0` failures.

TASKS:
1. **Clean `cartography/EXPERIMENTATION_QUEUE.md` (`<= 25` open WIP cap):**
   - Inspect all open WIP rows in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Identify completed / superseded / stale rows (e.g., Wave 1B-2 `Qwen3-0.6B-diffusion`, shipped `atlas-lean` `#59229`/`#59231`/`#59233`, Paper 2 v3 / Paper 3 v1 repo/site, old closed waves) and mark/archive them cleanly (moving to Completed/Archived table or closing status) so we have room to add:
     - `Wave 2A` (`fredzzp/open-dcoder-0.5B`: `H128-PCWSC-VB` + `PACT` + AVX-512 C++20, `IN_PROGRESS`, prereg SHA `41d97a5eb1d2...aeb945`)
     - `Wave 2B` (`hustvl/DiffusionVL-Qwen2.5VL-3B`: language-matrix Q4 + visual preservation + clock-corrected denoising residuals, `QUEUED`)
     - `Wave 2C` (`tohoku-nlp/sumi-7b`: uniform GIDD revision/hysteresis + `PACT` + Value-Brake Q4, `QUEUED` / M1 Max handoff)
     - `E1-EigenSWA-Tangent` (Batch D1/D2: gauge-aligned spherical row-shell + Kronecker eigenbasis readout + Suffix-KKT schedule, `QUEUED`)
   - Verify programmatically (via a tiny Python count) that total open WIP rows is `<= 25` (ideally ~18-22).

2. **Compile & Verify `Foundation-0/aletheia-corpus` (`SOP-8`):**
   - Inspect the corpus compiler script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` (e.g. `compile_aletheia_corpus.py` or similar) and the checkout at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` (check `git branch`, `git status`, `git log -n 3`, `gh pr list --repo Foundation-0/aletheia-corpus --state open`).
   - Run the official secret-scrubbed corpus compiler so `SHA256SUMS` and `SECRET_SCRUB_RECEIPT.json` are regenerated cleanly (fixing the `74887` disk vs `74795` listed drift!).
   - Verify:
     - `SECRET_SCRUB_RECEIPT.json` reports `0` secrets.
     - `3x` verify-only parity (`-I -B`, `-I -O -B`, `-I -B -W error` on the compiler `--verify-only` mode).
     - `sha256sum -c SHA256SUMS` exits `0` (`0` mismatches, `0` missing/unlisted drift).
   - If the branch has clean new synced corpus changes and there is an existing open sync PR (or open a clean sync PR on a new branch off `origin/main` per branch-protected PR workflow — NEVER force-push `main`), push and update/open the PR cleanly (`GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`).

3. **Write Receipt:**
   Write a concise summary (<= 25 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_CORPUS_AND_QUEUE_CLEAN.md`
   with exact open WIP count, closed/added queue rows, `SECRET_SCRUB_RECEIPT.json` counts, `3x --verify-only` + `sha256sum -c` exit codes, and corpus branch/PR URL.
