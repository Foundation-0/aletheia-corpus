You are running a fast, surgical **SOP-8 + SOP-12 Ledger, Preregistration & `aletheia-corpus` Sync** for Wave 21 (using `codex/gpt-6.1-terra`).

CRITICAL RULES:
- ZERO em dashes (`—`) in any new lines you write.
- Never overwrite or renumber existing entries in `PI_IDEAS_LEDGER.md`, `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`.
- Enforce `<= 25` open WIP rows in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (archive/close stale completed rows 1-for-1 if adding new rows!).
- Never touch `chabi/*`, `.env`, SSH keys, or proprietary Meta raw files. Never put weights inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

TASKS:
1. **Read concise results (already on disk):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_ALL3_SHIPPED.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_BATCH_E_DEPTH2_PORTALS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/PROMPT_W21_HF_WAVE2A_OPEN_DCODER.md`

2. **Update `verification/AUDIT_LOG.md`:**
   - Append a crisp entry logging:
     (a) **Wave 1B-2 (`Qwen3-0.6B-diffusion-mdlm-v0.1`) verdict `PARTIAL/FRAGILE`** (`0/2` publish kill gates; honest withhold from HF; verified `PCWSC` `5.910x` / `2.643x` KL advantage over byte-matched `RandProt`, L2 `99.995%` / `6,942.3x` & L27 `88.677%` / `302.1x` SwiGLU outliers, packed C++20 AVX-512 `1.265x` faster & `67.48%` less RSS with `3.08e-11` KL vs expanded, R4 3x PASS, 0 bare asserts).
     (b) **`SOP-25` x `SOP-27` Why-Peel receipt** (`SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md`, `9` `CERTIFIED_BEDROCK` exact identities + `OPEN_BOUNDARY` tags).
     (c) **Wave 2A (`fredzzp/open-dcoder-0.5B`) Preregistration SHA-256** (compute SHA-256 of `PROMPT_W21_HF_WAVE2A_OPEN_DCODER.md` and record exact gates `KG-ODC-1/2/3`).
     (d) **`facebookresearch/atlas-lean` `#59229`, `#59231`, `#59233` shipped receipt** (exact SHAs, canonical `AbcConjecture.lean` SHA-256 `8437b3c1...5d45`, all 3 `MERGEABLE`).

3. **Update `cartography/EXPERIMENTATION_QUEUE.md` & `cartography/PI_IDEAS_LEDGER.md`:**
   - In `cartography/EXPERIMENTATION_QUEUE.md`: close completed Wave 1B-2 & `atlas-lean` PR rows, add active `Wave 2A` (`open-dcoder-0.5B` `H128-PCWSC-VB` + `PACT` + AVX-512) and queued `Wave 2B` (`DiffusionVL-3B` clock-residual + language Q4) & `Wave 2C` (`Sumi-7B` uniform GIDD revision/DSSC + `PACT`) & `E1-EigenSWA-Tangent` (Batch D1/D2), verifying open WIP count `<= 25`!
   - In `cartography/PI_IDEAS_LEDGER.md`: update `LPI-236` and `LPI-237` status blocks with Wave 1B-2, Batch E (portals 732-739), `SOP-27` Why-Peel, and Wave 2A dispatch.

4. **SOP-8 `Foundation-0/aletheia-corpus` Sync:**
   - Check the corpus sync script/workflow in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (e.g., `rg -l "SECRET_SCRUB_RECEIPT" [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/ [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/`) and run the standard secret-scrubbed corpus compiler + `3x -I --verify-only` + `sha256sum -c SHA256SUMS` + verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets. If pushing a branch/PR to `Foundation-0/aletheia-corpus` is standard and clean (check `git status` & remote first!), push the clean update branch cleanly (never force-push `main`, follow branch-protected PR workflow).

5. **Write Receipt:**
   Write a concise summary (<= 30 lines, ZERO em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LEDGER_CORPUS_SYNC.md`
   including exact WIP count (`<=25`), Wave 2A preregistration SHA-256, `AUDIT_LOG.md` line range, and `aletheia-corpus` sync + secret-scrub receipt status.
