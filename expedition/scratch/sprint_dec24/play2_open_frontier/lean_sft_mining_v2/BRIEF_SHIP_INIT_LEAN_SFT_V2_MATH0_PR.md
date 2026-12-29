# Ship `init-lean-437-sft-v2` Miner & Verification Deliverable PR to `Foundation-0/math0`

You are shipping the clean, audited, reproducible miner, tests, and receipts for the live dataset **`https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v2`** (live commit `8453673fc204cde6eb048c38b84b7235f768700d`, `6,054` exercises / `1,288` theorems / `20,431` Lean lines across 7 verified zero-`Classical.choice` Apache-2.0 `Foundation-0/math0` studies) to **`Foundation-0/math0`** under `studies/init-lean-437-sft-v2/`.

## Non-Negotiable Rules
- Clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ship_work/math0` (NEVER `/tmp`, NEVER mutate the source `deliverable/`).
- Clone command: `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git ship_work/math0` then check existing `studies/` layout (and inspect `.github/workflows/` to ensure full CI compatibility!).
- Branch name: `study/init-lean-437-sft-v2`.
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers anywhere in commits or PR body.
- ZERO weight/binary dataset blobs (`*.parquet`, `*.safetensors`, `*.bin`, `*.pt`, `*.gguf`, `*.npz`, `*.jsonl` bulk dumps) and ZERO `__pycache__` / `.pyc` anywhere in the PR.
- External writing gate: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` on `README.md`, `RUN.md`, PR body draft, AND the live fetched PR body. EVERY check MUST pass `0 failure(s), 0 warning(s)`.
- ZERO GPU usage. Do NOT run heavy `lake build` on full repos unless required by CI; if any `lean` check is invoked, use `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`.

## Source Material
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/` (27 clean files, already scrubbed & sealed)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/HF_PUBLISH_INIT_LEAN_SFT_V2_RECEIPT.md`

## Step-by-Step Execution

### 1. Stage `studies/init-lean-437-sft-v2/`
- Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/` to `ship_work/math0/studies/init-lean-437-sft-v2/`.
- Update `studies/init-lean-437-sft-v2/README.md` ONLY if needed to include the live Hugging Face URL (`https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v2`, commit `8453673fc204cde6eb048c38b84b7235f768700d`, `123/123 SHA256SUMS OK`) clearly in the header/provenance section. Keep every verified count (`6,054` exercises, `1,288` theorems, `20,431` Lean lines, `7` Apache-2.0 studies, `97/97` modules compiled under Lean 4.37.1, axioms `{propext, Quot.sound}` only, `0` split leakage, `26/26` CLI repairs) exact and consistent with `receipts/summary.json`.
- Note: `miner/Audit.lean` and `miner/Probe.lean` are template/helper Lean files, NOT a standalone Lake package (check how `.github/workflows/` in `Foundation-0/math0` discovers Lean packages or checks `studies/` so CI passes cleanly on the first push!).

### 2. Re-Verify ALL Gates Inside `ship_work/math0/studies/init-lean-437-sft-v2/`
- Run `PYTHONDONTWRITEBYTECODE=1 bash miner/test.sh` inside `studies/init-lean-437-sft-v2/` and confirm `27/27 PASS` (`9/9` across `-I -B`, `-I -O -B`, `-I -B -W error`), deterministic hash, and `0` `__pycache__` / `.pyc`.
- Run a strict leak scan across EVERY file in `studies/init-lean-437-sft-v2/` (raw text + recursively decoded JSON strings) for `/home/`, `shahid`, `aletheia`, `expedition`, `.gemini`, `.agents`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `KG-`, `Co-Authored-By`, and model/vendor/CLI names (`claude`, `opus`, `astra`, `codex`, `gemini`, `glm-`, `hermes`, `commandcode`, `devin`, `muse`, `anthropic`, `openai` except where citing public upstream URLs if any — none expected). MUST return **0 hits**!
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md` and `RUN.md` -> MUST be `0 failure(s), 0 warning(s)`.
- Re-seal `SHA256SUMS` (covering EVERY file in `studies/init-lean-437-sft-v2/` except `SHA256SUMS`, sorted deterministically) and verify `sha256sum -c SHA256SUMS` is 100% OK with `0` strays.

### 3. Commit, Verify `git archive HEAD`, Push, Open PR & Watch CI
- Commit ONLY `studies/init-lean-437-sft-v2/` with:
  - `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add init-lean-437-sft-v2 miner, tests, and verification receipts"`
  - Verify `git log -1` author & zero `Co-Authored-By`.
- Extract `git archive HEAD -- studies/init-lean-437-sft-v2` into `ship_work/_archive_check/`, verify `sha256sum -c SHA256SUMS` 100% OK, then delete `ship_work/_archive_check/`.
- Push branch `study/init-lean-437-sft-v2` to `origin`.
- Write PR body to `ship_work/pr_body.md`, pass `verify_apros_gate.py --dupes --strict ship_work/pr_body.md` (`0/0`), open PR via `gh pr create --repo Foundation-0/math0 --base main --head study/init-lean-437-sft-v2 --title "Add init-lean-437-sft-v2 miner, tests, and verification receipts" --body-file ship_work/pr_body.md`.
- Fetch live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md` and verify `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` (`0/0`).
- Wait for ALL CI checks to finish via `gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` and confirm 100% SUCCESS (if anything fails, diagnose & fix cleanly, re-seal `SHA256SUMS`, re-verify `git archive`, and confirm 100% CI SUCCESS).

### 4. Clean Up & Write Receipt
- Completely delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ship_work/`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/SHIP_INIT_LEAN_SFT_V2_MATH0_PR_RECEIPT.md` (`<= 20 lines`) with:
  - PR URL, branch, head commit SHA, author check (zero `Co-Authored-By`)
  - Exact `gh pr checks` count & status (100% SUCCESS)
  - Live HF dataset URL & commit SHA (`8453673fc204cde6eb048c38b84b7235f768700d`)
  - `SHA256SUMS` counts (working tree & `git archive HEAD`)
  - R4 test count (`27/27`)
  - Leak scan result (`0` hits)
  - `apros --dupes --strict` results (`0/0` on `README.md`, `RUN.md`, PR body draft, live PR body)
  - Confirmation that `ship_work/` is completely deleted.
