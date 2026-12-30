# Task: Finish Gating, Pushing, and Fresh-Clone Verifying `Foundation-0/physics0` 2D Quantum Spin Liquids PR

You are resuming an already-staged CPU-only PR ship (`CUDA_VISIBLE_DEVICES=""` at all times).

## Existing Already-Staged Clone (DO NOT Re-Clone From Scratch!)
- Staged repository: `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_spin_liquids/`
- Current branch: `feat/quantum-spin-liquids-lti-bounds` (off `main`)
- Already-staged directory: `studies/quantum-spin-liquids-lti-bounds/` (already has all 14 certificates, F1-patched `verify_spin_liquids_lti.py`, `mutate_spin_liquids_lti.py`, `check_periodic_tiles.py`, `generate_spin_liquids.py`, `independent_spin_liquids_recheck.py`, `check_boundaries.py`, `README.md`, `REPORT.md`, `PRIOR_ART.md`, all 6 transcripts, and `SHA256SUMS`!)
- Receipt to write on completion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md`

## Mandatory Skills (READ FIRST!)
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Remaining Steps (Complete Cleanly & Quickly — Target < 12 Minutes!)

### Step 1: Verify Staged Directory, `apros 0/0`, Zero-Leak, and AST Checks
Inside `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_spin_liquids/studies/quantum-spin-liquids-lti-bounds/`:
1. Run `sha256sum -c SHA256SUMS` -> confirm 100% OK.
2. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, and `PRIOR_ART.md`. Fix ANY failure or warning until **`0/0`** on all three!
3. Run strict zero-leak scan (`rg -inE '/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|spin_liquids_blinded|—|–'`) across the ENTIRE `studies/quantum-spin-liquids-lti-bounds/` directory -> confirm **`0` hits**! Also confirm `0` `@`-mentions in `.md` files, `WEIGHTS=0`, zero forbidden extensions (`.log`, `.pt`, `.pth`, `.bin`, `.safetensors`, `.npz`, `.npy`, `.so`, `.o`), and zero files `> 2 MB`.
4. Confirm AST cleanliness on `verify_spin_liquids_lti.py` and `independent_spin_liquids_recheck.py` (`0` bare `assert`s, `0` floats, stdlib-only imports), and confirm F1 (`RecursionError -> ValueError`), F2 (half-up tie rule at `g = 27/40`), F3 (`g = 4/5` `N1` fragility disclosure), and F4 (Python `>= 3.10`) are all present!
5. If ANY file was modified in steps 2–4, regenerate `SHA256SUMS` (sorted `LC_ALL=C`, relative paths, excluding `SHA256SUMS`) and re-run `sha256sum -c SHA256SUMS`.
6. Draft `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_spin_liquids_pr_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (referencing `Foundation-0/physics0#40` naturally without `@`-mentions, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), and verify `verify_apros_gate.py --dupes --strict` `0/0` + zero leaks on the staged PR body!

### Step 2: Commit, Push, Open PR, and Re-Fetch Live PR Body
1. Check `git status` in `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_spin_liquids/` -> ONLY `studies/quantum-spin-liquids-lti-bounds/`.
2. Commit with a clean, leak-free commit message (omit any agent/model trailer!), push `origin feat/quantum-spin-liquids-lti-bounds`.
3. Open PR on `Foundation-0/physics0` via `gh pr create --base main --head feat/quantum-spin-liquids-lti-bounds --title "..." --body-file "$HOME/.cache/pr_stage/physics0_spin_liquids_pr_body.md"`.
4. Re-fetch LIVE PR body via `gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body > "$HOME/.cache/pr_stage/physics0_live_pr_body.md"` and run `verify_apros_gate.py --dupes --strict` + leak scan on it -> confirm **`0/0`**!

### Step 3: Fresh-Clone Verification (Fast & Thorough)
Clone `https://github.com/Foundation-0/physics0.git` branch `feat/quantum-spin-liquids-lti-bounds` into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_spin_liquids_verify/` and inside `studies/quantum-spin-liquids-lti-bounds/`:
1. `sha256sum -c SHA256SUMS` -> 100% OK.
2. Run **3x R4** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on `verify_spin_liquids_lti.py` and `mutate_spin_liquids_lti.py`, confirming byte-identical stdout digests matching `verification.txt` / `mutation_audit.txt` and `0` stderr!
3. Run `--torus-check`, `check_periodic_tiles.py`, `independent_spin_liquids_recheck.py`, and `check_boundaries.py` once cleanly under `python3 -I -B` (and confirm byte-identical SHA-256 match against `torus_verification.txt`, `tile_lines.txt`, `independent_recheck.txt`, and `boundary_audit.txt` with `0` stderr!). (Note: this avoids repeating slow 4-minute loops 6 times while still cryptographically proving exact match in a fresh clone!)
4. Run zero-leak scan + `WEIGHTS=0` + file size check (`<= 2 MB`) in the fresh clone -> PASS.

### Step 4: Cleanup & Receipt
1. Remove ALL staging artifacts: `rm -rf "$HOME/.cache/pr_stage/physics0_spin_liquids" "$HOME/.cache/pr_stage/physics0_spin_liquids_verify" "$HOME/.cache/pr_stage/physics0_spin_liquids_pr_body.md" "$HOME/.cache/pr_stage/physics0_live_pr_body.md"`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md` recording:
   - Live PR URL, branch, commit SHA, study path, file count, total size, `WEIGHTS=0`
   - All exact stdout SHA-256 digests (`verify_spin_liquids_lti.py` 3x R4, `mutate_spin_liquids_lti.py` 3x R4, `--torus-check`, `check_periodic_tiles.py`, `independent_spin_liquids_recheck.py`, `check_boundaries.py`)
   - `apros 0/0` results on `README.md`, `REPORT.md`, `PRIOR_ART.md`, staged PR body, and re-fetched live PR body
   - Fresh-clone verification status, zero-leak scan, and staging cleanup confirmation.
