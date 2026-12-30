# Fast Closer (<= 8 min): Finish & Verify `Foundation-0/physics0` PR for 16-Site Exact Kagome Certificate (`c03ad43`)

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Read `$HOME/.agents/skills/apros/SKILL.md` before writing/editing the PR body.

## What Is Already Completed
1. The 170 MB binary certificate pack was already staged under `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/` and uploaded to public Hugging Face dataset `ahrazzle/kagome-heisenberg-16site-exact-cert`.
2. `$HOME/.cache/pr_stage/physics0_kagome_16site` is ALREADY on branch `feat/kagome-16site-exact-bound` with commit `c03ad43`.

## Fast Verification & Closing Steps (DO NOT re-run the 10-min 3x full `verify_kagome_exact.py` if byte-identical!)
1. **Verify HF Dataset Live State (`ahrazzle/kagome-heisenberg-16site-exact-cert`):**
   - Check remote commit SHA & file count via `$HOME/.local/bin/hf` or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi().repo_info("ahrazzle/kagome-heisenberg-16site-exact-cert", repo_type="dataset")`). Confirm all 51 `certificate/` files + `README.md` + `SHA256SUMS` are present on HF.
   - Verify `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/R4.txt` exists and confirm `verify_kagome_exact.py` and `certificate/meta.json` in `$HOME/.cache/pr_stage/physics0_kagome_16site` are **byte-identical** (`sha256sum`) to `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/` AND to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/` (where `3x R4` already passed with SHA-256 `892a0ff3704b...`!).
2. **Audit Commit `c03ad43` in `$HOME/.cache/pr_stage/physics0_kagome_16site`:**
   - Run `git status`, `git diff --stat main`, and verify:
     * ZERO `.bin` files tracked in git (`git ls-files '*.bin'` empty!), total study size `< 3 MB`.
     * `sha256sum -c SHA256SUMS` passes inside the study folder.
     * `grep -rnE "ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|/home/|shahid" <study_dir>` returns ZERO matches (if ANY match exists, fix, regenerate `SHA256SUMS`, and amend commit!).
     * Run `verify_handoff.py` under `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`, takes ~5s!) and confirm byte-identical stdout + record exact certified 12-site star lower bound.
     * Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <study_dir>/README.md` — MUST be `0/0` (fix & amend if non-zero!).
   - Clean up any leftover temp directory (`tmp*` or `prctx*`) in `$HOME/hf-releases/kagome-heisenberg-16site-exact-cert/` or `$HOME/.cache/pr_stage/` so nothing stale remains!
3. **Push & Open PR on `Foundation-0/physics0`:**
   - Draft PR body in `$HOME/.cache/pr_stage/physics0_kagome_pr_body.md` (cross-referencing `#32`, linking `https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert`, crediting `jjoshua2` and collaborators at `lefttosolve2/open-math-agents`, zero internal IDs, zero em dashes, zero `@`-mentions, zero host paths, zero model/CLI names, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Run `verify_apros_gate.py --dupes --strict` on the staged PR body -> MUST be `0/0`!
   - Push `git push -u origin feat/kagome-16site-exact-bound` and open PR with `gh pr create --repo Foundation-0/physics0 ...`.
   - Re-fetch live PR body (`gh pr view <NUM> --repo Foundation-0/physics0 --json body --jq .body`) and verify `verify_apros_gate.py --dupes --strict` `0/0` on the LIVE PR body!
4. **Fresh-Clone Integrity Check & Cleanup:**
   - Fresh-clone `origin/feat/kagome-16site-exact-bound` into `$HOME/.cache/pr_stage/physics0_kagome_16site_verify`:
     * Verify `sha256sum -c SHA256SUMS` RC=0,
     * Verify `verify_handoff.py` `3x` byte-identical,
     * Verify `fetch_and_verify.sh` syntax (`bash -n fetch_and_verify.sh`) and verify downloading `certificate/meta.json` from the live HF URL matches `CERTIFICATE_SHA256SUMS`.
   - Delete `$HOME/.cache/pr_stage/physics0_kagome_16site`, `$HOME/.cache/pr_stage/physics0_kagome_16site_verify`, and `$HOME/.cache/pr_stage/physics0_kagome_pr_body.md` cleanly.
5. **Write Compact Receipt (`<= 50 lines`):**
   Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/ASTRA07_HF_AND_PHYSICS0_SHIP_RECEIPT.md` with HF URL + commit SHA + file count, `Foundation-0/physics0` PR URL + commit SHA + tracked file count/size, byte-identity confirmation against `3x R4` (`892a0ff3704b...`), `verify_handoff.py` bound + `3x` SHA-256, `apros 0/0` (HF README, physics0 README, staged PR body, live PR body), and cleanup confirmation.
