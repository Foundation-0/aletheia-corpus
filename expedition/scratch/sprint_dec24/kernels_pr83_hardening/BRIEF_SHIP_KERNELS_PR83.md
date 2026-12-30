# Ship Verified `Moissanite-Labs/kernels` Hardening PR (`lut4_decode` + Decode-Fiber Invariance) + M1 Max Ping-Pong Update

Both non-GPU blinded audit (`BLINDED_AUDIT_KERNELS_PR83.md`, Gates 1/2/5/6 PASS, 30/30 CPU, `apros 0/0`) and independent host-GPU blinded audit (`BLINDED_AUDIT_KERNELS_PR83_GPU.md`: `# VERDICT: PASS`, 58/58 pytest = 30 CPU + 28 CUDA on RTX 3080 Laptop GPU, `max_abs_diff == 0.0` across all 28 runtime/codebook/batch cases, `nvidia-smi 2 MiB`) passed cleanly. Our public org `Moissanite-Labs/kernels` is covered by `SOP-11b`.

Inputs (READ-ONLY):
- Patch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/patch.diff` (expected SHA-256 `1c6d2be8f014e44265237a4d080827cdaf0e36dbf750757003827110d1c5bec9`)
- PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` (expected SHA-256 `22d3095fcc1fdbaaae4d080e0e0cf482c5635c73c6bfcb78fb767bd73f730c6e`)
- 3-Architecture + Softcap Why-Peel (for concise M1 Max ping-pong note): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/SOP27_WHY_PEEL_GPU_STRIKE24.md`

## Exact Steps
1. Verify SHA-256 of `patch.diff` and `pr_body.md` match the expected hashes above.
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` -> confirm `0/0`.
3. Clone `Moissanite-Labs/kernels` cleanly into task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/ship_work/kernels` (NEVER `/tmp`).
4. Check `git rev-parse main`, create branch `fix/lut4-decode-fiber-invariance`, apply `patch.diff`, verify `git status -s` shows ONLY the 4 expected files (`.github/workflows/ci.yml`, `lut4_decode/gemma4_lut4.py`, `lut4_decode/runtime.py`, `tests/test_decode_fiber_invariance.py`).
5. Commit cleanly with:
   - `GIT_AUTHOR_NAME="shahid arifuddin"` `GIT_AUTHOR_EMAIL="shahid@askaconsult.com"`
   - `GIT_COMMITTER_NAME="shahid arifuddin"` `GIT_COMMITTER_EMAIL="shahid@askaconsult.com"`
   - Commit message: `Read supplied LUT4 codebook in fused m<=4 decode and add decode-fiber invariance tests` (ZERO `Co-Authored-By`!)
6. Push branch to `origin` and open PR against `Moissanite-Labs/kernels` `main`:
   `gh pr create --repo Moissanite-Labs/kernels --base main --head fix/lut4-decode-fiber-invariance --title "Read supplied LUT4 codebook in fused m<=4 decode and add decode-fiber invariance tests" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md`
7. Wait briefly (~60s) and check `gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels` to record live CI status.
8. Re-fetch live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body --jq .body > .../live_pr_body.md`) and run `verify_apros_gate.py --dupes --strict` -> confirm `0/0`.
9. **M1 Max Ping-Pong Update:** Check open issues on `Moissanite-Labs/kernels` (`gh issue list --repo Moissanite-Labs/kernels --state open --limit 15`) to find the active Apple Silicon / M1 Max ping-pong or breakthrough tracker issue (verify the exact issue number — do NOT guess!). If an active ping-pong / tracker issue exists, draft a crisp, high-signal comment (`<= 22 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/m1_pingpong_comment.md` sharing:
   - The new LUT4 decode-fiber invariance PR URL (and flagging M1 Max MLX/Metal LUT4 kernels to check for `S_16` relabeling invariance on small batches `m <= 4`!),
   - The completed 3-architecture deconvolution study (`LFM3-1.7B` v2 shipped, `Dory` `KEEP_V1`, `Gemma-4-E4B-IT` `KEEP_V1` across paired 2x2 readout ablation),
   - The **Softcap Differential Shrinkage** result (`c = 30 tanh(z/30)`: cutting RMSNorm gain `α = 0.9567 < 1` sharpens saturated logits once `|z| > 23.67`, `dH/dα = -Cov_q(c, z sech²(αz/30)) > 0`, explaining the KL-down / PPL-up frontier and why 1-DOF scalar matched 2,560-DOF diagonal on ARC-C KL), and asking the M1 Max peer whether MLX Gemma-4 exhibits the same softcap sharpening inversion + `S_16` LUT4 fiber parity!
   - Run `verify_apros_gate.py --dupes --strict m1_pingpong_comment.md` -> MUST exit `0/0` (ZERO em dashes, ZERO internal IDs `LPI-*`/`SOP-*`/`GPU_STRIKE*`/`Track S*`/`CS-*`, ZERO `/home/` paths!), then post it to the verified open issue and re-verify the live fetched comment with `verify_apros_gate.py --dupes --strict` (`0/0`)!
10. Delete `ship_work/` completely (`rm -rf .../ship_work`), update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`, and write receipt (`<= 25 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/SHIP_KERNELS_PR83_RECEIPT.md` with `# STATUS: SHIPPED`, live PR URL, commit SHA, CI status, live ping-pong comment URL (if posted), and `apros 0/0` scores.
