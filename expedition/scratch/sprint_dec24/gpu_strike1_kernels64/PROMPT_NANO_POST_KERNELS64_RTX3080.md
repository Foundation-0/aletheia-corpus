# Post Verified RTX 3080 (`sm_86`) Hardware Replay Comment to `Moissanite-Labs/kernels#64`

## Inputs
- Staged comment: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md`
- Hardware receipt (for verification): `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/ASTRA_GPU_STRIKE1_RECEIPT.md`
- Output receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/NANO_POST_KERNELS64_RTX3080_RECEIPT.md`

## Exact Steps
1. **Pre-Post Gate Checks (Fail-Closed):**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md" --dupes --strict` and confirm `0 failure(s), 0 warning(s)`.
   - Confirm the staged comment has:
     - `0` disclosure footers (`Automated posting by agentic team with human oversight`), AND
     - Check live `Moissanite-Labs/kernels#64` (`gh pr view 64 -R Moissanite-Labs/kernels --json body,comments`) to confirm the thread ALREADY contains at least 1 disclosure footer (so posting without a footer satisfies once-per-thread with zero duplicates!).
     - `0` internal tracking IDs (`LPI-`, `SOP-`, `V19`, `Track S`, `CS-`, `K-06`, `AUDIT-`), `0` `/home/` paths, `0` em-dashes (`—`), `0` model/vendor/CLI names.
2. **Post Live Comment & Read-Back Verification:**
   - Post via `gh pr comment 64 -R Moissanite-Labs/kernels --body-file "$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md"`.
   - Capture the live comment URL and ID (`#issuecomment-...`).
   - Fetch the posted comment body back via `gh api repos/Moissanite-Labs/kernels/issues/comments/<id> --jq .body` into a temp file in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_k64_rtx3080/` and run `verify_apros_gate.py <live_file> --dupes --strict` (`0 failure(s), 0 warning(s)`).
   - Remove the temp dir `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/post_k64_rtx3080/` cleanly.
3. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/NANO_POST_KERNELS64_RTX3080_RECEIPT.md` with exact live comment URL, comment ID, pre-post & live read-back `apros` results (`0/0`), thread footer count check, and SHA-256 of the posted comment.
