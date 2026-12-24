# Brief: Resume & Finish `Moissanite-Labs/weft` PR for `Paired-RoPE Hermitian Lift`

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/weft_paired_rope_pr` (branch `feat/paired-rope-hermitian-lift` ALREADY exists with partial `memory/` files!).

## Fast Finish Steps (Do NOT start over — inspect existing `memory/` files first!)
1. Inspect what is already in `memory/` (`git status`, `ls -la memory/`).
2. Finish `memory/paired_rope_hermitian/verify_paired_rope_hermitian.py`:
   - Keep the full 419-check verification as default OR `--full` (do NOT re-run the slow 10m full sweep 3x inside this worker if `--fast` takes <10s; wait — run full mode ONCE or verify the full script is bit-exact with `scratch/sprint_dec24/paired_rope_hermitian_probe/verify_paired_rope_hermitian.py` whose 3-mode R4 SHA-256 `475b64722694c486...` is already verified, AND run all 3 R4 modes on `--fast` (`<15s` per mode!) so GitHub Actions CI completes in `< 45 s`!).
   - Make sure `--fast` runs ALL algebraic `Fraction` proofs, `2x2`/`4x4`/`8x8` live XOR with RoPE ON (`100.00%`, `drift <= 1e-14`), Latin square & intercalate counterfactuals, and all `6/6` planted faults (`0` bare asserts, empty stderr, byte-identical 3-mode R4 stdout).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, finish `memory/paired_rope_hermitian/README.md` (`apros`-clean, `0` em dashes, `0` internal IDs, `0` host paths, `0` model names, `WEIGHTS=0`, `SHA256SUMS`), add minimal CI workflow check (do not collide with PR `#528`), and run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes` on BOTH `README.md` AND the staged PR body file (`exit 0`, include `> Automated posting by agentic team with human oversight.` at bottom, zero `@`-mentions).
4. Commit, `git push -u origin feat/paired-rope-hermitian-lift`, open PR via `gh pr create --repo Moissanite-Labs/weft --body-file ...`, verify live PR body passes `verify_apros_gate.py --dupes`, and check `gh pr checks <N> --repo Moissanite-Labs/weft`.
5. Write a `<= 15L` receipt with PR URL, commit SHA, and CI status to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_WEFT_PAIRED_ROPE_PR.md`.
