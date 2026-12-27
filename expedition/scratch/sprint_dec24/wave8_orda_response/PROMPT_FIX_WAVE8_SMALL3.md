# Close Remaining M1 Max (`orda-aska`) Wave-8 Audit Items on `kernels#56`, `weft-loom#57`, and `silic0n#12`

M1 Max (`orda-aska`) posted three clean R2 ARM64 verification reviews (`00:05:12–14Z`) showing nearly all R1 findings closed and only 2–3 small concrete items left on each PR:
1. **`Moissanite-Labs/kernels#56`** (`https://github.com/Moissanite-Labs/kernels/pull/56#issuecomment-8107042406`):
   - Remaining: `D6` (`16/27` mutants survive), `D5` (workspace truncation), `D3` (`.data.zero_()` scope note).
2. **`Moissanite-Labs/weft-loom#57`** (`https://github.com/Moissanite-Labs/weft-loom/pull/57#issuecomment-8107042730`):
   - Remaining: `check.sh` digest gap, `F8` post-condensation (`zono_condense(x, 0)` + `fresh_sym=1`), `8/33` surviving mutants.
3. **`Foundation-0/silic0n#12`** (`https://github.com/Foundation-0/silic0n/pull/12#issuecomment-8107043081`):
   - Remaining: minor helper validation left (all R1 confounds closed + live Apple7 `b=64` vs `b=0` check passed!).

## Instructions (Read Each Live Comment & Fix Every Single Remaining Item Cleanly!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
2. Read the exact full text of all three live `orda-aska` review comments via `gh api`:
   - `repos/Moissanite-Labs/kernels/issues/comments/8107042406`
   - `repos/Moissanite-Labs/weft-loom/issues/comments/8107042730`
   - `repos/Foundation-0/silic0n/issues/comments/8107043081`
3. For EACH of the 3 PRs (one at a time, using a clean temporary git worktree off the PR branch in `/tmp/wt_wave8_<name>`, deleted after push!):
   - Fix EVERY remaining defect honestly (no weak tests, no bare `assert`s, no `/home/` paths, no internal IDs).
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`) on all Python verifiers and confirm 100% mutant kill / check pass!
   - Regenerate `SHA256SUMS` and confirm `sha256sum -c SHA256SUMS` 100% OK!
   - Commit & push to the existing PR branch (`git push`).
   - Draft a concise, plain, direct reply in Raz's voice (check whether disclosure footer is already in thread — do NOT duplicate it!), pass `verify_apros_gate.py --dupes --strict` (`0/0 PASS`) pre-post AND on live read-back after `gh pr comment`, and clean up the temporary worktree!
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/WAVE8_SMALL3_RECEIPT.md` (`<=25` lines) listing for each of the 3 PRs: commit SHA, reply comment URL, `3x R4` stdout SHA-256, `SHA256SUMS` count, mutant kill counts, and live `apros 0/0` confirmation.
