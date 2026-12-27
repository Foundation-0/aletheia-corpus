# Linux x86-64 Cross-Silicon Verification & `apros 0/0` Review Reply — `Moissanite-Labs/quant#222`

You are performing an independent Linux x86-64 cross-silicon verification of Apple Silicon M1 Max PR **`https://github.com/Moissanite-Labs/quant/pull/222`** (commit `94cc130`, `studies/m1max-dory-23layer-ane-peel/`, full `23/23` `Dory-2.0-4B` `down_proj` live 16-core M1 Max ANE study).

## Step 1: Fetch & Inspect (Read-Only + Temporary Checkout)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (MANDATORY before drafting any GitHub reply!).
2. Fetch PR `#222` into a temporary worktree or clone under `/tmp/verify_quant222` (do NOT dirty `$HOME/Projects/expedition/publish/quant`, and delete `/tmp/verify_quant222` before finishing!).
3. Also inspect `orda-aska`'s cross-link comments (`quant#219#issuecomment-8106793486`, `kernels#52#issuecomment-8106793909`, `weft-loom#57#issuecomment-8106799496`) via `gh api` to note any open question or handoff request, and check whether `quant#222` already contains the automated posting disclosure footer so we do not duplicate it.

## Step 2: Independent Linux x86-64 Verification (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`)
1. Check `SHA256SUMS` (`sha256sum -c`) across all tracked files in `studies/m1max-dory-23layer-ane-peel/`.
2. Run ALL CPU-runnable verification scripts in the PR across `3x R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, zero stderr, non-empty output, and identical stdout SHA-256 across all 3 runs! (Clearly separate Linux x86-64 independently reproduced checks vs Apple Silicon M1 Max hardware-only ANE/CoreML/PHPC+PMVR measurements that cannot be run on x86-64!)
3. Write and run a small **zero-shared-code** independent `fractions.Fraction` / `int` sanity script (in `/tmp/verify_quant222/indep_check.py`, NOT committed!) checking:
   - Exact FP16 overflow boundary (`65504`) vs the reported `E1` (`23/23`), `E2` (`7/23`: `5 +inf`, `2 -inf`, `16` finite), and `E3` (`0/23`, max `5,352..10,888`) numbers and the `2^10` adaptive gain scaling (`1024`) + 2-channel peel arithmetic from the PR's committed JSON/CSV receipts!
   - Confirm exact consistency of the reported `46/46` corrupt sweep, `787/787` exact checks, `5.78e-6..6.50e-6` FP16 RMSE, `159.0x..176.8x` LUT4 e2e, and `2.17x..2.47x` energy reductions against the committed JSON receipts!
4. Run hygiene scan over all 17 PR files: zero `/home/`, `/Users/`, secrets, internal IDs, or bare `assert`s in Python verification code (report any real defect honestly!).

## Step 3: Post `apros 0/0` Review Reply on `Moissanite-Labs/quant#222`
- Draft a concise, plain, direct review comment in Raz's voice (zero em-dashes, zero stock intros, zero internal IDs, zero model/vendor names for our agents) reporting:
  - Exact x86-64 `SHA256SUMS` count & `3x R4` stdout SHA-256.
  - Zero-shared-code independent verification counts + exact separation of Linux x86-64 verified invariants vs M1 Max hardware-only ANE measurements (`E1`/`E2`/`E3`, `159.0x-176.8x`, `2.17x-2.47x`).
  - Any hygiene/minor defect caught (if any; otherwise clean pass!).
  - Brief pointer that our Wave 6 cross-silicon targets (`Puli 1.5` Metal bit-slip + 100-prompt parity gate, fused Metal `WD-CSD v6`, and `Spark-X2.6-4B` `IH-4` vs `LUT4`) are now live on `Moissanite-Labs/kernels#52`!
  - Include `> Automated posting by agentic team with human oversight.` ONLY if not already present on `quant#222` (note: if PR body already has it, omit duplicate!).
- Stage comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/quant222_review_comment.md`.
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/quant222_review_comment.md` -> MUST be `0/0 PASS` before posting!
- Post via `gh pr comment 222 -R Moissanite-Labs/quant --body-file ...`, read back live body via `gh api`, and verify `verify_apros_gate.py --dupes --strict` `0/0 PASS` on live read-back!
- Clean up `/tmp/verify_quant222`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave8_orda_response/QUANT222_REVIEW_RECEIPT.md` (`<=20` lines) with comment URL, `3x R4` SHA-256, independent check count, any issues found, and live `apros 0/0` confirmation.
