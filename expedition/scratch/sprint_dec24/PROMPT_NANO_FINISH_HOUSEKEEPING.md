# Finish Batched GitHub Housekeeping, `silic0n#22` CodeQL Cast Fix & Remaining M1 Max Cross-Silicon Reviews

You are a crisp, focused light-tier engineering worker (`vibe / mistral-5-0-nano`). A previous `mistral-5-0-flash` worker worked through parts of `[REDACTED_SECRET:private_org_ref]#39`, `V7` Desalination PR, `definition#38`, and `math0#365` before hitting its 20m deadline (leaving `/tmp/ci_fix_def39`, `/tmp/ship_v7_def`, `/tmp/review_def38`, `/tmp/review_math0`).

**MANDATORY EXTERNAL WRITING RULES (READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
- ZERO internal IDs (`V1`, `V2`, `V7`, `R1`/`R2`/`R4`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Track S*`, `EXP-*`, `Wave-*`, `Round-*`).
- ZERO `/home/` or local paths anywhere in committed files, PR bodies, or comments.
- ZERO em-dashes (`—`, U+2014).
- Gate EVERY drafted PR body / README / comment with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) BEFORE posting AND on live read-back AFTER posting!
- Once-per-thread footer: `> Automated posting by agentic team with human oversight.` ONLY if not already present in that thread.
- Keep CPU light (`<= 2` workers), zero GPU (`CUDA_VISIBLE_DEVICES=""`).

## Exact Checklist (Check Live GitHub First — Do NOT Duplicate Already-Completed Work!)

1. **`[REDACTED_SECRET:private_org_ref]#39` (GFM Grid Sync PR):**
   - Run `gh pr checks 39 --repo [REDACTED_SECRET:private_org_ref]` and `gh pr view 39 --repo [REDACTED_SECRET:private_org_ref] --json headRefOid,state`.
   - If CI is already GREEN: just record SHA + CI status in receipt!
   - If `run-all` / `run-all-optimized` is still failing on `unfiltered_steps`: finish the fix in `/tmp/ci_fix_def39` (`-ffp-contract=off -fno-fast-math` + bounded chaotic divergence check), verify `-I -B`, `-I -O -B`, `-I -B -W error`, refresh `SHA256SUMS`, push, and record CI status.

2. **`V7` Desalination Second-Law Study PR on `[REDACTED_SECRET:private_org_ref]`:**
   - Check `gh pr list --repo [REDACTED_SECRET:private_org_ref] --state open --limit 10` to see if `study/desalination-second-law-bounds` PR is ALREADY opened!
   - If ALREADY opened: verify its live body passes `verify_apros_gate.py --dupes --strict` (`0/0`) and record PR URL + SHA + CI checks!
   - If NOT yet opened: finish opening it from `/tmp/ship_v7_def` (source `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable/`), verify `apros 0/0` + all 3 Python modes + `SHA256SUMS`, open PR, live read-back `apros 0/0`, record PR URL + CI status.

3. **`Foundation-0/silic0n#22` (Clockless Prover + DI-Verifier PR) CodeQL Fix:**
   - Run `gh pr checks 22 --repo Foundation-0/silic0n` and inspect CodeQL comment (`gh api repos/Foundation-0/silic0n/pulls/22/comments`).
   - Clone/checkout `study/clockless-prover-di-verifier` into `/tmp/fix_silic0n22`, fix the `int` multiplication overflow cast in `sim.cpp` (cast operands cleanly to `int64_t` / `uint64_t`), re-compile & run the study's verification suite (`-I -B`, `-I -O -B`, `-I -B -W error`), refresh `SHA256SUMS`, verify `sha256sum -c SHA256SUMS`, commit & push, and check `gh pr checks 22 --repo Foundation-0/silic0n`!

4. **Remaining Cross-Silicon x86_64 Reviews on `[REDACTED_SECRET:private_org_ref]#38`, `Foundation-0/math0#365`, `Moissanite-Labs/kernels#63`:**
   - For EACH of the 3 PRs, first check `gh pr view <num> --repo <owner/repo> --json comments` to see if `ahrazzle` already posted a cross-silicon verification reply!
   - If ALREADY posted: verify it passed `apros` and record its URL (do NOT double-post!).
   - For any PR NOT yet replied to: check out cleanly, run independent x86_64 CPU/exact/Lean verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `sha256sum -c SHA256SUMS`; for `kernels#63` verify all 5,501 combinatorial triples + non-affine `g16`/`g256` maps and note that the combinatorial threshold transfers directly to Ampere shared-memory LUT4 gather), draft crisp `apros --dupes --strict 0/0` reply, post, and live read-back `apros 0/0`!

5. **Write Receipt & Clean Up Temp Dirs:**
   - Write `<= 45` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/VIBE_HOUSEKEEPING_DEC27_RECEIPT.md` listing exact URLs, SHAs, CI states, and `apros 0/0` checks for all 6 items above.
   - Remove `/tmp/ci_fix_def39`, `/tmp/ship_v7_def`, `/tmp/fix_silic0n22`, `/tmp/review_def38`, `/tmp/review_math0`, `/tmp/review_kernels63`, `/tmp/review_def38_comment.md`, `/tmp/review_draft_silic0n_21.md`.
