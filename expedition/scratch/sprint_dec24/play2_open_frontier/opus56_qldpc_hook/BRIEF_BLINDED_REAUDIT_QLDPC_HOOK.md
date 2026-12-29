# Blinded Delta Re-Audit (Gate 3 + Integrity): QldpcHook

You are an independent, blinded verifier. Do NOT trust prior receipts; verify every item directly from files on disk.

## Targets
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
- Prior audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_AUDIT_QLDPC_HOOK.md`
- Output report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK.md`

## Efficiency Rule
Batch file checks into 1–2 commands so you finish in under 15 turns.

## Delta Checks Required (Prior Audit Already Passed Gates 1, 2, 4, 5, 6, 7)
1. **Immutability of all 30 non-README files:** Verify `sha256sum -c SHA256SUMS` inside `deliverable/` (`31/31 OK`, `0` strays, sorted, self-excluding, `0` `.lake/` or `__pycache__/`). Verify `README.md` is the ONLY file modified relative to the prior `SHA256SUMS` (check against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/FIX_QLDPC_HOOK_README_RECEIPT.md`? No — verify independently by checking `git`/mtime + checking `0` `sorry`/`admit`/`axiom`/`native_decide` across all `.lean` files!).
2. **Gate 3 Verification (Every Single One of the 9 Prior Blocking Items):**
   Inspect `deliverable/README.md` side-by-side against EVERY `.lean` declaration cited in `BLINDED_AUDIT_QLDPC_HOOK.md`:
   - `QldpcHook/Averaging.lean:276,:318,:355,:382,:452`
   - `QldpcHook/Bicycle.lean:57,:90,:137`
   - `QldpcHook/Hook.lean:24,:60,:249,:286`
   - `QldpcHook/Base/Tanner.lean:30,:47`
   - `QldpcHook/Circuit.lean:297,:305`
   - `QldpcHook/LiftedProduct.lean:362`
   - Plus the Li et al. (arXiv:2509.26494) abelian two-block 3+3 attribution!
   Confirm ZERO remaining omitted hypotheses, ZERO overstatements, and 100% verbatim alignment between `README.md` and the Lean theorem statements.
3. **Prose & Hygiene Regression Check:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/README.md` -> MUST be `0 failure(s), 0 warning(s), RC=0`.
   - Scan `deliverable/README.md` for host paths, usernames, internal IDs, em dashes, or broken links (`0` allowed).

## Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_REAUDIT_QLDPC_HOOK.md` (`<= 40` lines). Line 1 MUST be strictly `# VERDICT: PASS` or `# VERDICT: FAIL`.
