# Track S246 R3 Polish + Blinded Confirmation (246 Pure-Init Lean Theorems)

Work strictly as ONE agent. Do NOT invoke subagents or Claude. `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.

## Target
`$HOME/Projects/expedition/track-s246-bruhat-tits-kjet-bregman/`
- Peer A (`vibe`) ALREADY passed R2: `PASS 0C/0H/0M/1L (PROMOTE=YES)`.
- Peer B (`muse`) gave `CONDITIONAL_PASS 0C/1H/3M/4L` — read `$HOME/Projects/expedition/verification/reports/AUDIT-S246-R2-PEER-B.md` for the exact H/M/L list.

## Steps
1. Read `verification/reports/AUDIT-S246-R2-PEER-B.md` and close EVERY Critical, High, Medium, and practical Low finding cleanly in `track-s246-bruhat-tits-kjet-bregman/` (zero weakening, zero shortcuts!).
2. Verify ALL local gates:
   - `lake build` (`0` warnings, `0` errors) and `lake env lean VerifyAxioms.lean` (`246` decls $\subseteq$ `[propext, Quot.sound]`).
   - `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_strike3.py` and `test_strike3_r5.py` (`0` warnings, `100%` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s246-bruhat-tits-kjet-bregman --safety-scan --include-host-hygiene` (`0` findings!).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` (`100%` kill rate, `null_mutant` passed!).
3. Stage ONE clean blinded snapshot at `$HOME/.cache/aletheia-snaps/s246_r3_audit/` (strip any model/vendor/CLI/internal-ID names from prompt!) and run blinded re-verification via `muse`:
   `muse exec --model muse-wonder-full-1.0 --prompt-file <PROMPT> --workspace $HOME/.cache/aletheia-snaps/s246_r3_audit --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`
   (Prepend `"Work strictly as ONE agent; NEVER invoke workflow/subagent tools"` in the prompt, zero model/CLI/tier names!). Save report to `$HOME/Projects/expedition/verification/reports/AUDIT-S246-R3-PEER-B.md` and delete the snapshot directory cleanly afterward!
4. Write concise `<=10`-line receipt (verdict, `0C/0H/0M` count, `PROMOTE`, SHA-256s) to `$HOME/Projects/expedition/scratch/EXT_S246_R3_RECEIPT.md`.
