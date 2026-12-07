# Mission: Fix 2 CI Blockers on Foundation-0/aletheia#146 -> 100% CI Green + Post [BLINDED PASS]

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Repo: `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit @ ad8ea09b7bb4`, PR #146).
R8 audit report: `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R8_DEC04.md` (unanimous 2-arch DELTA PASS `0 P0 | 0 P1`, withheld `[BLINDED PASS]` comment solely for these 2 CI housekeeping blockers).

## Exact Fixes (3 Surgical Items)
1. **CI Blocker 1 (`evidence-tracks`):** Re-run `evidence/track-s166-aletheia-cs27-cs29-hardening/verify_s166_cs27_cs29.py --write` (and update `REPORT.md` line 99 if it embeds the pinned SHA!) so `s166_cs27_cs29_certificate.json` matches `_strict_zone_b.py` (`ed5777d5`) and passes `--verify-only` `3x -I` cleanly!
2. **CI Blocker 2 (`verify-r4-r5` 120s timeout):** Edit `.github/workflows/aletheia-ci.yml:45-47` to pass `--timeout 300` to `audit-check` so `run_all` (`~130s` on GH runners) does not time out at `120s`.
3. **Tiny P2 Polish (`test_cite_witness.py:2469,2474`):** Replace vacuous `bool(res)` with explicit status/verdict assertions (do NOT touch `_strict_zone_b.py` so SHA stays `ed5777d5` & R8 `0 P0 | 0 P1` delta remains bit-for-bit untouched!).

## Verification & Ship
- Verify `3x -I` `run_all.py` (`449/449`), `verify_s166_cs27_cs29.py` PASS, `audit-check --safety-scan --include-host-hygiene PASS` (0 leaks, 0 host paths, 0 internal IDs).
- Commit cleanly on `feat/cs33-cs34-cite-audit`, push standalone (`git -C ... push origin feat/cs33-cs34-cite-audit`), poll `gh pr checks 146 -R Foundation-0/aletheia` (using `schedule` or brief wait — do NOT spin sleep loops; if checks take >2 min, check once cleanly or wait via `schedule` 90s!).
- Once PR #146 CI is GREEN, post concise `[BLINDED PASS]` verification comment on PR #146 (standalone `gh pr comment`, ZERO model/CLI/internal IDs in public comment!).
- Write receipt to `$HOME/Projects/expedition/scratch/ALETHEIA_146_CI_GREEN_RECEIPT.md`. Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
