# Mission: Surgical Hotfix on Live Foundation-0/aletheia PR #146 (R7 P1-1, P1-2, & CI timing flake)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Target repo: `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (branch `feat/cs33-cs34-cite-audit` -> live PR #146).
Audit report to read (targeted slices): `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R7_DEC04.md`.

## Exact Fixes Required (Keep Surgical & Clean)
1. **P1-1 (`_strict_zone_b.py:1187-1209`, `_seek_raw_for_vis`):** Eliminate per-span `64 KiB` rescan/bsearch (`9.73s` @ `140 KB` -> `<0.05s` via monotonic O(N) cursor / precomputed index). Also verify `sop12`/`law2b` 5K spans drops `<0.1s`.
2. **P1-2 (`_strict_zone_b.py:1420-1454`, `scan_unicode_counts`):** Eliminate `O(D*N)` `str.count` loop (`3.74s` @ `512 KB` `131K` Plane-4 `Cn` -> `<0.05s` via single-pass `collections.Counter` / direct tally).
3. **CI Flake (`test_cite_witness.py:2295`, `0.2001s >= 0.2s`):** Add regression tests for P1-1 (`140 KB` multi-span) and P1-2 (`512 KB` `131K` Plane-4 `Cn`) with generous CI-safe bounds (e.g., `<0.5s` or `O(N)` scaling ratio) and make `test_cite_witness.py:2295` resilient against CI runner jitter while still catching `O(N^2)` regressions. Also fix any trivial P2s in `AUDIT_WAVE_B_ALETHEIA_R7_DEC04.md` that take <5 lines cleanly (e.g., inline `/GS1 null` if simple).

## Verification & Agile Push to PR #146
- Verify `3x -I` `run_all.py` bit-exact (`0` bare asserts), `100%` mutation kill on changed modules, Lean `4.36.0` `leanchecker --fresh RC=0`, and `audit-check --safety-scan --include-host-hygiene PASS` (0 secrets, 0 host paths, 0 internal IDs).
- Commit cleanly on `feat/cs33-cs34-cite-audit`, push standalone (`git -C ... push origin feat/cs33-cs34-cite-audit`), post brief hotfix comment on PR #146 (`gh pr comment 146 -R Foundation-0/aletheia ...`, standalone), and check `gh pr checks 146 -R Foundation-0/aletheia`.
- Write receipt to `$HOME/Projects/expedition/scratch/HOTFIX_ALETHEIA_146_RECEIPT.md`. Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
