# Package Audited Pure-Math Study Bundle (`ski_conservation_cube_and_mod_p2_differential_rings`) for `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ski_conservation_cube_and_mod_p2_differential_rings`.

## Source Files (DO NOT cite internal filenames, IDs, or model names in the public bundle!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_13d_ski_diff_rings/LOCAL13D_SKI_DIFF_RINGS_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_13d_ski_diff_rings/verify_local13d_ski_diff_rings.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_QWEN137_L13D_VERDICT.md` (`PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 2` — you MUST completely close `P1-1` and both `P2-1`, `P2-2`!)

## Mandatory Audit Fixes (CRITICAL!)
1. **Close `P1-1` completely:** Remove the invalid right-edge-sum potential proof for pure `$S$` terms (its exact delta is `2 - |x|`, NOT `|y| + 2`; explicitly note the counterexamples `$S(SS)SS$` (`Delta=0`) and `$S(S(SS)S)SS$` (`Delta=-2`)!). Directly and exhaustively verify ALL `429` pure-`$S$` 8-leaf trees inside BOTH `verify_ski_diff_rings.py` AND `independent_oracle.py` (no skipping pure-`$S$` trees!) so the full `109,824` 8-leaf `SK` census has 100% direct exhaustive coverage with zero unproved lemma gap! (And if you also check general pure-$S$ size-preserving steps, state ONLY what is rigorously proved/verified!)
2. **Close `P2-1` completely:** Fix the inaccurate claim "No multiple of $p^2$ occurs in the factorials" — give the exact Legendre $p$-adic valuation / range statement verified by code.
3. **Close `P2-2` completely:** Remove all dangling `RECEIPT.md` references; point cleanly to `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt`.

## Exact 9-File Deliverable Layout
Create exactly 9 files in CWD:
1. `README.md` (`apros --dupes --strict 0/0`, British spelling, zero em/en dashes, zero internal IDs/host paths/model names)
2. `MANUSCRIPT.md` (`apros --dupes --strict 0/0`, complete self-contained proofs, explicit finite-census scope, counterexamples, no undefined `N0`/`N1`/`N2` shorthand)
3. `CERTIFICATES.json`
4. `verify_ski_diff_rings.py` (100% exact stdlib `int`/`Fraction`, zero floats, zero bare `assert`s — directly verifying ALL 109,824 8-leaf SK trees including all 429 pure-S trees, BW/BCW 3-leaf div, SK 7-leaf div, SK 9-leaf exact cycle, B-only max steps `n-4`, and `Z/p^2Z` polynomial = Taylor functions!)
5. `independent_oracle.py` (0-shared-code independent verifier recomputing the conservation cube, affine bounds, pure-S 429-tree check, 7-leaf/9-leaf SK witnesses, and `Z/p^2Z` Taylor ring identities!)
6. `mutate_ski_diff_rings.py` (paired semantic mutants with `crash_as_kill=0`, `wrong_scorer=0`, tested under BOTH `-I -B` and `-I -O -B`)
7. `verify_bundle.py` (supports `--root . --check`, verifies `SHA256SUMS.txt` + verifier + independent oracle + mutation suite)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`8/8 OK` covering the other 8 files)

## Final Mandatory Gates (ALL must pass!)
- `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
- 4-mode byte-identical parity of `verify_bundle.py --root . --check` under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`.
Return a <=12-line receipt with exact 4-mode stdout SHA-256, `8/8 OK`, mutation kill count, `apros 0/0`, and `LEAKS=0`.
