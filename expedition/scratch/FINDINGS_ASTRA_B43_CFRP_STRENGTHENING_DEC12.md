# CFRP flexure companion · 12 December 2026 (US Central)

- Open for review at https://github.com/aska-physical/cfrp-strengthening/pull/23
- Branch `feat/krawczyk-aci440-continuous-envelope` targets `main`.
- Head `9cf06828a3b8288fc432508880dbf8518507a389` from `217220a7792492c40bf33528ddc21dfab5fc4d15`.
- 11 new files under `tracks/exact-krawczyk-tolerance-envelope/` only. No deletions or edits.
- Clean worktree, remote head verified, mergeable. Checked open PRs #7, #21 and #22.
- Hosted CI (one query) — [verify (3.11)](https://github.com/aska-physical/cfrp-strengthening/actions/runs/49043961306/job/150856724431) SUCCESS, [verify (3.12)](https://github.com/aska-physical/cfrp-strengthening/actions/runs/49043961306/job/150856724148) SUCCESS.

## Evidence

- VERIFIED — All ten printed values and the 6 in trial match. Both test variants agree with the locked checker.
- Track 1 c lies in [7.492687122886, 7.492687122887] in. Design moment is 481.738686 kip-ft rounded.
- Concrete service fails the additional screen at 3.379428 versus 2.40 ksi.
- PROVEN — The README gives the sufficient root, cell coverage and discrete dominance arguments.
- VERIFIED — Simultaneous crushing and debonding at 8 in. The 15 in yield kink defeats the midpoint inverse.
- Four corners clear 406.86 kip-ft, but the midpoint gives 406.858669. A separate binary64 case misses both limits.
- 132 C rows independently replayed. 57 nominal passes, 54 box passes, 15 nondominated.
- Least area 0.360 in² with at least 0.124711 kip-ft margin. Least area per nominal gain at 0.660 in².
- Synthetic seven-input boxes, nominal area and gain, common density, fibre fraction and length, hypothetical 1.10 multiplier.
- The retained strength assumption of 80% is conditional. No fire rating or design approval.

## Validation

- `sh tracks/exact-krawczyk-tolerance-envelope/check.sh` passed on Python 3.11, 3.12 and 3.14.
- Eight tests and byte-identical replay under -I -B, -I -O -B and -I -B -W error.
- Strict C11 -O3 and -O1 ASan/UBSan passed with matching rows. Optimized sweep measured 674,187 designs/s.
- `make verify` passed. Isolated certificate regeneration preserved all bytes on 3.11 and 3.12.
- `uv run --no-project --with pytest --python 3.12 python -B -m pytest -q -p no:cacheprovider` passed 18 tests.
- Final two-version check took 25.4 s, maximum child RSS 52,808 KiB. GPU disabled and bytecode writes disabled.
- Reproduction inputs and expected output are in `cases.py` and `expected.txt`. Hosted CI covers the original workflow.
