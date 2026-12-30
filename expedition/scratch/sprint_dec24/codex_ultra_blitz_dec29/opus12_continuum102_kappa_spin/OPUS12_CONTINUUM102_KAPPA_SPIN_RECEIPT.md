# Receipt: kappa with spin for Foundation-0/continuum 102 and 106

Date: 2026-12-29 local (2026-12-30 UTC).

## Published

| Item | Value |
|---|---|
| Study commit on PR 106 | `0dcd4496cc6c6c757392d5eb4b4669e1730b188b` (parent `de05d3c`) |
| Path | `studies/equilibrium-resolution-obstructions/kerr_newman_kappa_spin/` |
| Files | README.md, verify_kerr_newman_kappa_spin.py, predictions.json, R4.txt, SHA256SUMS |
| Reply on PR 102 | https://github.com/Foundation-0/continuum/pull/102#issuecomment-8209109556 |
| Source read on PR 102 | head `9e1dea3`, section 3 text from `810b088` |

## Result

ln(A_min/A_-) = (2/3) e (1 + kappa e + ...), e = sqrt(c1/E_c), kappa = C(a,Q) + S(a,Q) ln(E_c/c1).

- S = [Q^2 (B + 1/A) - 4 r^2/A]/(48 r^2 c1), r = r_-, A = r^2 + a^2, B = atan(a/r)/(a r).
- a = 0: S = (3d - 1)/(24d), zero at Q^2 = 8/9. Q = 0: S = -1/(24 r_- c1).
- C = -1/8 + c2/(6 c1^2) + 2 S (1 + ln 3c1) + I0/(3 d c1). c2 is elementary. I0 is a computed integral over constant-K slices, elementary at a = 0.
- C(0,Q) = 0.396859, -0.177032, -1.150849 at Q = 0.5, 0.9, 0.99.
- C(a,Q) = 34.0708 (0.3,0), 22.4629 (0.6,0), 19.8534 (0.9,0), 0.1103 (0.3,0.5), 0.6456 (0.6,0.5).
- Spin residuals of 1.3% and 7.1%: mainly c2, the second-order area of the slices next to the ring. Runs give 1.01316 and 1.07098.
- New: c1 changes sign at a = 0.99621677 (Q = 0). The leading law fails beyond it.

## Verification

| Check | Outcome |
|---|---|
| Three modes, PR clone and fresh clone | exit 0, 0 bytes stderr, stdout sha256 `4ba2b70d1dccd4fcca43bffe969d84d60c107f5472c249ed867a8a08ffa35e87` in all six runs |
| Checks in the default run | 69 of 69 pass |
| Planted errors | 18 of 18 rejected with exit status 1; the run without an error exits 0 |
| Stored values | all runs of the full equations made on two grids by `--write` (exit 0) |
| sha256sum -c, fresh clone | 4 of 4 OK |
| Prose gate, `--dupes --strict` | README, staged comment, live comment: 0 failures, 0 warnings |

`--full` was not run separately after `--write`. The check code was edited after `--write`; the code that computes the data was not.
Default run: about 20 s alone, about 70 s with three at once.

## Departures from the brief

- With spin the equations are partial differential equations in time and angle, not ordinary ones. The solver treats them as such.
- C(a,Q) with spin is not fully closed: I0 is numerical.
- The derivation is a formal matched expansion without an error bound. It is not a proof.
- Kappa concerns the first bounce. It predicts none of parts A to E of PREREGISTRATION_QUIET_STRETCH_SPIN.md. The table gives the smallest areas of the nine runs, whose four-digit values were already public.
- At E_c = 30 to 300 the next order is out of range for four of the nine points, and at three points the leading formula is closer than the version with exact slices.
- For Q = 0 a blind fit does not resolve S.
- Commit message carries no tool attribution, following the rule on tool names.

## Open

- `amin_attack/README.md` on PR 106 still states the old c2 at a = 0 and a constant kappa near 1.2. The new README and the comment correct both. The old file was not edited.

## Cleanup

Removed: `continuum_kappa_spin` (two clean clones, nothing unpushed) and `continuum_opus12` under the stage cache. Working scripts remain in `work/`.
