# CFRP mast envelope and continuous clearance · 11 December 2026

Local checkout `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3q-cfrp-masts`
Branch `feat/mast-buckling-envelope-cert` is clean, one commit above `main` at `9f54e98`.
Commit `593f31db401a3b6863779dd4311e867fd94de11b`

## Findings

- All three remote heads and merged PRs #4–6 inspected. The fix tree matches main and the endpoint study is an ancestor.
- Advances open #1 through the continuous periodic fold. Open #2 concerns winding paths and remains separate.
- Both replays checked 3,248 quartics and 16,240 coefficients over all real fold parameters.
- Minimum distances are b/√2 for nonincident bars and h for incident bars trimmed by h.
- Spherical collars containing the end caps admit a common setback exactly when outer radius r < b/6.
- Socket sweep is a quarter turn. Cell volume compaction lies in [3.316582489, 3.316582491].
- Four switches isolated at R/t ∈ (70.0786, 70.0787), L/R ∈ (107.4714, 107.4715),
  misalignment ∈ (0.1248413, 0.1248414) rad and e/R ∈ (1.3394, 1.3395) in separate cases.
- First whole-newton Euler false passes are 48,870 (kink), 1,432 (shell), 4,078 (column) and 3,535 (Brazier).
- The equivalent-column model uses M = eP and shear yield stress in the kink numerator.
- Physical hinge compliance, laminate calibration and nonlinear combined loading remain unverified.

## Verification

- Run `bash studies/mast-envelope/check.sh` from the checkout. Study and certificates are under `studies/mast-envelope/`.
- All 15 unit tests, 7 legacy controls and prior clearance checks passed in all three isolated modes. Stdout matched byte for byte.
- Python and standalone checked C11 each accepted four controls and rejected 66/66 distinct mutations.
- GCC -O3 -Wall -Wextra -Werror and ASan/UBSan passed. C rejects overflow, including intermediate products.
- Clean staged replay peaked at 117,180 KiB RSS. CPU only. No Lean/Lake, paid APIs, pushes or PRs.
- `sha256sum -c SHA256SUMS` passed for 31 files. Four archived titles were redacted. The tracked hygiene scan passed.
