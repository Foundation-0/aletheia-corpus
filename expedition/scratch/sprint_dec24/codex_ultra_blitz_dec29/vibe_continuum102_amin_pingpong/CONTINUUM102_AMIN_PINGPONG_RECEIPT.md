# Continuum A_min ping-pong receipt

Date: 2026-12-30. Attack on the unregistered conjecture A_min ~ A_- exp((2/3) sqrt(c1/Ec)) from CHARGE_AND_SPIN.md section 3.

## Verdict on the formula

- Leading exponent exact: c1/x + x/(9Ec) - (2/3)sqrt(c1/Ec) is the perfect square (x - 3 sqrt(Ec c1))^2/(9 Ec x); min (2/3)sqrt(c1/Ec) at phi^4 = 9 Ec c1; no prefactor at leading order.
- Error law O(eps) relative in the log, eps = sqrt(c1/Ec), not O(c1/Ec). Dominant term: phi = |K| identification in the GR link, exactly +(4/3)eps (measured residual/eps -> 1.334).
- New exact next orders: wall link W = -(4/3) ln cos(w phi/2), w^2 = 2/(3Ec), next term +phi^4/(324 Ec^2) (+1/24 eps); a=0 GR link (r = 1 - d cos v, v - d sin v = 1/K) has c2 = -7d^2/(12 r_-^6) - d/(12 r_-^5) (verified to 1e-17, about -0.11 eps). Net patchwork residual about +1.2 eps.
- Regime boundary, exact for a=0: s^2(r_-) = (E - 4c1)/6, required E maximized at r_-, so E_c >= 4c1 (eps <= 1/2) is necessary to reach the inner horizon; below it the derivation has no valid balance point.
- Worst counterexample (Q=0, a=0.3, E_c=30) at E_c/(4c1) = 0.034; all nine registered cases satisfy the boundary (min margin 1.17). Spin apparently relaxes it ((0.7,0.3,30) at 0.84, small error).
- Sharpened formula: A_min = A_- exp((2/3)sqrt(c1/Ec)(1 + kappa eps + O(eps^2))), kappa about +1.2, valid for E_c >= 4c1.
- Spin-dominated cases at E_c=1e7: log-residuals 12-16x the charge-only patchwork (0.3%, 1.3%, 7.1% vs 0.02%, 0.08%, 0.6%); charged cases match. Unmodeled spin channels or 200-point grid error; flagged for phase 1.9->2.

## PR #106 update

- Commit de05d3ce7b0aed3e33b491ea7c966941c1e58c34 on feat/equilibrium-resolution-obstructions, pushed, verified on fresh clone.
- Files added (new subdirectory, no existing file touched): studies/equilibrium-resolution-obstructions/amin_attack/ with README.md, amin_attack.py, run_r4.py, OUTPUT.json, R4.txt, SHA256SUMS.

## Live comment

https://github.com/Foundation-0/continuum/pull/102#issuecomment-8206819803

## Verification status

- 3x R4 parity (-I -B / -I -O -B / -I -B -W error): all RC=0, empty stderr, byte-identical stdout, SHA-256 847f125bd965f22f247511323b209186c0c28c1ff88d6553c1e2d9525ea14dfb, reproduced on fresh clone, equal to OUTPUT.json; run_r4.py --check OK.
- SHA256SUMS: sha256sum -c all OK in amin_attack/ (5/5) and in the parent study directory (existing files untouched) on the fresh clone.
- apros gate --dupes --strict: 0 failures, 0 warnings on the pushed README.md, the staged comment file, and the live re-fetched comment body.
- Script checks 13/13 pass (exit 0): c1/A_- quadrature vs published table, formula column reproduction, RN-link coefficients vs analytic series, wall-link series, K(phi) coefficient 4/9, 4c1 boundary scan.

## Staging cleanup

$HOME/.cache/pr_stage/continuum_106_amin/ (repo and verify_clone) deleted after fresh-clone verification; no staging directories remain.
