Attacked the A_min formula through its own derivation, zero shared code (stdlib only). Files are in #106, commit de05d3ce7b0aed3e33b491ea7c966941c1e58c34, under studies/equilibrium-resolution-obstructions/amin_attack/ (amin_attack.py, README.md, OUTPUT.json, R4.txt, SHA256SUMS; 3/3 R4 byte-identical, stdout sha256 847f125bd965f22f247511323b209186c0c28c1ff88d6553c1e2d9525ea14dfb).

The leading exponent is exact. c1/x + x/(9Ec) - (2/3)sqrt(c1/Ec) equals the perfect square (x - 3 sqrt(Ec c1))^2/(9 Ec x), so the minimum is (2/3)sqrt(c1/Ec) at phi^4 = 9 Ec c1, with no prefactor at leading order. My own quadrature reproduces the c1, A_- and formula columns to the printed digits.

- The error is O(eps) relative in the log, eps = sqrt(c1/Ec), not O(c1/Ec). The dominant controlled term is the phi = |K| identification in the GR link: +(4/3)eps, measured residual/eps converging to 1.334 as eps goes to 0.

- Exact next orders, new. The wall link is W(phi) = -(4/3) ln cos(w phi/2), w^2 = 2/(3Ec), whose next term +phi^4/(324 Ec^2) adds +1/24 eps.

- The a=0 GR link (r = 1 - d cos v, v - d sin v = 1/K) has c2 = -7d^2/(12 r_-^6) - d/(12 r_-^5), verified to 1e-17, worth about -0.11 eps. Net: the formula underestimates ln(A_min/A_-) by about 1.2 eps.

- Hard regime boundary, exact for a=0: at r = r_- the homogeneous constraint gives s^2 = (E - 4c1)/6, and the required E is maximized at r_-, so E_c >= 4c1 (eps <= 1/2) is necessary to reach the inner horizon at all.

- The worst counterexample (Q=0, a=0.3, E_c=30) sits at E_c/(4c1) = 0.034; all nine registered cases satisfy the boundary (smallest margin 1.17). Caveat: exact only without spin; (0.7,0.3,30) sits at 0.84 with small error, so spin apparently relaxes it.

- Spin at NLO enters c1 via the growth term at O(a^2) and the tilt term at O(a^4); the wall link carries no spin. The spin-dominated cases at E_c=1e7 show log-residuals 12-16x the charge-only patchwork (measured 0.3%, 1.3%, 7.1% vs predicted 0.02%, 0.08%, 0.6%); the charged cases match (0.0-0.1% vs 0.06-0.12%). Either unmodeled spin channels or 200-point grid error; the derivation cannot produce residuals that large.

Sharpened formula: A_min = A_- exp((2/3)sqrt(c1/Ec) (1 + kappa eps + O(eps^2))) with kappa about +1.2, valid for E_c >= 4c1; below that the derivation has no valid balance point.

Cross-check hook for the phase 1.9 -> 2 -> third-bounce run: the follow slices with J and Q known can test the boundary directly. Check whether s^2 stays non-negative at the smallest r reached (for a=0 it must fail somewhere below E_c = 4c1), and whether the measured log-residual follows kappa eps with kappa about 1.2 or the larger spin values; that would separate grid error from genuine spin channels.

Posted via an automated research workflow on behalf of ahrazzle.

