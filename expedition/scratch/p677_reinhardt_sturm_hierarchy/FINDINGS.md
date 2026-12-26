# P677 · Reinhardt Isodiametric Perimeter Gaps & Sturm-Chain Hierarchy ($n = 4, 6, 8, 16$)

- **Live PR:** `https://github.com/Foundation-0/incentre-lattices/pull/125` (`feat/reinhardt-sturm-hierarchy`, commit `61d4e9b`, folder `projects/reinhardt-sturm-hierarchy/`).
- **Lean `v4.36.0` Pure-`Init` (`ReinhardtSturmHierarchy.lean`):** **22/22 public theorems**, `#print axioms []` (`0` axioms/`sorry`/`native_decide`), `lake build RC=0`, `leanchecker --fresh RC=0`.
- **Exact-$\mathbb{Q}$ Python Cert (`verify_reinhardt_sturm.py`, `REINHARDT_STURM_CERT.json`):** `41/41` checks PASS, `0` floats, `0` bare `assert`s, `3× -I` bit-identical SHA-256, `6/6` staged PR files `aletheia audit-check --safety-scan PASS`.
- **SOP-25 Catch & Exact Gap Table ($\eta_n(P) = (R_n - P)/(R_n - G_n)$, $G_n = n\sin(\pi/n)$, $R_n = 2n\sin(\pi/(2n))$, $G_{16} = R_8$):**
  - $n=4$ Equilateral: $2\sqrt{2}$, $\eta_4^{\mathrm{eq}} = 1$; ceiling $R_4^2$: $y^2 - 64y + 512 = 0$.
  - $n=6$ General: $3(\sqrt{6}-\sqrt{2})$, $\eta_6^{\mathrm{gen}} = 0$; ceiling $R_6^2$: $y^2 - 144y + 1296 = 0$.
  - $n=8$ Equilateral (Audet–Hansen–Messine–Perron 2004): exact degree-6 minimal polynomial in $u = P^2/64$: $2u^6 - 18u^5 + 57u^4 - 78u^3 + 46u^2 - 12u + 1 = 0$, $P_{8,\mathrm{eq}}^* = 3.095609317476962\dots$, $\eta_8^{\mathrm{eq}} \in (0.43075739, 0.43075740)$ (`43.08%` open).
  - $n=8$ General (Audet–Hansen–Messine 2007): exact bidegree-$(32,8)$ elimination system $H(t,z)=0, H_t(t,z)=0$ ($z=P^2/64$), $P_{8,\mathrm{gen}}^* = 3.121147134059831\dots$, $\eta_8^{\mathrm{gen}} \in (0.00496881, 0.00496882)$ (`0.497%` open).
  - $n=16$ Equilateral (Bingane–Audet 2022 / `reinhardt16`): exact degree-12 $P_{16}(c)$ unique root in $(0.9808, 0.9809)$ (`9` real roots in $(-1,1)$, `10` total), $L_{16} = 3.13528788808861636639373682812225770\dots$, $\eta_{16}^{\mathrm{eq}} \in (0.08346515, 0.08346516)$ (`8.35%` open).
- **True Equilateral Doubling Ratio:** $\eta_8^{\mathrm{eq}} / \eta_{16}^{\mathrm{eq}} \in (5.16092490, 5.16092491)$ (one doubling — honestly scoped, no asymptotic law claimed).
