# Claims Ledger — `MultistateTowers`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #09, #20, #35, and #36 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact k=4 palindromic label-count digit lift at density rho*(4) = 5/9 > 1/2 (unique bad carry path (1,2,2,3) with cost +2 > 0, finite radices q=9,27,45, exact energy identity, C_4(5/9) < 2.608 < 2.828) | Lean 4.35.0 kernel (`DigitLiftK4.*`, 5 theorems) | Kernel-proved |
| C2 | First 4-band (m=4) k=6 label-histogram lift shattering 2-band optimum 3/5: density 11/18, explicit zero-column-sum integer Farkas functional certifying all 512 paths (32 good -> 0, 8 bad -> {1,5} in both orientations), C_6(11/18) < 5.366 < 5.414 < C_6(3/5) | Lean 4.35.0 kernel (`MultiBandK6.*`, 4 theorems) | Kernel-proved |
| C3 | Universal odd-abelian-group Bregman zero-Hessian local stability (D^2 E_3(p_0)[delta,delta] = 3(sum delta)^2 = 0 on sum delta = 0) + critical beta_c(G) brackets + 2D corners transfer C_angle <= C_4c < 2.505332603 | Lean 4.35.0 kernel (`BregmanStability.*`, 5 theorems) | Kernel-proved |
| C4 | Independent pure-stdlib Python verification of k=4 polytope, s=1,3,5 slices, k=6 4-band Farkas matrix, odd-group zero-Hessian, beta_c brackets, and adversarial negative controls | Independent Python oracle (`scripts/verify_multistate_towers.py`) | Computationally cross-checked (100% match) |
