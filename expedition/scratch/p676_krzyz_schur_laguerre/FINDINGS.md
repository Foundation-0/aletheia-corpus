# P676 Krzyz-Schur-Laguerre Exact-Q Certification — Findings

- n=2 Schur envelope: max |A2| = 2t (0<t<=2, at a1=0,|a2|=1) and 2t(t-1) (t>=2, |a1|=1); 1-atom critical t* = phi^2 = (3+sqrt5)/2 in (2618/1000, 2619/1000).
- Minimal Taylor degrees M_n (exact Sturm, zero roots in (0,inf) of 2T_M +/- e_hi*A_n): M2=4, M3=6, M4=8, M5=9, M6=11.
- Peak ratios rho_n = max |a_n^1atom| / (2/e), certified upper bounds: rho2=0.83996, rho3=0.75012, rho4=0.68983, rho5=0.64539, rho6=0.61068 — all < 1, strictly decreasing in n; rho2 < 0.85 as predicted.
- Laguerre recurrence n A_n = (2n-2-2t) A_{n-1} - (n-2) A_{n-2} verified exactly for n=2..8.
- n=3 Toeplitz: det T3 = (1-a1^2)^2 (1-a2^2) >= 0 exactly (note: independent of a3; the stated (1-a3^2) factor does not hold). A3(1,...) <= 2 on the real boundary grid with equality at a1=a2=0, |a3|=1 (3-fold symmetric extremizer A3 = -/+2t).
- SHA-256 (bit-identical under python3 -I -B, -I -O -B, -I -B -W error): 5d1735788bcbde73e3ee93d0a97f598a09891eda6b614a1586af1d2d659b6bc6
- Pure-Init Lean 4.36.0 scope: Sturm-chain root counting over Q[t] + e_hi/T_M rational enclosure lifts each bound to a transcendental-free polynomial positivity proof.
