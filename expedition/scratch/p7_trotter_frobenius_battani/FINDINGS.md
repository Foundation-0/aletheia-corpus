# EXP-P7-TROTTER-WRP-PARITY — Stage-1 Exact Certification

- Cert: `P7_TROTTER_FROBENIUS_BATTANI_CERT.json`, 131/131 checks passed, bit-identical under
  `python3 -I -B`, `-I -O -B`, `-I -B -W error`. SHA-256:
  `c3ce0083d06396e56fa9257b0b7713be2ad470a954af1d1f013799adfb672595`
- P1 telescoping: prod U - prod V = sum_k (V_<k) E_k (V_>k) + sum_{a<b} (V_<a) E_a (V_mid) E_b (U_>b)
  exact over Q for 2x2/3x3, r=2..6. Centered bound eta_tot + C(r,2) delta^2 < r delta.
- P1 Strang witness A=[[0,1],[0,0]], B=[[0,0],[1,0]]: S2-e^{h(A+B)} has zero h^1,h^2 terms;
  h^3 = -(1/24)([A,[A,B]]+2[B,[A,B]]); asymmetric S1 h^2 = (1/2)[A,B] != 0.
- P2 char-0: e_0^T J_n^k 1 = 3^k, 3^16 = 43046721; over F2, J_n^16 mod 2 has row weight 3
  (offsets 0,+-16) for n=33,35, m=0..4; trinomial(16;a,b,c) odd iff (a,b,c) in
  {(16,0,0),(0,16,0),(0,0,16)}; ratio 3^15 = 14348907.
- P3 Al-Battani: crd^2(th)=2R^2(1-cos th), crd^2(th)+crd^2(pi-th)=4R^2, rationalized bisection
  (2R^2-crd^2(th/2))^2 = R^2(4R^2-crd^2(th)); T_{m+1}=2cT_m-T_{m-1}, u_{m+1}=x u_m-u_{m-1};
  Pell T_m^2+(1-c^2)U_{m-1}^2=1 identically over Q for m=1..12 and t in {1/2,1/3,2/3,1/5,3/4}.
- Lean blueprint (Pure-Init v4.36.0): mathlib `Matrix` over `Rat`; telescoping by
  `Finset.sum` induction on r; Frobenius via `CharP (ZMod 2)` + `add_pow_char_pow`; Chebyshev via
  `Polynomial.Chebyshev` recurrences and `T_sq_add_U_sq` (Pell) specialized to rational Pythagoreans.
