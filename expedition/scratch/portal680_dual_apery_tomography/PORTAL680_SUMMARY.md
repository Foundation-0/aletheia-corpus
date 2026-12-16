# Portal 680 Dual Apery Tomography Summary
arXiv:2612.09118; P_p(X)=sum_k (-X)_k^2 (X+1)_k^2/(k!)^4, R=(2X+1)(17X(X+1)+5).
A(y)=sum A_n y^n, A_n=sum_k C(n,k)^2 C(n+k,k)^2; U=exp(B/A), q=yU, W_E=A U^E.
Primes 5..43, all 0<=n<p (276 pairs per eps level).
U integral: True; U[:4]=[1,12,222,4900].
y(q)[:5]=[0,1,-12,66,-220]; mirror revert exact to q^12.
PF L=theta^3-y(2theta+1)(17theta^2+17theta+5)+y^2(theta+1)^3 annihilates
  all 3 Frobenius solutions to y^12 (117 coeffs); C/A-(B/A)^2/2=0 to y^12,
  so f2/A=(log q)^2/2 and (q d/dq)^3 kills 1, log q, (log q)^2/2 (to q^12).
Transcribed F1: L ?= (A^2 sqrtDelta)^{-1} theta_q^3 (f/A), Delta=1-34y+y^2:
  FAILS at y^2 for f=1 by -35 (recorded; solution-space cube above holds).
Dual binomial: [eps]C(n+eps+k,k)=C(n+k,k)(H_{n+k}-H_n) exact in Q[eps]/eps^2
  (338 checks, n,k<=12); P_p'(n)=sum_k 2(H_{n+k}-H_{n-k})T_k(n) (552 checks).
eps^0: P_p(n)=A_n in Q, hence mod p^3 (276). eps^1: P_p'(n)=[y^n]A logU mod p^2 (276).
eps^2: P_p''(n)/2=[y^n]A(logU)^2/2 mod p (276); with eps=p this is Thm 3.6 mod p^3.
Telescoping LHS(n)=0 mod p^3 (276) and LHS'(n)=0 mod p^2 (276), all p,n.
Morita bridge: unit-harmonic H^{(p)}_m = H_m mod p^2 for m<p (276);
  crossing a multiple of p gives pole p*(H_{n+k}-H_n)=1 mod p (4260 checks):
  continuous eps-shift has no floor(sk/p) staircase/carry poles (sharp obstruction).
Bridge: dual_eps1_harmonic_equals_AlogU_mod_p2
Obstruction: morita_crossing_pole_floor_staircase_vs_continuous_eps/transcribed_F1_fails_y2_by_-35
Lean candidate: dual_binomial_harmonic_and_telescoping_mod_p3
Checks 7136/7136 PASS. CERT_SHA256=4304910e28dc7fa9e81276e00aab85f474935c85bab627bf923f1426d30cd14a
Verdict: PASS
