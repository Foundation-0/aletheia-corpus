# P652 / P650 Quasimodular–SOS Certification Findings

- Pillar 1 (P652): for all n in [2,120], k in {6,8,10,12,14}: b_k(n) integral
  (exact /6, /24 with remainder-0 checks), b_k(n) >= 0, and b_k(n) = 0 iff n prime.
- Exact divisor-pair decomposition (Lean Pure-Init liftable): b6 term
  f(d)=d(n^2-n+1-d^2) with f(1)+f(n)=0 and proper divisors strictly positive;
  b8 term f(d)=d(d^2-1)(n^2-d^2) >= 0, vanishing only at d in {1,n}.
- Pillar 2: printed Cor 1.4 fails exactly as stated — b6(144)=792577 = 1 mod 3;
  p=31: b8,b10,b12 = 17,28,17 mod 31 (b6 masked 0); p=127: b10,b12 = 122,10 mod 127
  (b6,b8 masked 0). Repaired law b_k(2^{dp}n+2^{dp-1}) = 0 mod p verified for all
  p in {3,5,7,11,13,31,127}, k in {6,8,10,12}, n in {0,1,2,3,5,7}, via exact
  multiplicativity and sigma_r(2^{dp-1}) = 0 mod p (mod 9 for p=3), odd r <= 11.
- Pillar 3 (P650): Thm 3.7 u0+(1-s)u1 = 1 in Q[s] for r=1..12 with Gram diagonal
  entries >= 1/(r+1) (n<=3, r<=5); Thm 3.8 box tensor partition expands to 1 in
  Q_r(g_1..g_n) with nonnegative rational coefficients (n<=3, r<=3).
- Gate: 4417 checks, 0 failures; cert bit-identical under -I -B, -I -O -B, -I -B -W error;
  aletheia safety scan PASS (0 leaks / 0 bare asserts / 0 unseeded RNG).
