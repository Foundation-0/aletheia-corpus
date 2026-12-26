PR: https://github.com/Moissanite-Labs/siliquant/pull/158 | HEAD: 2fadf9d5c8b40046c01e6c3ac67593be246a45ef (branch feat/quantized-birkhoff-schur-cohn-braid)
Original bundle HEAD: baa7d7a389e4aab00ed19f7369158dff1718c455 -> audit hardening commit 2fadf9d5c8b40046c01e6c3ac67593be246a45ef
Bundle: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant-birkhoff-schur-cohn-braid.bundle
Bundle SHA-256: 6e9331de3cb96ff16662eb695c73e6954498eb7be865655e46be7554452f8b1c (git bundle verify RC=0)
PR body: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_BODY_S1_BIRKHOFF_SCHUR_COHN_DEC13.md
Python parity: python3 -I -B / -I -O -B / -I -B -W error outputs byte-identical; certificate stable across runs.
Certificate SHA-256: dc35e82b130aef35142e3cf48959564ec44bd29328c2a446c0ffeef7b6c06519
Coarse INT4 witnesses (unquantized doubly stochastic, rho=1):
 W2C rho(Hq)=17/16, 8-pass gain (17/16)^8=1.624 (sq 2.637928), Schur unstable.
 W3C rho(Hq)=17/16, 8-pass gain 1.624 (sq 2.637928), Schur unstable.
 W4C rho(Hq)=9/8, 8-pass gain (9/8)^8=2.565 (sq 6.583250), Schur unstable.
Fine dyadic boundary witnesses: rho=1+k/2^35, Schur unstable, 8-pass ones gain (1+k/2^35)^8 (~1):
 B2K1 k=1, B2 k=2, B3 k=2, B4 k=4. Identity I2 rho=1 margin 0, Schur not strict.
Repair (symmetrize + contract alpha=(1-2^-23)/R): all 9 cases dilated Schur at 1-2^-24 PASS;
 repaired radius <= 1-2^-23 (Gershgorin), 8-pass ones gain sq = 0.99999809 < (1001/1000)^2 PASS.
 Symmetrized-unscaled Schur FAILS for all 9 cases (contraction essential).
Non-normal NN2 [[1-2^-23,1/2],[0,1-2^-23]]: rho=8388607/8388608 Schur stable dilated stable,
 ||H^8 e2||^2 = 16.999971 (norm ~4.123 > 1.5); symmetrized rho = a+1/4 > 1 Schur unstable.
Binary64: 1+2^-53 -> 1.0 float Jury 0 vs exact negative; (1+2^-35)(1-2^-35)=1-2^-70 -> float prod 1.0,
 float Jury 0 vs exact -1/1180591620717411303424. Both misclassify flags 1 in Python and C.
Mutants: 90 total, 90 killed, 0 false accepts (Python and C agree).
C11: -O3 output byte-identical to Python; -O1 -fsanitize=address,undefined run RC=0 output identical
 (ASAN_OPTIONS=detect_leaks=0 needed in sandbox: LeakSanitizer blocked under ptrace, not a code fault).
C throughput: BENCH checks_per_sec=315442486 (2x2 exact i128 charpoly+Jury; >=20M gate PASS).
Lean: 26 theorems (homogenized Int denominators + universal repaired W2C non-expansiveness), lake build 0 warnings RC=0, leanchecker --fresh RC=0; 0 Classical.choice, 0 sorryAx. check.sh: ALL CHECKS PASSED.
Temp clone /tmp/ship_s1_siliquant removed after push + PR #158 open; study is the only change.
