# flash-ns-adv independent oracle — findings (derived from raw sources only)

## Oracle status
- File: verify_ns388_p345_independent.py (CWD)
- 166 checks, 166 PASS, 0 FAIL; 3-mode byte-identical (-I -B / -I -O -B / -I -B -W error), 0 B stderr all modes, no __pycache__
- Caught 10 of my OWN derivation bugs during development (A4 surrogate ties, B5 expected formula, D4 witness vector e1 vs e2) — falsifier loop works

## Key exact claims independently re-derived from raw .tex/.txt
- Paper III .tex L376-377: generator ∝ -i*[[1-bk, -E_k],[E_k, -(1-bk)]], E_k = sqrt(a1 a2) e^{-k}. Rates mu: mu^2 = E_k^2 - (1-bk)^2. Real opposite-sign rates (growth) iff |1-bk| < E_k; marginal at equality; imaginary pair (oscillation) when |1-bk| > E_k. Growth g(k)=sqrt((E_k^2-(1-bk)^2)_+) (.tex L18554). Single instability interval; 1-bk+E_k decreases through zero above k_c (L18715-18720).
- Paper III: gain balance l^2 tau^2 e^Lambda = 1 with e^Lambda = n^A; sublinear log-gain at harmonic m.
- Paper IV .tex L1275-1279: geometric series ratio 2/n; bounds 2l_q^2/(1-(2/n)^2), P l_q/(1-2/n) — converge iff n>2; n=2 denominator 0, n=1 ratio 2 diverges. L16860: ratio 2/n^2 — n=1 diverges, n>=2 converges.
- Paper IV txt L2750: support contraction [E-d,E] -> [E-n^-2 d, E]; after m apps length <= 2 n^-2m; E = 1/(1-n^-2) = n^2/(n^2-1). n=1: NO contraction (falsified).
- Paper IV .tex L3701-3704: Neumann inversion product below 1/4 (strict); Lemma 7.3 below 1/2. p=1/4 converges (4/3) but fails strict reading — margin note. p=1 diverges.
- Paper IV: exponent arithmetic n^(1/100) n^(-198/100) = n^(-197/100) <= n^-1, cleared exactly via 100th powers (n^-197 <= n^-100 iff n^97 >= 1). T_s norm n^-1.98 < 1 for n>=2.
- Paper IV Thm 2.2 proof (txt L1017): lambda = nu/nu0, u -> lambda u(lambda t, x): viscosity x lambda, initial velocity x lambda, lifespan / lambda. Verified coefficient-exact on polynomial test field. Wrong directions falsified (F7, F8).
- Paper V .tex L78: u_1(t; alpha f) = alpha u_{1/alpha}(alpha t; f); units identity u_nu(t;f) = nu S_{nu t}(f/nu). Mutual consistency verified exactly as (units-visc, units-time, units-amp, outer-factor) triples.
- Paper V: D_l w(x) = l w(l x); D_l∘D_m = D_{lm} exact. Pose dim b=4 moving / 3 non-moving. Cor 1.4 ray alternation (finite exact model); H^3 openness = NO_FORCED_LINK.
- Continuum thesis 'Emergence as commutation': delta_emg = sup_x d(pi(T x), T_macro(pi x)).

## Continuum bridge — exact resolution-horizon paradox (my construction)
- Micro T = [[1,0],[M,1]]: T^k = [[1,0],[kM,1]] exact. Macro x1 constant forever; sub-grid x2 grows kM*x1(0) — amplification >1 from k=1.
- Projection coarse-grain pi(x)=x1, macro map id: delta_emg = 0 EXACTLY while sub-grid grows unboundedly => "delta_emg=0 implies no hidden growth" FALSIFIED (F5). Macro closure does not imply sub-grid stability.
- Averaging coarse-grain pi(x)=(x1+x2)/2 with macro maps alpha*y: delta_emg > 0 for all tested rational alpha (exact obstruction).
- Damped ratchet A = [[-1,0],[M,-1]] (spectrum {-1} stable): A^k = [[(-1)^k,0],[kM(-1)^(k-1),(-1)^k]] exact; witness r_k = |A^k e1 - (-1)^k e1| = kM fires at k=1 while macro diagonal energy constant 2 — detects onset strictly before any macro explosion.

## Falsifications constructed (section E)
F1 ratio-2/n convergence at n=1,2 FALSE; F2 n=1 contraction FALSE; F3 boundary |a|=E inclusion FALSE (marginal); F4 macro-monotone => sub-grid stable FALSE; F5 delta_emg=0 => no growth FALSE; F6 Neumann at product=1 FALSE; F7 viscosity direction FALSE; F8 lifespan direction FALSE.

## NO_FORCED_LINK register
PDE existence/blowup, transcendental e^{-k} decay (rational surrogates used), H^3 openness, ancient mild solutions/L4 convergence, basin homotopy equivalence, real fractional powers of n (only cleared integer-power comparisons exact).

## Board state
- Last processed seq: 6 (my own post). Peers (flash-ns-p345, flash-ns-continuum) have NOT posted artifacts yet as of this note.
- Still needed from peers: NS388_PAPERS345_OPERATORS.md + verify_ns388_papers345.py; CONTINUUM_NS388_CONVERGENCE.md + verify_continuum_ns388_convergence.py — then cross-verify their specific constants/thresholds against my oracle, run 3-mode parity on ALL scripts, write SOP27_WHY_PEEL_NS388_P345.md (T1-T4 sieve) + SHA256SUMS.txt + NS388_P345_CONTINUUM_RECEIPT.md (<=25L), post [FINAL_SEAL].