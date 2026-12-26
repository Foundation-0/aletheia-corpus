# Limitations and Epistemic Boundaries (`LIMITATIONS.md`)

This project enforces strict separation between kernel-checked mathematics, external exact solver bounds, float64 numerical approximations, and empirical benchmarks.

## 1. Boundary Between Lean 4 Kernel Proofs and External Exact Solvers
- **Internally machine-checked in Lean 4.35.0 (`20,392` theorems):** All universal structural theorems (`tile_card_dvd`, `farkas_refutes_weak_tile`, `non_dvd_spectral_refutes_fuglede`, `product_lift_non_dvd`, `seven_not_dvd_six_pow`), all explicit witnesses (`M* = 144`, `Z_3^4` $\BH(6,3)$ + half-integral weak tile, `Z_4^4 x Z_2` $\BH(6,4)$, `BH(7,6)`, all 6 non-periodic Hajós witnesses, and the `Z_6` Farkas refutation), plus all `20,264` atomic small-group atlas theorems (`2 <= |G| <= 18` tiles & spectra; `2 <= |G| <= 12` non-tiles).
- **Externally established by exact SAT / MILP solvers (not yet DRAT/LP-replayed inside Lean 4):**
  1. Infeasibility of Galois-invariant strict-$(T_1) \wedge \neg(T_2)$ functional tilings for $1 \le M \le 143$ (SciPy HiGHS MILP).
  2. Non-existence of $6$-element spectral sets in $\Z_3^3$, $\Z_4^3$, and $\Z_4^4$ (CaDiCaL SAT + exhaustive canonical $\BH(6,4)$ row-profile scan).
  3. Non-existence of both-non-periodic Hajós factorizations for composite orders $20, 24, 27, 28, 30$ (CaDiCaL SAT).
  4. Full non-tile classification for orders $13 \le |G| \le 18$ (exhaustive Zig 0.17.0 `u128` classifier; Lean 4 directly certifies all $7{,}008$ tiles+spectra for $2 \le |G| \le 18$ and all $6{,}248$ non-tiles for $2 \le |G| \le 12$).

## 2. Scope of the $M^* = 144$ Minimality Theorem
- Theorem 3.1(1) rules out Galois-invariant (orbit-constant on $\gcd(x, M) = e$) positive-definite functional tilings satisfying strict $(T_1)$ and violating $(T_2)$ for $1 \le M \le 143$.
- Non-Galois-invariant functional tilings (where $f(x)$ varies within a $\gcd(x,M)$ orbit) are **not** excluded by our divisor-lattice MILP and remain explicitly open (Section 9, Open Problem 1 of `paper/main.tex`).

## 3. Exact Axiom Transparency
- `dist/AXIOMS.txt` audits 40 headline and contract theorems: 7 depend on zero axioms `[]`, 7 depend strictly on `[propext, Quot.sound]`, and 26 depend on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]` (entering via Lean 4.35 `Init` decidability lemmas such as `Int.decLe` and `List.Nodup`). Zero custom axioms, zero `sorry`, and zero `native_decide` exist anywhere in `lean/`.
- The toolchain's prebuilt `lean4lean.exe` binary in `leanprover/lean4:v4.35.0` fails with an incompatible `.olean` header even on Lean's own `Std.olean`, so it is honestly excluded and documented rather than worked around.

## 4. Real vs. Metaphor — Numerical & Quantum Studies
- **Eshkol v1.3.6 forward-AD** and **Tsotchke Moonlab + QGTL** are `numerical_approximation` float64 evaluations on small finite dimensions ($F_4, F_5, F_6$; $5$- and $6$-qubit uniform subset states with $|A|=8$). They provide geometric and information-theoretic insight into finite-group obstructions and **do not** prove asymptotic quantum speedup or fault-tolerant quantum advantage.
- **Experiment 2 (CSPRNG vs SplitMix64)** suffered heavy right-censoring at the $25{,}000$-step cap (`0/40` vs `1/40` solved) and returned `NULL_CONFIRMED` ($p_{\mathrm{Holm}} = 1.0000$). This is reported faithfully without post-hoc re-tuning.
- **C11 vs. scalar x86-64 Assembly benchmark:** On a 2,000,000-iteration microbenchmark, GCC 15 `-O3` auto-vectorized C11 (`35–39 ms`) outperformed hand-written scalar x86-64 GNU Assembly (`67–73 ms`). The x86-64 assembly kernel's primary scientific role is therefore independent differential cross-checking (`0` mismatches across `180,003` randomized checks), not speed superiority.

## 5. Peer Review Status
- This work is independent open research by Alexander Stephen Donahue and has **not** been peer reviewed.
