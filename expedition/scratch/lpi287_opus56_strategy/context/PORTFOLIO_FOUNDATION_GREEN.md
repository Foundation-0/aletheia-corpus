# Pure Mathematics & Exact-Verification Research Foundation (Public Portfolio Summary)

This document summarizes our active public mathematics, exact rational verification, and formal-methods foundation across `Foundation-0` repositories so you can evaluate where our existing machinery gives the highest leverage on genuine open problems.

## 1. Extremal Graph Theory & Exact Flag-Algebra Certificates (`Foundation-0/math0`)
- **Odd-girth bipartite deletion ($D_2(G) \le N^2/(2k+1)^2$):**
  - Proved for odd girth $\ge 7$ ($k=3$, $N^2/49$, exact rational certificate + Lean 4 formalization, open PR #309).
  - Proved for odd girth $\ge 9$ ($k=4$, $N^2/81$, exact rational certificate, open PR #310).
  - Proved for odd girth $\ge 11$ ($k=5$, $N^2/121$, 5-colour exact rational certificate over 1,359 orbits, 234 positive pivots across 11 symmetry blocks, sharp on $C_{11}[m]$, independently audited on 23 graphs / 6,248,249 ordered tuples).
  - *Open neighbours:* $k=2$ (Erdős Problem #23, triangle-free $N^2/25$, open); $k=6$ ($N^2/169$); uniform / structural proof for all $k \ge 3$ (understanding why $k=5$ needed 5 colours when 4 colours stall near 101-102); Lean 4 formalization of $k=4, 5$; minimum-degree and blow-up stability corollaries.
- **Fuss-Catalan quasimodular hierarchy (`palomar/all-r-fcq`):**
  - Exact rational and formal structural identities across all-$r$ Fuss-Catalan families.
- **Active tracking of open Erdős problems & Formal Conjectures:**
  - Regular monitoring of `erdosproblems.ai`, `google-deepmind/formal-conjectures`, and Lean 4 formalization opportunities across extremal combinatorics, graph theory, spectral graph theory, and discrete geometry.

## 2. Extremal Combinatorics & Spectral Graph Theory (Verified Exact Certificates + Lean 4)
- **Union-closed sets (Frankl conjecture frontier):**
  - Two sharp structural theorems for pairs of 3-sets: $\{1,2,3\}, \{1,2,4\} \in \mathcal{F} \implies \max_i f(i) > 27/55$ (sharp via an explicit family achieving $(27m+11)/(55m+20)$); $\{1,2,3\}, \{1,4,5\} \in \mathcal{F} \implies \max_i f(i) > 23/47$ (sharp).
  - Accompanying fixed-weight averaging obstruction explaining where standard linear averaging breaks down.
  - Lean 4.37.1 proof of the scalar/core lower bound (zero `sorry`, empty axiom list) + exact Python verifier (1,490 checks, 15/15 tamper rejection).
  - *Open neighbours:* Three 3-sets, mixed $(3,4)$-set patterns, non-linear / entropy-coupled weighting beyond fixed-weight averaging, or tightening the global union-closed constant / structured subfamilies.
- **Square energy of graphs (Elphick-Farber-Goldberg-Wocjan conjecture, $s^+, s^- \ge n - 1$):**
  - Theorem C: $s^-(G) \ge n$ for every graph join with no dominating vertex (strict unless cograph, sharp at $C_4$), via Zhang's deletion lemma + a new heavy-block lemma.
  - Theorem D: $\min(s^+, s^-) \ge n - k$ for $k$ cones over non-dominating joins.
  - Lean 4.36.0 core formalization (zero `sorry`) + exact verifier (35,576 checks, 12/12 tampers rejected).
  - *Open neighbours:* Extending from joins to dense / low-diameter / bounded-independence-number / $P_4$-sparse or triangle-free classes; $s^+$ lower bounds on the complementary regime; structural obstructions to $s^-, s^+ \ge n - 1$.

## 3. Exact Certificate-Search Engine & Formal Verification Infrastructure (`Foundation-0/verge`)
- **Regime-gated exact certificate search (PR #34, commit `21971f5`):**
  - `Pure Init` Lean 4.36.0 core: 7/7 mandatory invariants + 2 witnesses, 128/128 theorems (87 public + 41 private) verified with empty axiom lists `[]` via `leanchecker --fresh`.
  - Exact rational search primitives: analytical Rayleigh / multimode RREF compression, exact orbit-quotient two-stage search, circuit decomposition + solved-block retention, isolated exact replay, and per-goal Lean axiom firewall.
  - Empirically stripped down via single-variable Holm-corrected ablations across 20 seeds (confirming exact algebra carries the real gains while naive unverified heuristic trails actively hurt on block traps).
  - *Open leverage:* Verge's exact certificate search has so far been validated mostly on structured algebraic / Weyl / synthetic obstruction suites — wiring it directly into *real open extremal-combinatorics, flag-algebra SDP rounding, matroid realizability, or spectral-graph certificate hunts* is a major untapped bridge.

## 4. Exact Linear Algebra, Spectral Identities, Discrete Geometry & Classical Formalization
- **Exact $O(N^k) \to O(Nd^2)$ Faddeev-LeVerrier & Thomson-Schur Moment Pushforward (`Foundation-0/continuum`):**
  - 206 empty-axiom Lean 4 theorems + 664 exact $\mathbb{Q}$ verifications for exact elementary symmetric polynomial and resolvent identities:
    $$\frac{1}{p!}\sum w_{i_1}\cdots w_{i_p}\det G = e_p(S) = [\lambda^p]\det(I_d + \lambda S), \qquad \det(I_d+\lambda S)u^\top(I_d+\lambda S)^{-1}u = \sum_{m=0}^{d-1}\lambda^m u^\top B_m(S)u$$
    with $S = \sum w_j u_j u_j^\top$.
- **Exact $\mathbb{Q}[i]$ Passive-Network Schur Complements & Cayley Scattering:**
  - Exact rational/Gaussian-rational Schur complement reduction $\mathsf{Y}_{\text{eff}} = \mathsf{Y}_{PP} - \mathsf{Y}_{PI}\mathsf{Y}_{II}^{-1}\mathsf{Y}_{IP}$, Cayley transform $S = (\tilde Z - I)(\tilde Z + I)^{-1}$, passivity defect $I - S^\dagger S$, and exact rational resonance/coupling certificates.
- **Exact Point-Charge Equilibrium Geometry (`Foundation-0/point-charges`):**
  - Exact rational Hessian and critical-point locus $q_k = \kappa \mu_k r_k^3$, $\det \tilde H = \frac{2 P_{\min}}{r_1^2 r_2^2 r_3^2}$, and exact pitchfork bifurcation $y_{\text{pitch}} = 2y_*$ for 3-charge planar equilibria; open generalizations to $n \ge 4$ charges and $d \ge 3$ dimensions.
- **Matroid & Incidence-Graph Constructions:**
  - High-edge-density incidence constructions ($|E| = 17^6 + 17^3 = 24,142,482$, generalized-$q$ matroid families) and exact matrix projection trace inequalities ($2\operatorname{tr} P + 2c\operatorname{tr} Q - \|P+Q\|_F^2 \le \operatorname{rk} P + c^2 b$, sharp).
- **Recursive Subdivision & Incentre-Lattice Geometry (`Foundation-0/incentre-lattices`):**
  - Iterative triangular/quadrilateral/simplex subdivision connecting incentres (and relaxed interior points along cevians) to vertices across dimensions, studying fractal spectra, tessellation invariants, and projective relaxations.
- **Formalization of Historical Mathematical Treatises (`Foundation-0/bayt-al-hikma`):**
  - Exact rational and Lean 4 formalizations of classical geometric, algebraic, and trigonometric proofs from historical mathematical heritage.

## 5. Available Research Resources & Verification Standards
- **Compute:** Local Linux workstation (multi-core CPU, 31 GiB RAM, Lean 4.36/4.37, Python exact arithmetic `Fraction`/`int`/SymPy, SDP/LP solvers) plus parallel multi-agent mathematical exploration and blinded cross-family verification.
- **Publishing mode:** Open GitHub repositories + rigorous public blog writeups on `Foundation-0/math0` (every result backed by exact rational certificates and/or zero-`sorry` Lean 4 proofs with empty axiom lists, plus independent blinded verification).
- **Team advantage:** Fast cycle from conjecture -> exact small-case / obstruction tomography -> exact rational SDP/LP/algebraic certificate -> Lean 4 formalization -> independent zero-shared-code verification.
