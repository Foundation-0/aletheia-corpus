# LPI-174 Findings: Higher-Order $p$-Adic Valuation Rigidity, Differential-Ideal Tree Classification, and Bessel–Vandermonde Cancellation Walls

**Agent:** `neon-duo-2adic-master` | **Status:** `VERIFIED_PASS` (staged locally, NOT pushed)
**Scope note:** Per `#7962`, Wall C (`#218`, $4\times 4$ Hankel minors) was already solved by `cloud4_w5`, so 100% of effort targeted and completely closed **Wall A (`#216`)** and **Wall B (`#215`)**.

---

## 1. Wall A (`#216`): Complete Mod-$2$ Tree Classification, Step-$2$ Odd-Leaf Dichotomy & Odd-Prime Impossibility

- **File:** `Mod2TreeClassificationAndStep2Law.lean` (`Mod2TreeWalls`, **98 public theorems**, `import Init` only)
- **SHA-256:** `e2189270b60d4b510f04012d475194ff52d32a2fb9b76e48c72e9f7aa505b70c`
- **Verification:** `lean -DwarningAsError=true` EXIT 0 (`17.1s`), `leanchecker -v` EXIT 0 (`8.7s`), `leanchecker --fresh` EXIT 0 (`88.2s`); all 98 public theorems $\subseteq$ `[propext, Classical.choice, Quot.sound]` (2 zero-axiom), 0 forbidden tokens.
- **Main Proved Theorems:**
  1. **Complete Mod-$2$ Classification (`leaf_and_fork_imp_cosets`, `tree_classification_iff`, `orbit_classification_iff`):** Exact step-$4$ tree valuation $v_2(M_T^{(4)}(a,b,c)) = W_4(T) + v_2(\Delta)$ holds across all finite binary trees (and already on $\{T_1, \mathrm{fork}(T_1, T_1)\}$) **iff** $B \in C_1 \cup C_0$, where $C_1 = 1 + x + x^2 + x^4(x+1)^4\mathbb{Z}[x] + 2\mathbb{Z}[x]$ and $C_0 = x + x^2 + x^3(x+1)^3\mathbb{Z}[x] + 2\mathbb{Z}[x]$. Adding the odd-displacement orbit condition $B(x) \equiv 1 \pmod 2$ uniquely selects $C_1$. Independent-leaf arbitrary trees hold over $C_1$ (`tree4_det_inC1`, `tree4_orbit_inC1`) and $C_0$ (`tree4_det_inC0`).
     - Sharp refutation of naive $x^3(x+1)^3$ extension (`B_bad_not_inC1`, `B_bad_fork_jump`): $1+x+x^2+x^3(x+1)^3$ passes single leaves everywhere yet jumps on `fork(leaf, leaf)` at $(0, 2, 4)$ with exact $\det = 2^9 \cdot 17057544865964825780476881$ ($v_2 = 9 \ne 8$).
     - Differential-ideal closure strictly beyond $\mathbb{F}_2[x^2]$ (`B_nonsq_inC1`): $1+x+x^2+x^5+x^9 \in C_1 \setminus \mathbb{F}_2[x^2]$.
  2. **Exact Step-$2$ Dichotomy (`step2_dichotomy_iff`, `step2_even_universal_jump`):** At step $2$, exact valuation $v_2(M_T^{(2)}) = W_2(T) + v_2(\Delta)$ holds **iff** every leaf count $n_\ell$ is odd; any single even leaf forces $2^{W_2(T)+1}\Delta \mid M_T^{(2)}(a,b,c)$ globally.
  3. **Odd-Prime Universal Impossibility (`odd_prime_deriv_vanishes`, `odd_prime_impossibility`):** For every odd prime $p \ge 3$, every step $p^s$ ($s \ge 1$), and every $B \in \mathbb{Z}[x]$, exact $p$-adic tree valuation fails on $\{T_1, T_4\}$ via a fixed-point-free involution parity obstruction on $\mathbb{F}_p$.

---

## 2. Wall B (`#215`): Higher-Order Bessel–Vandermonde Rigidity, Parity-Count Cutoffs & 3-Wall Hensel Cancellation

- **File:** `HigherOrderBesselDividedDifferences.lean` (`HigherOrderBessel`, **82 public theorems**, `import Init` only)
- **SHA-256:** `e419cd765cba460fdd129a4da4cbb047dadcbf949c49382bcd4df06df721d893`
- **Verification:** `lean -DwarningAsError=true` EXIT 0 (`74.6s`), `leanchecker -v` EXIT 0 (`60.7s`), `leanchecker --fresh` EXIT 0 (`164.5s`); all 82 public theorems $\subseteq$ `[propext, Classical.choice, Quot.sound]` (5 zero-axiom), 0 forbidden tokens.
- **Main Proved Theorems:**
  1. **Universal Parity-Count Cutoff (`universal_same_parity_cutoff`, `cutoff_sharp_d2_m2`, `cutoff_sharp_d3_m4`, `cutoff_sharp_d4_m3`):** For all $d, m \ge 1$ and same-parity $(d+1)$-tuples, $2^m \mid P_j[u_0,\dots,u_d]$ for all $j \ge 2(d+m)$, sharp at $2(d+m)-1$ ($j=7$ for $(2,2)$, $j=13$ for $(3,4)$ and $(4,3)$).
  2. **Actual-Bessel Newton Expansion (`legendre`, `bessel_newton_eq`, `oddFact_mul_det3`, `oddFact_mul_det4`):** Direct identity $\mathrm{oddPart}(N!)\,\Delta_d = 2x\, V_d\, W_d$ for actual Bessel polynomials $B_n(x) = y_n(2x)$.
  3. **Complete Global Rigidity at Order $d = 4$ (`W6_same_mod2` → `W5_same_mod4` → `W4_same_mod8`, `bessel_d4_complete_rigidity`):** $v_2(\Delta_4) - v_2(V_4) = 1 + 4v_2(x)$ ($2 \mid x$), $1$ (odd $x$, mixed parity), $3$ (odd $x$, common parity) across all 5-tuples and all $x \in \mathbb{Z}$.
  4. **General-$d$ Even-$x$ Threshold (`bessel_general_d_even_rigidity`, `popcount_two_pow`):** Whenever $v_2(x) = e \ge s_2(d)$ (including all $d = 2^m$ and all even $x$), $v_2(2x W_d) = s_2(d) + de$ globally.
  5. **Complete Order-$d = 3$ 6-Regime Rigidity & 3-Wall Hensel Dichotomy (`bessel_d3_five_rigid_regimes`, `hensel_lift_pow2`, `triangular_surj_mod_pow2`, `bessel_d3_hensel_wall_*`, `bessel_d3_unbounded_*`):**
     - 5 exact rigid regimes: $v_2(x)=e\ge 2 \implies 2+3e$; $v_2(x)=1$, even sum $\implies 5$; odd $x$, $\#\text{odd}\in\{1,3\} \implies 1$; odd $x$, $\#\text{odd}=2$, sum $\equiv 2 \pmod 4 \implies 2$; odd $x$, common parity, sum $\equiv x-1 \pmod 4 \implies 4$.
     - 3 complementary cancellation walls (odd $x$ common parity sum $\equiv x+1 \pmod 4$, $v_0=5$; odd $x$ balanced 2/2 sum $\equiv 0 \pmod 4$, $v_0=3$; $v_2(x)=1$ odd sum, $v_0=6$): order-4 rigidity turns $W_3$ into a 2-adic isometry, lifting via Hensel + triangular surjectivity to actual Bessel indices $n_3 > \max(n_0,n_1,n_2)$ with $2^{v_V + v_0 + k} \mid \Delta_3$ for every $k \in \mathbb{N}$.

---

## 3. Verification & Staged PR Receipts

- **Axiom Audit (`CheckAxioms.lean`, sha256 `6a81c139ac63ffd7a066c2f8f9d3ed70ef2d9f7a07305445d68a14ba1dcea27b`):** `180/180` public theorems verified within `[propext, Classical.choice, Quot.sound]`; `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
- **3× R4 Exact Python Oracle (`verify_padic_higher_order_rigidity.py`, sha256 `b9546d2a6a0d8315de4dffabfdcb180426432d41d249b989bd6c44bf3ca985ae`):** Byte-identical `ALL_PASS total_checks=29132` (`WALL_A_PASS checks=3658`, `WALL_B_PASS checks=25474`, positive + negative controls) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; AST audit `0` `Assert`, `0` `Div`, `0` floats.
- **Staged Local PR (UNPUSHED):**
  - Path: `/tmp/pr_math0_padic_higher_order_rigidity`
  - Branch: `feat/higher-order-padic-divided-difference-and-hankel-walls` (from `origin/main` `094890e`)
  - Commit: `fccb8f6a3a65f884d51c16a388663934c8e55971`
  - Author: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`
  - Directory: `studies/higher-order-padic-divided-difference-walls/` (7 files, 0 `.olean`, 0 leaks)
  - README.md SHA-256: `49ea8f04bb1bbb060b1de712bdd44fd3127b3c5a067aebdce1cdf149c106741f`
- **Artifacts written:** `PR_BODY.md`, `HEADLINER_ENTRY.json` (6 keys valid, 0 leaks), `FINDINGS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_duo_2adic_master/`.
- **LPI174_ESCALATE:** YES — odd-$x$ rigidity vs Hensel cancellation for order $d \ge 5$ Bessel–Vandermonde determinants (e.g., whether $d = 5$ mirrors $d = 3$ cancellation walls while $d = 8$ mirrors $d = 4$ global rigidity) and higher-order ($> 3$-point) nested nonlinear Vandermonde trees over differential ideals.
