# `@definition-root` Wave 16 Report (LPI-291 Multi-Door Deepening: Braid A + Braid B Ingest, `A^{\otimes 2}` vs `B^{\otimes 2}` Survival, and PR #12 General-`F` Lifting Resolution)

- **Date:** 2026-12-22
- **Lean 4 Push (`[REDACTED_SECRET:private_org_ref]@main`):** `0d19826a2ccb1a2cdd4cd5edaf439cd6050e9f8f` (`lean/Definition/S6Parent/PluckerTransposeRigidity.lean`, `8` pure-`Init` theorems: `5/8 []` zero axioms + `3/8 [propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `473/473` decls audited, `197/197` `S6Parent/` choice-free, `leanchecker --fresh Definition` `RC=0`).
- **Stage-1 Exact-`Q`/`F_p` Verifier:** `scratch/lpi291_push_and_braids/verify_wave16_lifted_cone_and_lifting.py` (`2a7a6d8aa6aaaf7496ebbb116f9d0097467c44a81e7dfe490897709e05bf279b`, `CHECKS=5933 FAILURES=0`, 3-mode R4 bit-identical stdout `87aeda154564a8f5341c783e12bfde54017124d854b631b11daa360095a8dda4` across `-I -B`, `-I -O -B`, `-I -B -W error`, zero floats, zero bare asserts).
- **Honest Scope:** `0/6` open target conjectures proved; strict `0700/0600` air-gap intact (zero private probe specifics here).

---

## 1. Braid A + Braid B Ingest into `LiftedConeDefect = (C, C_fact, Sym^2, W, mu_3)`

Both completed companion braids lock directly into the Wave 15 `LiftedConeDefect` structure and sharpen its dual-pricing and lift mechanics:

1. **Braid A (`braid_a/BRAID_A_RANK3_CONE_OBJECT.md`):**
   - **Exact algebraic identity match:** Braid A's sharp `w3_n9_nonobtuse_sharp` quadratic witness defect `D - 3 L = 21,108,989,361,466 - 3 * 7,036,242,657,860 = +261,387,886` is the exact negative of our KG4 copositive pairing `<2 J - 3 A, G o G> = 2 * 21,108,989,361,466 - 3 * 14,072,746,703,606 = -261,387,886` (since `2 S_all - 3 S_adj = 2 S_all - 3(S_all - L) = -(S_all - 3 L)`), whereas degree 1 is blind (`<2 J - 3 A, G> = 2 * 28,519,976 - 3 * 18,790,054 = +669,790 > 0`).
   - **Universal upper cubic arc:** Braid A's all-`omega >= 3` heptagon cone sits at `S = diag(1/4, 1/4, 1/2)` with `(E, F, r^2, H) = (5/16, 1/32, 1/16, 1/32)`, lying on the exact upper axial cubic boundary (`tau = +1`, `det(3 S - I) = +1/32 > 0`), polar-opposite to `IncentreFractal`'s lower cubic boundary (`s = (3/8, 1/4, 3/8)`, `det(3 S - I) = -1/256 < 0`, `Delta_4 = 1/4`).
   - **Aggregate-moment ceiling (Braid A §5):** Two strictly acute 7-point frames sharing identical `S = (1/2) e e^T + (1/4)(I - e e^T)` yield opposite `Gamma_w > 0` support-gap verdicts, confirming that `mu_3(S)` tracks cone geometry while incidence/witness-conditioned pricing (`W`) carries the combinatorial support information.

2. **Braid B (`braid_b/BRAID_B_PRICING_CLEBSCH_CONE.md`):**
   - **Two-sided (non-monotone) Hadamard-squaring polarity:** Braid B's `52`-orbit `5 x 5` rank-3 `DNN_5 \ CP_5` block `G_B = V_B V_B^T` exhibits the **exact opposite** Hadamard polarity from Braid A/C2: degree 1 exposes `G_B` via the Horn matrix (`<J - 2 A(C_5), G_B> = -1 < 0`), while Hadamard squaring **heals** it into `CP_5` (`2 (G_B o G_B) = 2 diag(0, 5, 0, 1, 1) + 2 (0, 0, 0, 1, 1)^{\otimes 2} + sum_{v in W} v^{\otimes 2}`, giving `<J - 2 A(C_5), G_B o G_B> = +9`). Thus `Sym^2` / Hadamard squaring is neither uniformly exposing nor uniformly healing on `DNN \ CP`; both directions occur explicitly and are now certified in Lean 4 (`Theorem 6`).
   - **Conditioned lift principle:** Braid B's `2K2`-conditioned Clebsch lift (`3/64 -> 1/32`, `0.046684 <= R_6 < 0.046684212`) isolates a residue/motif sector before applying the degree-2 lift. Applying the exact same conditioning-plus-squaring move to `orda-aska`'s PR #12 lifting inequality immediately produces the refutations in Section 3.

---

## 2. Task (a): `A^{\otimes 2}` vs `B^{\otimes 2}` at `m >= 3` and Pure-`Init` Lean 4 Formalization

Recall the Wave 15 4-leg crossing tensor `A_m = EPR_{02}^{(m)} \otimes EPR_{13}^{(m)}` versus the planar direct sum `B_m = (EPR_{01}^{(m)} \otimes EPR_{23}^{(m)}) \oplus (EPR_{03}^{(m)} \otimes EPR_{12}^{(m)})`. Both share `r_{cut}(A_m) < r_{cut}(B_m)` on all three bipartitions (`m^2 < m^2 + 1`, `1 < 2m`, `m^2 < m^2 + 1`) and `F^\theta(A_m) < F^\theta(B_m)` for all Strassen-quantum support functionals `theta`.

### Universal Transpose-Rigidity Theorem (`char K != 2`)
**Theorem.** For every integer `M >= 1`, every field `K` with `char K != 2`, and every pair of `M x M` matrices `P, Q in Mat_{M x M}(K)`:
$$\operatorname{rank}(\mathrm{SWAP}_M - P \otimes Q^T) \ge \binom{M}{2} = \frac{M(M - 1)}{2},$$
with equality attained at `P = Q = I_M`.

**Proof sketch.** Identify `Mat_{M x M}(K)` with `K^M \otimes K^M` so `SWAP_M` acts as `X \mapsto X^T` and `P \otimes Q^T` acts as `X \mapsto P X Q`. Restrict `ker(X \mapsto X^T - P X Q)` to the invariant subspace where `X^T = P X Q`. Taking `d = rank(P)` and stabilizing on a maximal subspace `U` of dimension `d` where `P, Q` reduce to `X^T = X B` (`B in GL_d(\bar{K})`), iterating yields `X = X B^T B`, forcing generalized eigenspaces of `B` for `\lambda` to pair with `\lambda^{-1}`:
- `\lambda = +1` (multiplicity `m_1`): symmetric constraint contributes `<= m_1(m_1 + 1)/2`,
- `\lambda = -1` (multiplicity `m_{-1}`): skew constraint contributes `<= m_{-1}(m_{-1} - 1)/2`,
- reciprocal pairs `\{\lambda_i, \lambda_i^{-1}\}` (multiplicities `a_i, b_i`): cross-blocks contribute `<= a_i b_i`.

Since `m_1 + m_{-1} + \sum_i (a_i + b_i) = d <= M`, the exact combinatorial inequality
$$m_1(m_1 + 1) + m_{-1}(m_{-1} - 1) + 2 \sum_i a_i b_i \le d(d + 1) \le M(M + 1)$$
forces `\dim \ker(\mathrm{SWAP}_M - P \otimes Q^T) \le M(M + 1)/2`, hence `\operatorname{rank}(\mathrm{SWAP}_M - P \otimes Q^T) \ge M^2 - M(M + 1)/2 = M(M - 1)/2`.

### Tensor-Squaring Survival (`N = 1` and `N = 2`)
In `B_m^{\otimes 2}`, expanding the 4 direct-sum blocks gives:
- one pure `01|23` block of rank `1` along `01|23` (`P \otimes Q^T` in `03|12` coordinates),
- one pure `03|12` block of rank `1` along `03|12`,
- two mixed blocks `((01|23) \otimes (03|12))` and `((03|12) \otimes (01|23))`, each of `03|12`-flattening rank `<= m^2`.

Hence a restriction `A_m^{\otimes 2} \le B_m^{\otimes 2}` requires a single Kronecker product `P \otimes Q^T` (`M = m^2`) such that `\operatorname{rank}(\mathrm{SWAP}_{m^2} - P \otimes Q^T) \le 2 m^2 + 1`. By Universal Transpose Rigidity, this demands:
$$\binom{m^2}{2} \le 2 m^2 + 1 \iff m^4 - 5 m^2 - 2 \le 0.$$
- **`m = 2` (`M = 4`):** `C(4, 2) = 6 <= 9 = 2(4) + 1`, and `A_2^{\otimes 2} \le B_2^{\otimes 2}` holds by squaring the `Z` Plucker identity.
- **`m = 3` (`M = 9`):** **`C(9, 2) = 36 > 19 = 2(9) + 1`** (`rank_{F_3}(SWAP_9 - I_9 \otimes I_9) = 36` verified directly!), so **`A_3^{\otimes 2} \not\le B_3^{\otimes 2}` over every field of `char != 2`**.
- **All `m >= 3`:** `m^4 - 5 m^2 - 2 = (m^2 - 9)^2 + 13(m^2 - 9) + 34 >= 34 > 0` universally!

**Honest `N >= 3` open boundary:** For `N >= 3`, `B_m^{\otimes N}` has `R_1` pure/mixed `01|23`-dominant terms alongside `03|12`-low-rank terms. While our explicit `M = 3, R_1 = 2` probe (`SWAP_3 - I_3 \otimes I_3 \pm (E_{01} - E_{10}) \otimes (E_{01} - E_{10})^T`) retains rank `5 >= 3`, establishing a general multi-Kronecker lower bound `\min \operatorname{rank}(\mathrm{SWAP}_M - \sum_{a=1}^R P_a \otimes Q_a^T)` for `R > 1` (needed for asymptotic `N -> \infty` `New.Seed` separation) remains genuinely open.

### Pure-`Init` Lean 4 Module (`PluckerTransposeRigidity.lean`)
Committed and pushed at `[REDACTED_SECRET:private_org_ref]@0d19826a2ccb1a2cdd4cd5edaf439cd6050e9f8f` (`8` public theorems, `5/8 []` zero axioms + `3/8 [propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `leanchecker --fresh Definition RC=0`):
1. `plucker_m2_crossing_identity_universal` (`[propext]`): exact `Z` Plucker identity on `{0, 1}^4`.
2. `transpose_rigidity_eigenvalue_partition_bound_universal` (`[]`): universal `m1*(m1+1) + mm1*(mm1-1) + pairProd2Sum ps <= d*(d+1)`.
3. `crossing_tensor_phase_transition_n1_and_n2_universal` (`[]`): exact `m = 2` vs universal `m >= 3` phase transition at both `N = 1` and `N = 2` (`2*(2*m^2 + 1) < m^2*(m^2 - 1)` for all `m >= 3`).
4. `walsh_hadamard_four_point_curvature_universal` (`[]`): exact `p3 - p2 = 2*(s2 - s3)`, `p3 = p2 <-> s2 = s3`, `p2 < p3 <-> s3 < s2`.
5. `incentre_lower_cubic_boundary_and_qrect_interior_universal` (`[]`): exact polar cubic endpoints `(3/8, 1/4, 3/8)` vs `(1/4, 1/4, 1/2)`.
6. `two_sided_hadamard_polarity_witness_universal` (`[propext]`): exact positive-to-negative C2/Braid A pairing (`+669790 -> -261387886`, `D - 3L = 261387886`) AND negative-to-CP Braid B pairing (`<H_horn, G_B> = -1`, exact `2 (G_B o G_B) = gBSqCP2`).
7. `general_f_lifting_refutation_vs_below_saturation_universal` (`[]`): `m = 4, b = 1` refutation inequality, `m = 3, b = p` saturation refutation inequality, and universal `m`-free preservation of `5*(v0 + v1) <= 4*d + 2*e` under `e' + 3*(b*q) <= e`.
8. `plucker_transpose_rigidity_unified_audit` (`[propext]`): unified audit theorem.

---

## 3. Task (b): Direct Resolution of `orda-aska` PR #12 (`#7943755930`) General-`F` Lifting Bound

In PR #12 (`#7943755930`), the open problem was whether the Witt jet lifting inequality
$$e_{\mathrm{eff}}(F) \ge e_{\mathrm{eff}}(A) + m q \quad (A = [x_m^b] F,\ q = p^m)$$
holds for arbitrary non-monomial homogeneous `F` (which would close the `(0.328, 1/3)` gap unconditionally). Applying the Braid B / Wave 15 **residue-conditioning + `Sym^2`-squaring** lift resolves this in three sharp parts:

### (1) Explicit Refutation of `e_eff(F) >= e_eff(A) + m q` at `m = 4, b = 1` (`p = 5, 7`)
Define the `k \equiv 1 \pmod p` residue-conditioning selector
$$S_{\mathrm{sel}} = \prod_{t = 2}^{p - 1} \Bigl(x_0^q x_2^{p^{m-2}} - c(t)\, x_1^{2 p^{m-1}}\Bigr), \qquad c(t) \equiv \frac{t - 1}{2 t} \pmod p.$$
At `m = 4, b = 1`, set
$$F = S_{\mathrm{sel}}^2 \cdot \bigl(3 x_0^q x_4 + x_1^{p^3} x_3^p\bigr), \qquad A = [x_4] F = 3 x_0^q S_{\mathrm{sel}}^2.$$
- On the selected arm `k \equiv 1 \pmod p`: `L_k(S_{\mathrm{sel}}^2) = 4(p - 2) q` is maximized, while `3 X_4 + X_1 X_3` cancels the `3q` and `4q` terms cleanly, achieving `L_k(3 X_4 + X_1 X_3) = 2 q`!
- On every non-selected arm `k \not\equiv 1 \pmod p`: one factor of `S_{\mathrm{sel}}` drops by `q`, so `S_{\mathrm{sel}}^2` drops by `>= 2 q` (`L_k(A) <= (4(p - 2) - 2) q`), while `L_k(3 X_4 + X_1 X_3) <= 4 q`, keeping the sum `<= (4(p - 2) + 2) q = L_{\mathrm{eff}}(A) + 2 q`.
- Exact verified values:
  - `p = 5`: `L_eff(A) = 12 q`, `L_eff(F) = 14 q`, `d(F) = d(A) + q` => **`e_eff(F) = e_eff(A) + 3 q < e_eff(A) + 4 q`**.
  - `p = 7`: `L_eff(A) = 20 q`, `L_eff(F) = 22 q`, `d(F) = d(A) + q` => **`e_eff(F) = e_eff(A) + 3 q < e_eff(A) + 4 q`**.

Therefore **`e_eff(F) >= e_eff(A) + m q` is FALSE for general non-monomial `F` starting at `m = 4, b = 1`**.

### (2) Explicit Refutation of Even `3 b q` at Frobenius Saturation `m = 3, b = p` (`p = 5, 7`)
At `m = 3, b = p`, set
$$F_p = S_{\mathrm{sel}}^{p + 1} \cdot \bigl(x_0^{(p - 1)q} x_3^p - x_1^{2(p - 1) p^2} x_3\bigr), \qquad A = [x_3^p] F_p = x_0^{(p - 1)q} S_{\mathrm{sel}}^{p + 1}.$$
Because `X_3^p = \mathrm{Frob}(X_3)` in characteristic `p`, `d(F_p) = d(A) + p q`, while on `k \equiv 1 \pmod p` the `2p q`-shift cancels to `(2p - 1) q`, and on `k \not\equiv 1 \pmod p` the `(p + 1)`-power selector absorbs the `3 p q` arm (`-(p + 1) q + 3 p q = (2p - 1) q`):
- `p = 5`: `L_eff(A) = 36 q`, `L_eff(F_5) = 45 q` => **`e_eff(F_5) = e_eff(A) + 14 q < e_eff(A) + 15 q`**.
- `p = 7`: `L_eff(A) = 80 q`, `L_eff(F_7) = 93 q` => **`e_eff(F_7) = e_eff(A) + 20 q < e_eff(A) + 21 q`**.

This breaks even the `5(v_0 + v_1) <= 4 d + 2 e_eff` induction threshold at `b = p`: `4(p q) + 2((3p - 1)q) = (10p - 2) q < 10 p q` (certified universally in `PluckerTransposeRigidity.lean` Theorem 7).

### (3) Positive Structural Resolution Below Saturation (`1 <= b < p`)
The two refutations pinpoint the **exact** surviving target theorem for PR #12:
1. **`m`-free sufficiency:** Preserving `5(v_0 + v_1) <= 4 d + 2 e_eff` across `A -> F` NEVER needed `e_eff(F) >= e_eff(A) + m b q`; it ONLY needs the **`m`-free** floor `e_eff(F) >= e_eff(A) + 3 b q` (`4 b q + 2(3 b q) = 10 b q`, proved universally for all `b, q >= 0` in `PluckerTransposeRigidity.lean` Theorem 7 with `[]` zero axioms).
2. **Large-prime avoidance of saturation:** In `abc-lean`'s large-prime regime (`p > M >= b`), Frobenius saturation `b >= p` cannot occur (`1 <= b < p`).
3. **Exact shift-`2q` non-cancellation mechanism (`1 <= b < p`):**
   - At `m = 3` (`p = 5, 7, 11`), along every residue class `k = k_0 + t p` (`k_0 \in \mathbb{F}_p^\times`), the shift-`2q` coefficient `[z_0^{2 p^2}] u_3(k_0 + t p)` is exact affine-linear in `t` with slope `(2 k_0 - 1)/2 \bmod p` (which vanishes at the exceptional point `k_0 \equiv 1/2 \pmod p`!), while `[z_0^{p^2} z_1^p] u_3(k_0 + t p) = k_0(k_0 - 1) \bmod p` is `t`-independent. Subtracting any `c X_1 X_2 + d X_1^2` preserves the exact `2 x 2` determinant invariant:
     $$k_0 \cdot \operatorname{slope}_t[z_0^{2 p^2}] - [z_0^{p^2} z_1^p] \equiv k_0 \cdot \frac{2 k_0 - 1}{2} - k_0(k_0 - 1) \equiv \frac{k_0}{2} \not\equiv 0 \pmod p,$$
     blocking `2q`-shift cancellation along EVERY unit residue class (including `k_0 = 1/2 mod p`).
   - At `m = 4` (`p = 5, 7`), `[z_0^{2 p^3}] u_4(k_0 + t p^2)` is strictly non-constant in `t` for every `k_0 \in \mathbb{F}_p^\times` (exact affine-linear at `k_0 = 1, 2`; higher-degree in `t` at `k_0 >= 3`).
4. **Honest open boundary for PR #12:** Turning the `1 <= b < p` shift-`2q` non-cancellation mechanism into a complete proof of `e_eff(F) >= e_eff(A) + 3 b q` for arbitrary multi-term `F` (all lower-coordinate cross-terms and `1 <= b < p`) remains open; Wave 16 rules out both the original `m q` bound (false at `m = 4`) and the unconditioned `3 b q` bound (false at `b = p`), isolating `1 <= b < p` as the sharp necessary hypothesis.

---

## 4. Verification Receipts
- **Lean 4 commit:** `[REDACTED_SECRET:private_org_ref]@0d19826a2ccb1a2cdd4cd5edaf439cd6050e9f8f` (`lean/Definition/S6Parent/PluckerTransposeRigidity.lean`, `473/473` decls audited, `197/197` `S6Parent/` ZERO `Classical.choice`, `0` sorry, `leanchecker --fresh Definition RC=0`).
- **Python verifier (`verify_wave16_lifted_cone_and_lifting.py`):** SHA-256 `2a7a6d8aa6aaaf7496ebbb116f9d0097467c44a81e7dfe490897709e05bf279b`, `CHECKS=5933 FAILURES=0`, 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout SHA-256 `87aeda154564a8f5341c783e12bfde54017124d854b631b11daa360095a8dda4`, empty stderr.
- **Crystal updated:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/definition-root.md`.
