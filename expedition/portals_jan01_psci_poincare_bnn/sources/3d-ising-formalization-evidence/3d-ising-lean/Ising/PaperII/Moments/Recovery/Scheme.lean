import Ising.PaperII.Moments.Recovery.Recovery
import Ising.PaperII.Moments.Tori.Lattice

/-!
# Stage ExAF: the residue scheme modulo `2^{9n}` (Theorem ons:height, last clause)

Source: Theorem ons:height, last sentence (tex 570-573, entry J36 (e)): "the residues can be
computed directly modulo `2^{9n}` by the rooted recursion (ons:local-moment)", and the end of its
proof (tex 3934, J104) in
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

The arithmetic part is in `ExAFResidue.lean`, where the rooted formula (ons:local-moment) is a
hypothesis `exAF_RootedFormula` about the root polynomials `exAF_rootQ`, `exAF_rootQo` over an
arbitrary coefficient ring. Here the hypothesis is discharged by stage ExAH:

* `exAF_rootQ_eq`, `exAF_rootQo_eq`: over any commutative ring `R`, the root polynomials are the
  base change of the integer root polynomials `exAH_QV V`, `exAH_QVo V o` of stage ExAH (the
  polynomials `Q_V`, `Q_{V,o}` of (ons:root-polynomial));
* `exAF_rooted_formula`: the rooted formula, from `exAH_rooted`;
* `exAF_schemeQ_rooted`: the first step of the scheme is `-[t^m]` of the quotient of the
  reductions modulo `2^{9n}` of `exAH_QVo V 0` and `exAH_QV V`;
* `exAF_residue_scheme`: for `n ≥ 1` and every finite `V` containing the ball of radius `n - 1`
  about the origin, the scheme computes `q_m` (`1 ≤ m ≤ n`), `C_n` and the residues `b_{n,k}`
  (`0 ≤ k ≤ 2n`) modulo `2^{9n}`, and the balanced residues of its output are the integer
  coefficients of `B_n`.

Nothing is evaluated at numerals.
-/

set_option autoImplicit false

namespace Ising3D

/-- The root polynomial over `R` is the base change of the integer polynomial `Q_V` of stage
ExAH (as a power series in `t`). -/
theorem exAF_rootQ_eq (R : Type*) [CommRing R] (V : Finset Site) :
    exAF_rootQ R V = (((exAH_QV V).map (Polynomial.mapRingHom (Int.castRingHom R)) :
      Polynomial (Polynomial R)) : PowerSeries (Polynomial R)) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [exAF_rootQ, map_sum, Polynomial.coeff_coe, Polynomial.coeff_map, exAH_QV,
    Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_monomial_apply, exAF_rootExp]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The rooted polynomial over `R` is the base change of the integer polynomial `Q_{V,o}` of
stage ExAH (as a power series in `t`). -/
theorem exAF_rootQo_eq (R : Type*) [CommRing R] (V : Finset Site) (o : Site) :
    exAF_rootQo R V o = (((exAH_QVo V o).map (Polynomial.mapRingHom (Int.castRingHom R)) :
      Polynomial (Polynomial R)) : PowerSeries (Polynomial R)) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [exAF_rootQo, map_sum, Polynomial.coeff_coe, Polynomial.coeff_map, exAH_QVo,
    Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_monomial_apply, exAF_rootExp]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The lattice ball of radius `r` about the origin (stage ExAH) consists of the sites `x` with
`|x_1| + |x_2| + |x_3| ≤ r`. -/
theorem exAF_mem_ball_zero (x : Site) (r : ℕ) :
    x ∈ exAH_ball 0 r ↔ ∑ i, (x i).natAbs ≤ r := by
  rw [exAH_mem_ball]
  have h : (∑ i, |x i - (0 : Site) i| : ℤ) = ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.zero_apply, sub_zero, Int.natCast_natAbs]
  rw [h]
  exact Int.ofNat_le

/-- **The rooted formula (ons:local-moment)** in the form used by the residue scheme: for every
`m ≥ 1` and every finite `V` containing the lattice ball of radius `m - 1` about the origin,
`q_m = -[t^m] Q_{V,0}/Q_V`. This is `exAH_rooted` of stage ExAH. -/
theorem exAF_rooted_formula : exAF_RootedFormula := by
  intro m V hm hV
  have hball : exAH_ball 0 (m - 1) ⊆ V := fun x hx ↦
    hV x (by have := (exAF_mem_ball_zero x (m - 1)).1 hx; omega)
  have h := exAH_rooted m hm V 0 hball
  have hid : Polynomial.mapRingHom (Int.castRingHom ℤ) = RingHom.id (Polynomial ℤ) := by
    ext <;> simp
  rw [exAF_rootRatio, exAF_rootQ_eq, exAF_rootQo_eq, hid, Polynomial.map_id, Polynomial.map_id]
  exact h.symm

/-- The first step of the residue scheme is `-[t^m]` of the rooted quotient of the reductions
modulo `2^{9n}` of the integer root polynomials `Q_{V,0}`, `Q_V` of stage ExAH. -/
theorem exAF_schemeQ_rooted (n : ℕ) (V : Finset Site) (m : ℕ) :
    exAF_schemeQ n V m = -PowerSeries.coeff m
      ((((exAH_QVo V 0).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
          Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
          PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) *
        PowerSeries.invOfUnit
          (((exAH_QV V).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
            Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
            PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) 1) := by
  rw [exAF_schemeQ, exAF_rootRatio, exAF_rootQ_eq, exAF_rootQo_eq]

/-- **The residue scheme** (Theorem ons:height, last clause, tex 570-573, J36 (e); tex 3934,
J104). Let `n ≥ 1` and let `V ⊂ ℤ³` be finite and contain the lattice ball of radius `n - 1`
about the origin. Compute in `(ℤ/2^{9n})[y]`:

* `exAF_schemeQ n V m = -[t^m] Q_{V,0}/Q_V`, the quotient of the reductions modulo `2^{9n}` of
  the root polynomials (ons:root-polynomial) `exAH_QVo V 0`, `exAH_QV V`, by series inversion
  (only the terms `t^0, …, t^n` matter: `exAF_rootRatio_coeff_trunc`);
* `exAF_schemeC n V = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) exAF_schemeQ n V m`
  ((ons:moment-poly), the half central binomial coefficient formed as an integer);
* `exAF_schemeB n V k = [y^k] (exAF_schemeC n V · Σ_{j=0}^{2n} binom(n+j-1, j) y^j)`, the product
  with the truncated `(1-y)^{-n}` (`exAF_invTrunc_spec`).

Then `exAF_schemeQ n V m` is `q_m` modulo `2^{9n}` for `1 ≤ m ≤ n`, `exAF_schemeC n V` is `C_n`
modulo `2^{9n}`, `exAF_schemeB n V k` is the residue `b_{n,k}` for `0 ≤ k ≤ 2n`, and the balanced
residue of `exAF_schemeB n V k` is the integer coefficient `[y^k] B_n` (exact recovery). -/
theorem exAF_residue_scheme (n : ℕ) (hn : 1 ≤ n) (V : Finset Site)
    (hV : exAH_ball 0 (n - 1) ⊆ V) :
    (∀ m : ℕ, exAF_schemeQ n V m = -PowerSeries.coeff m
      ((((exAH_QVo V 0).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
          Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
          PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) *
        PowerSeries.invOfUnit
          (((exAH_QV V).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
            Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
            PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) 1)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ n →
      exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n))))) ∧
    exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) ∧
    (∀ k : ℕ, k ≤ 2 * n → exAF_schemeB n V k = exAF_b n k) ∧
    ∀ k : ℕ, k ≤ 2 * n →
      exAA_bal (2 ^ (9 * n)) ((exAF_schemeB n V k).val : ℤ) = (exAE_B n).coeff k := by
  have hVn : ∀ x : Site, ∑ i, (x i).natAbs < n → x ∈ V := fun x hx ↦
    hV ((exAF_mem_ball_zero x (n - 1)).2 (by omega))
  refine ⟨fun m ↦ exAF_schemeQ_rooted n V m, fun m hm hmn ↦ ?_, ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact exAF_schemeQ_eq exAF_rooted_formula n m hm V fun x hx ↦ hVn x (by omega)
  · exact exAF_schemeC_eq exAF_rooted_formula n V hVn
  · exact exAF_schemeB_eq exAF_rooted_formula n hn V hVn k hk
  · rw [exAF_schemeB_eq exAF_rooted_formula n hn V hVn k hk]
    exact exAF_bal_val n hn k

end Ising3D
