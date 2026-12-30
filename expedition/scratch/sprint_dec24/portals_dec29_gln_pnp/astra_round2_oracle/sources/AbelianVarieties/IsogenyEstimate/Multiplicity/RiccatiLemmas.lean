import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.NoRiccatiSolution

open Polynomial

noncomputable section

section Field

variable {kap K : Type} [Field kap] [Field K] [Algebra kap K]

theorem transcendental_of_derivation_ne_zero₂ [CharZero kap] (dd : Derivation kap K K) (l : K) (hdl : dd l ≠ 0) :
    Transcendental kap l := by
  intro halg
  have hint : IsIntegral kap l := halg.isIntegral
  have hsep : (minpoly kap l).Separable := (minpoly.irreducible hint).separable
  have h1 := dd.map_aeval (minpoly kap l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval kap l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraic_over_l (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin kap {s}) K) (hl : Transcendental kap l)
    (r : K) : IsAlgebraic (Algebra.adjoin kap {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin kap {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin kap {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin kap {s}) (IntermediateField.adjoin kap {s}) K
  have h2 : Algebra.trdeg kap K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk kap ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent kap (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent kap (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin kap (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (kap[X])[X]) : K := G.eval₂ (aeval l : kap[X] →ₐ[kap] K).toRingHom r

def CoefficientwiseDerivative (G : (kap[X])[X]) : (kap[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra kap K] in
theorem coeff_coefficientwiseDerivative (G : (kap[X])[X]) (i : ℕ) : (CoefficientwiseDerivative G).coeff i = derivative (G.coeff i) := by
  simp only [CoefficientwiseDerivative, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem ev_C (l r : K) (c : kap[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ev_X (l r : K) : ev l r (X : (kap[X])[X]) = r := by simp [ev]

theorem ev_add (l r : K) (G H : (kap[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem ev_mul (l r : K) (G H : (kap[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem ev_sub (l r : K) (G H : (kap[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem ev_X2 (l r : K) : ev l r ((X : (kap[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem ev_monomial (l r : K) (n : ℕ) (c : kap[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivation_eval_chain_rule (dd : Derivation kap K K) (l r : K) (G : (kap[X])[X]) :
    dd (ev l r G) = ev l r (CoefficientwiseDerivative G) * dd l + ev l r (derivative G) * dd r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : CoefficientwiseDerivative (p + q) = CoefficientwiseDerivative p + CoefficientwiseDerivative q := by ext i; simp [coeff_coefficientwiseDerivative]
    rw [ev_add, map_add, hp, hq, this, derivative_add, ev_add, ev_add]; ring
  | monomial n c =>
    have : CoefficientwiseDerivative (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [coeff_coefficientwiseDerivative, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, ev_monomial, ev_monomial, ev_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, dd.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def Lop (G : (kap[X])[X]) : (kap[X])[X] :=
  C (2 * X * (X - 1)) * CoefficientwiseDerivative G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem ev_Lop [CharZero kap] (dd : Derivation kap K K) (l r : K) (hdl : dd l ≠ 0)
    (hric : 2 * l * (l - 1) * dd r + dd l * (l ^ 2 - l + r ^ 2) = 0) (G : (kap[X])[X])
    (hG : ev l r G = 0) : ev l r (Lop G) = 0 := by
  have hE := derivation_eval_chain_rule dd l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (Lop G) = 2 * l * (l - 1) * ev l r (CoefficientwiseDerivative G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [Lop, ev_sub, ev_mul, ev_mul, ev_add, ev_C, ev_C, ev_X2]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : dd l * ev l r (Lop G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * hric
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem exists_rel (l r : K) (hl : Transcendental kap l) (hr : IsAlgebraic (Algebra.adjoin kap {l}) r) :
    ∃ G : (kap[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : kap[X] →ₐ[kap] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : kap[X] →ₐ[kap] K) hinj
  have heq : Algebra.adjoin kap {l} = (aeval l : kap[X] →ₐ[kap] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval kap l
  let ψ : Algebra.adjoin kap {l} →+* kap[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : kap[X] →ₐ[kap] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin kap {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {kap : Type} [Field kap]

theorem gauss (G : (kap[X])[X]) (hprim : ∀ c : kap[X], C c ∣ G → IsUnit c) (g : kap[X]) :
    g ≠ 0 → ∀ h : kap[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have hpG : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have hpC : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases hpC.dvd_or_dvd hpG with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem deriv_pow_mul (e : ℕ) :
    derivative ((X + C (1 : kap)) ^ e) * (X + C 1) = C (e : kap) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem no_poly (A : kap[X]) (hA : A ≠ 0) (c₁ c₂ : kap)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : kap[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have hq1 : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have hne : ((X + C 1 : kap[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : kap) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : kap) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * deriv_pow_mul (kap := kap) e
    rw [← h2, h, hq]; ring
  have k2 := congrArg (eval (-1)) (mul_left_cancel₀ hne key)
  simp at k2
  rcases k2 with k2 | k2
  · exact hc (by linear_combination k2)
  · exact hq1 k2

end Poly

end

end IsogenyEstimate.M.NoRiccatiSolution
