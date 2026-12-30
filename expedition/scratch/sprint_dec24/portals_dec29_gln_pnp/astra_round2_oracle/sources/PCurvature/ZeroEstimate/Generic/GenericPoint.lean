import PCurvature.ZeroEstimate.Generic.Dimension
import PCurvature.ZeroEstimate.Generic.Jacobian
import PCurvature.ZeroEstimate.Generic.SpecialPoint
import Mathlib.RingTheory.MvPowerSeries.Derivative

namespace PCurvatureTheory.Zero.Generic
open Polynomial
open scoped PowerSeries

variable {κ K R ι σ τ : Type} [Field κ] [Field K] [CommRing R] [Fintype ι] [Fintype σ] [Fintype τ]

theorem independent_iff_shifts {y : σ → K⟦X⟧} :
    LinearIndependent K[X] y ↔ ∀ N, LinearIndependent K fun x : Fin N × σ => PowerSeries.X ^ (x.1 : ℕ) * y x.2 := by
  refine ⟨fun h N => ?_, fun h => Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
  · simpa [Fund.poly_smul, monomial_one_right_eq_X_pow] using
      linearIndependent_smul ((basisMonomials K).linearIndependent.comp _ (Fin.val_injective (n := N))) h
  obtain ⟨N, hN⟩ := (Filter.eventually_all.2 fun i => Filter.eventually_gt_atTop (g i).natDegree).exists
  have e (i) : g i = ∑ j : Fin N, (g i).coeff j • X ^ (j : ℕ) := by
    simpa [Finset.sum_range, smul_X_eq_monomial] using (g i).as_sum_range' N (hN i)
  have := Fintype.linearIndependent_iff.1 (h N) (fun x => (g x.2).coeff x.1) <| by
    rw [← hg, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [e i, Finset.sum_smul]
    simp [Fund.poly_smul]
  exact (e i).trans (Finset.sum_eq_zero fun j _ => smul_eq_zero_of_left (this (j, i)) _)

theorem spread {z : R →+* κ} {φ : R →+* K} (h : ∀ x, φ x = 0 → z x = 0) {y : σ → R⟦X⟧}
    (li : LinearIndependent κ fun i => PowerSeries.map z (y i)) : LinearIndependent K fun i => PowerSeries.map φ (y i) := by
  classical
  obtain ⟨o, ho⟩ := (independent_iff_minor (v := fun i m => z (y i m))).1 li
  let M : Matrix σ σ R := .of fun i j => y j (o i)
  exact (independent_iff_minor (v := fun i m => φ (y i m))).2
    ⟨o, fun e => ho ((z.map_det M).symm.trans (h _ ((φ.map_det M).trans e)))⟩

theorem Indep.spread {Z : Matrix ι ι R⟦X⟧} {z : R →+* κ} {φ : R →+* K} {t : τ → R → R} (li : Indep Z z fun i x => z (t i x))
    (h : ∀ x, φ x = 0 → z x = 0) : Indep Z φ fun i x => φ (t i x) := by
  have e {K : Type} [Field K] (φ : R →+* K) (o : Option τ) (n : ℕ) (y) :
      PowerSeries.X ^ n * termwise (o.elim φ fun i x => φ (t i x)) y = PowerSeries.map φ (PowerSeries.X ^ n * termwise (o.elim id t) y) := by
    rw [map_mul, map_pow, PowerSeries.map_X]
    cases o <;> rfl
  rw [Indep, independent_iff_shifts] at li ⊢
  simp only [e] at li ⊢
  exact fun N => Generic.spread h (li N)

theorem Indep.combine {Z : Matrix ι ι R⟦X⟧} {φ : R → K} {t : τ → R → K} (h : Indep Z φ t) {v : σ → τ → K} (li : LinearIndependent K v) :
    Indep Z φ fun s x => ∑ i, v s i * t i x := by
  have e (s y) : termwise (fun x => ∑ i, v s i * t i x) y = ∑ i, v s i • termwise (t i) y := by ext; simp
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have := Fintype.linearIndependent_iff.1 h (fun x => x.1.elim (g (none, x.2)) fun i => ∑ s, v s i • g (some s, x.2)) <| by
    rw [← hg, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right (α₁ := Option σ)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_option, Option.elim, e, Finset.sum_smul, Finset.smul_sum, smul_assoc, smul_comm (g _)]
    rw [Finset.sum_comm]
  rintro ⟨_ | s, x⟩
  · exact this (none, x)
  ext n
  refine Fintype.linearIndependent_iff.1 li (fun s => (g (some s, x)).coeff n) (funext fun i => ?_) s
  simpa [mul_comm] using congr(coeff $(this (some i, x)) n)

theorem exists_generic [DecidableEq ι] [CharZero κ] [Algebra κ R] {C d e : ℕ} (hd : 0 < d) {V : Frame κ R ι C}
    {π : MvPowerSeries (Fin e) κ →ₐ[κ] R} (onto : Function.Surjective π) (h0 : ∀ f, V.point (π f) = f.constantCoeff)
    (h1 : ∀ f, π f = 0 → ∀ i, f.coeff (.single i 1) = 0) (sol : V.Solves 1 ⊥) (good : ∀ D, ∃ W, V.Good D W) (thick : ∀ k, V.Thick d k) :
    Nonempty ι ∧ ∃ (K : Type) (_ : Field K) (_ : Algebra κ K) (φ : R →ₐ[κ] K) (D : Fin d → Derivation κ K K),
      Indep (V.Z.map (PowerSeries.map φ.toRingHom)) id (D ·) := by
  obtain ⟨p, _, hp⟩ := exists_prime onto V.point thick
  obtain ⟨s, hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  replace hs (x) : π (s x) = x := congr($hs x)
  let t (i : Fin e) : R →ₗ[κ] κ := (V.point.comp π).toLinearMap ∘ₗ (MvPowerSeries.pderiv i).toLinearMap ∘ₗ s
  have ht (i f) : t i (π f) = (MvPowerSeries.pderiv i f).constantCoeff := by
    simpa [t, h0, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, -MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.coeff_pderiv, sub_eq_zero] using h1 (s (π f) - f) (by simp [hs]) i
  have leibniz (i) : ∀ x y, t i (x * y) = V.point x * t i y + t i x * V.point y := onto.forall₂.2 fun f g => by
    rw [← map_mul, ht]; simp [ht, h0, mul_comm]
  have li : LinearIndependent κ t := Fintype.linearIndependent_iff.2 fun c hc i => by
    simpa [ht, MvPowerSeries.pderiv_X, Pi.single_apply] using congr($hc (π (.X i)))
  constructor
  · have : d ≤ e := Nat.cast_le.1 (le_add_self.trans hp)
    obtain ⟨W, -, h⟩ := good 0
    by_contra! empty
    exact one_ne_zero (h (t ⟨0, by omega⟩) (li.ne_zero _) (leibniz _) 1 0 0 (by simp) isEmptyElim isEmptyElim)
  obtain ⟨K, _, _, ψ, D, v, hψ, hv, hD⟩ := exists_derivations (κ := κ) (p.comap π) MvPowerSeries.pderiv hp
  obtain ⟨φ, hφ⟩ : ∃ φ : R →ₐ[κ] K, ∀ f, φ (π f) = ψ f :=
    ⟨_, π.liftOfSurjective_apply onto ψ fun f (hf : π f = 0) => hψ f (by simp [hf])⟩
  have ker : ∀ x, φ x = 0 → V.point x = 0 := onto.forall.2 fun f hf => by
    rw [h0]
    by_contra ne
    exact (((MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ne)).map π).map φ).ne_zero hf
  have := special sol good li leibniz
  replace := Indep.spread (Z := V.Z) (z := V.point.toRingHom) (φ := φ.toRingHom) (t := fun i x => π (MvPowerSeries.pderiv i (s x))) this ker
  replace := this.combine hv
  refine ⟨K, inferInstance, inferInstance, φ, D, ?_⟩
  rw [Indep] at this ⊢
  convert this using 2 with x
  ext n
  cases x.1
  · simp
  · simp only [coeff_termwise, Option.elim, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ, ← hD]
    simp [← hφ, hs]

end PCurvatureTheory.Zero.Generic
