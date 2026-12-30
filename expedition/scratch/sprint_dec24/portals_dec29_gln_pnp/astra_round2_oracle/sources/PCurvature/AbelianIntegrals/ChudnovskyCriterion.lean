import PCurvature.AbelianIntegrals.AuxiliaryFunction
import PCurvature.AbelianIntegrals.CoefficientSeries

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K] [Fintype σ] {U : MvPowerSeries σ K}

theorem isAlgebraic_of_expanding [Nonempty σ] {r : ℝ≥0} (hr : 0 < r) (hc : U ∈ conv r) {D : ℕ → ℕ} {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hmul : ∀ m n, D m * D n ∣ D (m + n)) (hU : ∀ α, IsIntegral ℤ (D α.degree * coeff α U))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ (∀ i, μ i ∈ mero r) ∧ subst μ U ∈ mero r) :
    IsAlgebraic (MvPolynomial σ K) U := by
  by_contra ht
  refine Auxiliary.not_algebraicIndependent (v := fun i : Option σ => i.elim U X) Fintype.card_option hr (Option.rec hc X_mem_conv) hD
    (Auxiliary.den_prod hmul (Option.rec hU fun _ => Auxiliary.den_monomial _)) (fun m hm => ?_) ?_
  · obtain ⟨μ, h1, h2, h3⟩ := h m hm
    have := Lowest.hasSubst (μ := μ) (c := -(m : K)) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul])
    exact ⟨μ, h1, Option.rec h3 fun i => by simpa [subst_X this] using h2 i⟩
  have : (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom =
      ((Polynomial.aeval (R := MvPolynomial σ K) U).toRingHom.comp (MvPolynomial.optionEquivLeft K σ).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Option.rec ?_ fun i => ?_) <;> simp [algebraMap_apply', MvPowerSeries.algebraMap_apply]
  change Function.Injective (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom
  rw [this]
  exact (transcendental_iff_injective.1 ht).comp (MvPolynomial.optionEquivLeft K σ).injective

theorem isAlgebraic_axis (h : IsAlgebraic (MvPolynomial σ K) U) (i : σ) :
    IsAlgebraic (Polynomial K) (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) := by
  obtain ⟨P, P0, hP⟩ := h
  obtain ⟨⟨k, α⟩, h0, hα⟩ := exists_minimalFor_of_wellFoundedLT (fun p : ℕ × (σ →₀ ℕ) => coeff p.2 (P.coeff p.1 : MvPowerSeries σ K) ≠ 0)
    (·.2.erase i) (let ⟨α, h⟩ := MvPolynomial.ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 P0); ⟨(_, α), h⟩)
  choose q hq using fun k => Slice.exists_polynomial i (α.erase i) (P.coeff k)
  refine ⟨∑ k ∈ P.support, .monomial k (q k), fun e => h0 ?_, ?_⟩
  · have : P.coeff k ≠ 0 := fun e => by simp [e] at h0
    have : q k = 0 := by simpa [Polynomial.coeff_monomial, this] using congr(($e).coeff k)
    simpa [this, Finsupp.erase_add_single] using congrArg (PowerSeries.coeff (α i)) (hq k).symm
  · rw [show (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) = Slice.slice i 0 U by ext; simp,
      ← (Slice.slice i (α.erase i)).map_zero, ← hP, Polynomial.aeval_def U, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [algebraMap_apply', Algebra.algebraMap_self, map_id, RingHom.id_apply,
      Slice.slice_mul (γ := α.erase i) (f := (P.coeff k : MvPowerSeries σ K)) (by simp) fun β h => hα (j := (k, β)) h, Slice.slice_pow]
    simp [PowerSeries.algebraMap_apply', hq]

end PCurvatureTheory.Abel
