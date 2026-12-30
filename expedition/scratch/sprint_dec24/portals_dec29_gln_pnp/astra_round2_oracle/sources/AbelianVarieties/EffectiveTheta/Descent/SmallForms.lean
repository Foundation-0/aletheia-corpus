import AbelianVarieties.EffectiveTheta.Descent.Defs
import ForMathlib.Computability.ComputablePredicates

namespace FibrePower

open GaussHyp MvPolynomial NumberField Height Module Function Set

variable {ι : Type} {e : ℕ → ℕ}

theorem exists_finset_small [Fintype ι] {n : ℕ} (hn : Fintype.card ι ≤ n) (a : ℕ) :
    ∃ S : Finset (MvPolynomial ι ℤ), S.card ≤ (2 * a + 1) ^ (a + 1) ^ n ∧
      ∀ H : MvPolynomial ι ℤ, H.totalDegree ≤ a → (∀ α, (H.coeff α).natAbs ≤ a) → H ∈ S := by
  classical
  let m : (ι → Fin (a + 1)) → ι →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)
  have hm : Injective m := fun β γ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
  refine ⟨(Fintype.piFinset fun _ : ι → Fin (a + 1) => Finset.Icc (-(a : ℤ)) a).image
    fun c => ∑ β, monomial (m β) (c β), Finset.card_image_le.trans ?_, fun H hd hc => ?_⟩
  · have h1 : (Finset.Icc (-(a : ℤ)) a).card = 2 * a + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hn)
  · refine Finset.mem_image.2 ⟨fun β => H.coeff (m β), Fintype.mem_piFinset.2 fun β => ?_, ?_⟩
    · have := hc (m β)
      rw [Finset.mem_Icc]
      omega
    · ext α
      rw [coeff_sum]
      simp only [coeff_monomial]
      by_cases hα : ∃ β, m β = α
      · obtain ⟨β, rfl⟩ := hα
        simp [hm.eq_iff]
      · rw [Finset.sum_eq_zero fun β _ => ite_eq_right fun h => hα ⟨β, h⟩]
        by_contra h0
        have hs : α ∈ H.support := mem_support_iff.2 (Ne.symm h0)
        have hi : ∀ i, α i < a + 1 := fun i =>
          Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree H i)).trans hd)
        exact hα ⟨fun i => ⟨α i, hi i⟩, Finsupp.ext fun i => rfl⟩

theorem le_iterate_step (e : ℕ → ℕ) (t n : ℕ) : n ≤ (step e)^[t] n := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.trans (by unfold step; omega)

theorem le_bound (e : ℕ → ℕ) (n : ℕ) : n ≤ bound e n := le_iterate_step e _ n

theorem computable_bound (he : Computable e) : Computable (bound e) := by
  have hs : Computable (step e) := by
    unfold step
    fun_prop
  exact ComputabilityAndHeights.ComputableClosure.iterate (h := fun (_ : ℕ) x => step e x) (n := fun n : ℕ => n + 1) (g := fun n : ℕ => n)
    (hs.comp Computable.snd) Computable.succ Computable.id

end FibrePower
