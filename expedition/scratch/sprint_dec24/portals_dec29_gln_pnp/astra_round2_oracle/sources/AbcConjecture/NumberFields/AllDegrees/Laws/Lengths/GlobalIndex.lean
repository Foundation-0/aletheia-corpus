import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

namespace IndexFromParts

theorem sum_log_mul_le (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end IndexFromParts

open IndexFromParts in
theorem indexFromParts : IndexFromParts := by
  intro sup inf lower valuations sumLe A q a U U' V ha hU hU'
  classical
  set s := (Heights.Setup.supp (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := sumLe A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.lenOff q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a W W' := fun W W' => by
    simp only [ArithOver.lenOff, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_mul_le s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_mul_le s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have hdepth := (valuations A.F q a ha).2
    have key : depthOff q a * ValLat.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.lenMod ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' := by
      rw [hdepth, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
