import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

noncomputable section
namespace AbcNumberFields.Relative
open NumberField IsDedekindDomain NNReal

namespace PlaceBelow

private lemma toNNReal_base_pow {e e' : ℝ≥0} (he : e ≠ 0) (he' : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal he' x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx, ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def primeBelow (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma exists_pow (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) = FinitePlace.mk (primeBelow Q) z ^ m := by
  have : Q.asIdeal.LiesOver (primeBelow (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (primeBelow (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have hf0 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(primeBelow (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal
      (primeBelow (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero hf0), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (primeBelow (A := A) Q) Q z, map_pow,
    toNNReal_base_pow (HeightOneSpectrum.absNorm_ne_zero (primeBelow (A := A) Q)) _ hf0 (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma eq_of_pow_eq (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end PlaceBelow

open PlaceBelow in
theorem placeBelow : PlaceBelow := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => eq_of_pow_eq w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := exists_pow (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (primeBelow W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end AbcNumberFields.Relative
