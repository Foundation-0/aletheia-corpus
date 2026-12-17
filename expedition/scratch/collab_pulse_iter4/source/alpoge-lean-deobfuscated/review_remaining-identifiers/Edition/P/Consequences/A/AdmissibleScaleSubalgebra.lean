/- Reading edition
Defines a degree admissibility condition on polynomial coordinates and the subalgebra of
elements with bounded-denominator basis expansions, proving closure under products and
partial derivations.
-/

module

public import P.Consequences.C.CoordinateSubalgebraLocalRings

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace AdmissibleCoordinateSubalgebra

open Polynomial BasisCoordinateAlgebra IntegralBasisEvaluation CoordinateSubalgebraLocalRings

section AdmissibleScale

variable {L : Type} [Field L]

def AdmissibleScale (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem admissible_scale_zero (d N : ℕ) : AdmissibleScale (0 : L[X]) d N := Or.inl rfl

theorem AdmissibleScale.mono {c : L[X]} {d d' N N' : ℕ} (h : AdmissibleScale c d N) (hd : d' ≤ d) (hN : N ≤ N') : AdmissibleScale c d' N' :=
  h.imp id fun h => by omega

theorem AdmissibleScale.add {a b : L[X]} {d N : ℕ} (ha : AdmissibleScale a d N) (hb : AdmissibleScale b d N) : AdmissibleScale (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem AdmissibleScale.neg2 {a : L[X]} {d N : ℕ} (ha : AdmissibleScale a d N) : AdmissibleScale (-a) d N := by
  rcases ha with rfl | ha
  · simp [admissible_scale_zero]
  · exact Or.inr (by rwa [natDegree_neg])

theorem AdmissibleScale.sub2 {a b : L[X]} {d N : ℕ} (ha : AdmissibleScale a d N) (hb : AdmissibleScale b d N) : AdmissibleScale (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg2

theorem AdmissibleScale.sum2 {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, AdmissibleScale (f i) d N) :
    AdmissibleScale (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => AdmissibleScale c d N) (fun _ _ => AdmissibleScale.add) (admissible_scale_zero d N) h

theorem AdmissibleScale.mul_left2 {c : L[X]} {d N : ℕ} (Q : L[X]) (h : AdmissibleScale c d N) : AdmissibleScale (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [admissible_scale_zero]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem AdmissibleScale.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : AdmissibleScale a d₁ N₁) (hb : AdmissibleScale b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : AdmissibleScale (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [admissible_scale_zero]
  rcases hb with rfl | hb
  · simp [admissible_scale_zero]
  rcases hr with rfl | hr
  · simp [admissible_scale_zero]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem AdmissibleScale.of_mul_left_cancel {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : AdmissibleScale (Q * c) d (Q.natDegree + N)) :
    AdmissibleScale c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact admissible_scale_zero d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end AdmissibleScale

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem admissibleScale_productCoeffs {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, AdmissibleScale (a l) (𝓑.d l) N)
    (hb : ∀ l, AdmissibleScale (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : AdmissibleScale (productCoordinates 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine AdmissibleScale.sum2 _ _ fun l _ => AdmissibleScale.sum2 _ _ fun l' _ => AdmissibleScale.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.tableIntegral l l' c h

def boundedDenominatorSubalgebra : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AdmissibleScale (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = weightedGeneratorSum 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', productCoordinates 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact admissibleScale_productCoeffs hc hc' l
    · rw [← basis_eval_mul_basis_eval, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).mul_left2 Q').add (((hc' l).mul_left2 Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, weightedGeneratorSum_add,
        eval_basis_poly_mul_left, eval_basis_poly_mul_left, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [weightedGeneratorSum_const, map_one, one_mul]⟩

theorem mem_boundedDenominatorSubalgebra {f : Y.E} : f ∈ boundedDenominatorSubalgebra Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AdmissibleScale (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = weightedGeneratorSum 𝓑 Y.y c := Iff.rfl

theorem pd_mem_boundedDenominatorSubalgebra (j : 𝓑.Index2 ⊕ ι) {f : Y.E} (hf : f ∈ boundedDenominatorSubalgebra Y) : Y.pd j f ∈ boundedDenominatorSubalgebra Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * derivCoeffs (P.pd j) (c l) - derivCoeffs (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine AdmissibleScale.sub2 (AdmissibleScale.mul_left2 Q ?_) (((hc l).mul_left2 _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [coeff_derivCoeffs]
      · right; have := natDegree_derivCoeffs_le (P.pd j) (c l); omega
    · have := natDegree_derivCoeffs_le (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, pd_eval_basis_poly, partial_derivation_aeval_coord, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * derivCoeffs (P.pd j) (c l) - derivCoeffs (P.pd j) Q * c l) =
      (fun l => Q * derivCoeffs (P.pd j) (c l)) - (fun l => derivCoeffs (P.pd j) Q * c l) from rfl, basis_eval_sub,
      eval_basis_poly_mul_left, eval_basis_poly_mul_left, ← e, ← hf, map_mul]
    ring

end AdmissibleCoordinateSubalgebra
end ArithmeticResults.Curves2
