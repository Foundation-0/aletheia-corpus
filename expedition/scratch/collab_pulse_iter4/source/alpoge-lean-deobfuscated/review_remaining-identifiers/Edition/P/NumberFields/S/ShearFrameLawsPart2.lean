/- Reading edition
Establishes how shear vectors and shear matrices interact with the iterated jump matrix
under the triple form, including composition, invertibility and frame independence,
yielding the shear frame laws.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ShearFrameLaws
variable {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n)

theorem row_empty_eq_one (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [ValueContext.row, K.monEmptyEq]

theorem jump_matrix_empty_column {σ : Type} [DecidableEq σ] [IndexIntegrality σ] (α γ : σ) :
    K.indexedBlockRow σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [ValueContext.indexedBlockRow]
  split_ifs <;> simp [row_empty_eq_one]

theorem triple_form_jump_matrix {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] (α : σ) (v : σ × K.C → ℤ) :
    tripleForm (K.indexedBlockRow σ) α v = ∑ I, K.row (IndexIntegrality.int α) I * (v (α, I) : A.CoordPolynomial) := by
  simp only [tripleForm, ValueContext.indexedBlockRow, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem triple_form_jump_of_int {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] {α : σ}
    (h : IndexIntegrality.int α = true) (v : σ × K.C → ℤ) : tripleForm (K.indexedBlockRow σ) α v = v (α, ∅) := by
  simp [triple_form_jump_matrix, ValueContext.row, h]

theorem triple_form_shear_matrix {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    tripleForm (addRowsWithCoefficients top bot e w) α v = tripleForm w α v + ∑ β with top β = α, e β * tripleForm w (bot β) v := by
  simp only [tripleForm, addRowsWithCoefficients, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem shear_vector_apply_of_ne_top {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : emptyComponentShear top bot c v l = v l := by
  simp [emptyComponentShear, h]

theorem shear_vector_comp {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    emptyComponentShear top bot c' (emptyComponentShear top bot c v) = emptyComponentShear top bot (c + c') v := by
  funext l
  simp only [emptyComponentShear, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem shear_vector_zero {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : emptyComponentShear top bot 0 v = v := by
  funext l
  simp [emptyComponentShear]

theorem shear_vector_right_invertible {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : IsRightInvertible (emptyComponentShear top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨emptyComponentShear top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [emptyComponentShear, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [shear_vector_comp h, neg_add_cancel, shear_vector_zero]

theorem top_ne_bot_of_int_flags {σ B : Type} [IndexIntegrality σ] {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] {B : Type} [Fintype B]

theorem triple_form_jump_shear_vector {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : tripleForm (K.indexedBlockRow σ) α (emptyComponentShear top bot c v) =
      tripleForm (K.indexedBlockRow σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.CoordPolynomial) := by
  rw [triple_form_jump_matrix, triple_form_jump_matrix]
  simp only [emptyComponentShear, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [ValueContext.val, Finset.sum_mul, ValueContext.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem shear_vector_equivariant {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.CoordPolynomial) : IsRowFormPullback (emptyComponentShear top bot c) (addRowsWithCoefficients top bot e (K.indexedBlockRow σ))
      (addRowsWithCoefficients top bot (fun β => e β + K.val (c β)) (K.indexedBlockRow σ)) := by
  refine ⟨shear_vector_right_invertible (top_ne_bot_of_int_flags hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), tripleForm (K.indexedBlockRow σ) (bot β) u = u (bot β, ∅) :=
    fun β u => triple_form_jump_of_int K (hk β).2 u
  have hs : ∀ β, emptyComponentShear top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    shear_vector_apply_of_ne_top top bot c v fun β' => top_ne_bot_of_int_flags hk β' β
  rw [triple_form_shear_matrix, triple_form_shear_matrix, triple_form_jump_shear_vector K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [IndexIntegrality σ] in
theorem frame_of_coeff_independent {𝒜 : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 → A.CoordPolynomial)
    (h : ∀ g : σ → AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    IsFrameAtPrime P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem compatible_row_add_of_int_flags {σ : Type} [Finite σ] [DecidableEq σ] [IndexIntegrality σ] {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (e : B → A.CoordPolynomial) (P : A.pairConsistencyIndicator) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot e (K.indexedBlockRow σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IndexIntegrality.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IndexIntegrality.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine frame_of_coeff_independent P _ fun g hg => ?_
  have h1 : ∀ γ, IndexIntegrality.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [addRowsWithCoefficients, jump_matrix_empty_column, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IndexIntegrality.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [addRowsWithCoefficients, jump_matrix_empty_column, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IndexIntegrality.int α
    · simp [h1 α hα']
    · simp [addRowsWithCoefficients, jump_matrix_empty_column, Ne.symm hα, htop _ α hα']
  · simp

theorem jump_matrix_frame_laws : FrameRowFormCompatibility K σ where
  frame P := by
    refine frame_of_coeff_independent P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [jump_matrix_empty_column, Ne.symm hα]) (by simp)] at this
    simpa [jump_matrix_empty_column] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change tripleForm (K.indexedBlockRow σ) (f β) v = _
    rw [triple_form_jump_matrix, triple_form_jump_matrix, hk]
    rfl
  add α γ u hNonzero hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨mapFirstCoordinate (singleCoordinateShear α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [mapFirstCoordinate, singleCoordinateShear, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [mapFirstCoordinate, singleCoordinateShear, Function.update_apply, hNonzero.symm]
      · simp [mapFirstCoordinate, singleCoordinateShear, Function.update_apply, h1]
    · simp only [triple_form_shear_matrix, triple_form_jump_matrix]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, mapFirstCoordinate, singleCoordinateShear,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [mapFirstCoordinate, singleCoordinateShear, hβ, Ne.symm hβ]
  shearMatrix top bot c hsep := by
    refine ⟨fun v => ?_, shear_vector_right_invertible (fun β β' => hsep.2 β β') c, fun hk e => shear_vector_equivariant K hk c e⟩
    rw [shear_vector_comp (fun β β' => hsep.2 β β'), add_neg_cancel, shear_vector_zero]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem copy_matrix_eq_shear (z : ι → K.C → ℤ) : shearedCoordinateRows K dep z = addRowsWithCoefficients (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
    (fun β => (β, true)) (fun β => K.val (z (ArithmeticCore.G.SignedDigitExpansion.slot β))) (K.indexedBlockRow (IsPlaneNorm dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [shearedCoordinateRows, ArithmeticCore.G.survives, addRowsWithCoefficients]

theorem mem_and_val_add (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [ValueContext.val, add_mul, Finset.sum_add_distrib]

end ShearFrameLaws

open ShearFrameLaws in
theorem shear_frame_laws_holds : auxiliaryStatement := by
  intro A n K
  refine ⟨fun σ _ _ _ => jump_matrix_frame_laws K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : SignedDigitExpansion dep, IndexIntegrality.int (((β, false) : IsPlaneNorm dep)) = false ∧
      IndexIntegrality.int (((β, true) : IsPlaneNorm dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_ne_bot_of_int_flags hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, copy_matrix_eq_shear K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [shearedCoordinateRows, ArithmeticCore.G.survives, ValueContext.val]
  · funext v l
    simp [pairedCoordinateShear, emptyComponentShear]
  · simp only [pairedCoordinateShear]
    rw [shear_vector_comp hsep]
    have h0 : ((fun β : SignedDigitExpansion dep => z (ArithmeticCore.G.SignedDigitExpansion.slot β)) + fun β => (-z) (ArithmeticCore.G.SignedDigitExpansion.slot β)) = 0 := by
      funext β I
      simp
    rw [h0, shear_vector_zero]
  · have he : (fun β : SignedDigitExpansion dep => K.val ((z' + z) (ArithmeticCore.G.SignedDigitExpansion.slot β))) =
        fun β => K.val (z' (ArithmeticCore.G.SignedDigitExpansion.slot β)) + K.val (z (ArithmeticCore.G.SignedDigitExpansion.slot β)) := by
      funext β
      rw [Pi.add_apply, mem_and_val_add]
    rw [copy_matrix_eq_shear, copy_matrix_eq_shear, he]
    exact shear_vector_equivariant K hk _ _
  · rw [copy_matrix_eq_shear]
    exact compatible_row_add_of_int_flags K hk _ P

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
