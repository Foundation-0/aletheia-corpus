module

public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.InitialPieces

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
open SubobjectElements
variable {A : Arith} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def IsPreparable (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.steps) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.Lifts (subDirectSum S S') (Sum.elim 0 a') (subDirectSum (HarderNarasimhan.directSumSub U) S') (Sum.elim a₀ a') (A.freshCostRowWeight U a₀ - B)

namespace IsPreparable
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem step {U : A.M.Sub Unit} (hU : U ∈ A.steps) : A.IsPreparable U (A.freshCostRowWeight (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [tensorDirectSum_unit_eq, sub_self]
  exact Lifts.reindex (Equiv.refl _) perm_refl fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.IsPreparable S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [freshCostRowWeight_empty, sub_self, eq_of_isEmpty (HarderNarasimhan.directSumSub _) S]
  exact Lifts.reindex (Equiv.refl _) perm_refl fun _ => rfl

theorem of_lifts (h : A.IsPreparable S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.Lifts (subDirectSum T S') (Sum.elim 0 a') (subDirectSum S S') (Sum.elim 0 a') 0) : A.IsPreparable T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem perm (h : A.IsPreparable S B) (e : ι ≃ κ) : A.IsPreparable (perm e S) B :=
  h.of_lifts fun _ _ => Lifts.left e.symm (perm_symm rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.IsPreparable Q B) : A.IsPreparable (flat Q) B := h.of_lifts fun _ _ => Lifts.flat Q

theorem sharp {Q : A.M.Sub (ι ⊕ κ)} (h : A.IsPreparable Q B) : A.IsPreparable (sharp Q) B := h.of_lifts fun _ _ => Lifts.sharp Q

theorem preparable_directSum (h : A.IsPreparable S B) (h' : A.IsPreparable T B') : A.IsPreparable (subDirectSum S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [tensorDirectSum_elim_eq_subDirectSum, freshCostRowWeight_elim, ← Sum.elim_zero_zero]
  refine ((((Lifts.assoc.trans (h _ _)).trans Lifts.swap).trans (h' _ _)).trans Lifts.assoc_symm).mono ?_
  linarith

theorem copies (h : A.IsPreparable S B) (n : ℕ) : A.IsPreparable (copies n S) (n * B) := by
  induction n with
  | zero => simpa using empty (Arith.copies 0 S)
  | succ n ih =>
    rw [← copies_succ, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.preparable_directSum ih).perm _

theorem img (h : A.IsPreparable S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.IsPreparable (img g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -sumLogRowSupport g - r * FiniteLengthSystem.lg S + (A.freshCostRowWeight U a - B) + r * FiniteLengthSystem.lg (HarderNarasimhan.directSumSub U)
  refine ⟨A.freshCostRowWeight U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.bot_mem_steps⟩,
    fun V c => ?_⟩
  have gate : A.Lifts (Arith.subDirectSum (Arith.img g S) V) (Sum.elim 0 c) (Arith.subDirectSum S (Arith.subDirectSum ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-sumLogRowSupport g + 0) :=
    (Lifts.gate hg fun k i _ => by simpa using hr (k, i)).trans Lifts.assoc
  have down : A.Lifts (Arith.subDirectSum S (Arith.subDirectSum (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    Lifts.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.Lifts (Arith.subDirectSum (HarderNarasimhan.directSumSub U) (Arith.subDirectSum (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    Lifts.shift r (by rintro (i | i | i) <;> simp)
  rw [tensorDirectSum_elim_eq_subDirectSum, tensorDirectSum_bot]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans Lifts.assoc_symm).mono (le_of_eq ?_)
  simp only [d, FiniteLengthSystem.length_oplus]
  ring

theorem bound (h : A.IsPreparable S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.steps) {c : μ → ℝ} {X y}
    (hc : A.Closes (ι ⊕ μ) (Arith.subDirectSum S (HarderNarasimhan.directSumSub V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.freshCostRowWeight V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← tensorDirectSum_elim_eq_subDirectSum] at hc'
  obtain ⟨hX', hle⟩ := hc'.run_tensorDirectSum_le_freshRowWeight (Sum.forall.2 ⟨hU, hV⟩)
  rw [freshCostRowWeight_elim] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem eTotalTorsion_cut_ne_top {Q : A.M.Sub (ι ⊕ κ)} (h : A.IsPreparable Q B) : A.eTotalTorsion (fstProjMatrix ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := Closes.closes_by_unit_columns (Arith.flat Q) 0
  obtain ⟨X, h₀⟩ := Closes.closes_by_unit_columns (Arith.sharp Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.nest h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.reindex (T := Arith.subDirectSum Q (HarderNarasimhan.directSumSub (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (perm_symm perm_sumEmpty) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end IsPreparable

theorem exists_isPreparable {S : A.M.Sub ι} (h : A.Word S) : ∃ B, A.IsPreparable S B := by
  refine word_induction (P := fun ι _ S => ∃ B, A.IsPreparable S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, IsPreparable.step hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.preparable_directSum h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.perm e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.img hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.sharp⟩

theorem eTotalTorsion_le_cut_graph [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.eTotalTorsion t S ≤ A.eTotalTorsion (fstProjMatrix κ ι) (img (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := tauAtE_mul_le ℓ (fstProjMatrix κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [fstProjMatrix_mul_graph, tauAtE_split ℓ split, add_zero] at this

end Arith
end AbcFoundations
