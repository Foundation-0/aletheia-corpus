module

public import AbcConjecture.Foundations.Tiling.RankRealization.SylvesterRank
public import AbcConjecture.Foundations.Tiling.RankRealization.ColumnSums
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.RankRealization

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : TwoSided C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def columnImagePresentation (R : Type) (a : C) : Pres C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def rowKernelPresentation (C : Type) (b : R) : Pres C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem columnImagePresentation_mono : Monotone (columnImagePresentation R : C → Pres C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [columnImagePresentation]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [columnImagePresentation, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem rowKernelPresentation_mono : Monotone (rowKernelPresentation C : R → Pres C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, one_respects, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [rowKernelPresentation, mul_apply, single_apply, one_apply, e, eq_comm]

theorem base_columnImagePresentation (a : ι → C) : base r (columnImagePresentation R ∘ a) = 0 := by
  have : con (columnImagePresentation R ∘ a) = 0 := by
    ext x y
    simp [con, columnImagePresentation]
  rw [base, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def joint : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (con (Sum.elim (columnImagePresentation R ∘ a) (rowKernelPresentation C ∘ b))) (out (Sum.elim (columnImagePresentation R ∘ a) (rowKernelPresentation C ∘ b)) (fromCols t 1))
def apart : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (con (rowKernelPresentation C ∘ b)) (out (rowKernelPresentation C ∘ b) 1))

theorem joint_le : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (joint a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (apart (C := C) b t) := by
  classical
  refine mul_le r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [joint, apart, mul_apply, con, out, columnImagePresentation, rowKernelPresentation, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem le_joint : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (apart (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (joint a b t) := by
  classical
  refine mul_le r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [joint, apart, mul_apply, con, out, columnImagePresentation, rowKernelPresentation, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem len_joint : len r (Sum.elim (columnImagePresentation R ∘ a) (rowKernelPresentation C ∘ b)) (fromCols t 1) =
    r.N b a t + len r (rowKernelPresentation C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : full r (Sum.elim (columnImagePresentation R ∘ a) (rowKernelPresentation C ∘ b)) (fromCols t 1) =
      r.N b a t + full r (rowKernelPresentation C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (joint_le r a b t) (le_joint r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, coe_len, h, base_sum, base_columnImagePresentation, zero_add]
  ring
end split

theorem exists_windowRealization_finite : Nonempty (LengthRealization r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (presentationSylvesterRank r).exists_len
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → Pres C R) (t : Matrix κ ι ℚ),
      FiniteLengthSystem.lg (M := M) (cols t (U ∘ τ)) = len r τ t := fun τ t => by
    rw [cols, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toLen, U ∘ columnImagePresentation R, U ∘ rowKernelPresentation C, hU.comp columnImagePresentation_mono, hU.comp rowKernelPresentation_mono, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← comap_rows, ← cols_one, ← M.rel_map, map_cols, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteLengthSystem.rel_ne_top _ _) ENNReal.coe_ne_top, FiniteLengthSystem.toReal_rel_of_le le_sup_right,
    ← cols_fromCols, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, len_joint]
  simp

end AbcFoundations.Tiling.RankRealization
