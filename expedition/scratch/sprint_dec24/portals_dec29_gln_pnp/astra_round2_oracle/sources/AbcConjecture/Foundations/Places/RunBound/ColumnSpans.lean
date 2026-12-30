module

public import AbcConjecture.Foundations.Places.JoinDegree
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace RunBound
universe u
open PP PP.Sub

section PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem col_le_span (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).col (fun j => v j i) ≤ span v U :=
  Finset.le_sup (f := fun i => (U i).col fun j => v j i) (Finset.mem_univ i)

theorem span_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).col (fun j => v j i) ≤ B) : span v U ≤ B := Finset.sup_le fun i _ => h i

theorem span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : span v U ≤ span v V :=
  span_le fun i => (col_mono _ (h i)).trans (col_le_span v V i)

theorem span_fromCols (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    span (Matrix.fromCols v v') U = span v (fun i => U (.inl i)) ⊔ span v' fun i => U (.inr i) := by
  refine le_antisymm (span_le ?_) (sup_le (span_le fun i => ?_) (span_le fun i => ?_))
  · rintro (i | i)
    · exact (col_le_span v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (col_le_span v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact col_le_span (Matrix.fromCols v v') U (.inl i)
  · exact col_le_span (Matrix.fromCols v v') U (.inr i)

theorem col_le_pow (v : ρ → R) (U : M.Sub Unit) : U.col v ≤ U.pow ρ := by
  have h := map_pow_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

theorem mem_span_one [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (span (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : span (1 : Matrix ρ ρ R) U ≤ (U j).comap (selectionMatrix₂ R fun _ => j) := span_le fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_col.1 hy
      rw [mem_comap_selectionMatrix]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact mem_comap_selectionMatrix.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => col_le_span 1 U i (mem_col.2 ⟨x i, h i, rfl⟩)

theorem span_one_inf_pow [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    span (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = span 1 fun j => V ⊓ U j :=
  ext_mem fun x => by
    simp only [mem_inf, mem_span_one, mem_pow]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem onto_of_hasUnits [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasUnits v) : Onto v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : PreLen.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add (A A' B : M.toPP.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.rel_sup_add_rel_inf_le A A' B)

theorem rel_span_le (v : Matrix ρ κ R) (U : κ → M.toPP.Sub Unit) (B : M.toPP.Sub ρ) :
    M.rel (span v U) B ≤ ∑ i, M.rel ((U i).col fun j => v j i) B := by
  classical
  unfold span
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rel_sup_le_add M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_rel_chain {A : ℕ → M.toPP.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_self]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem directSum_eq_span_one [DecidableEq ρ] (U : ρ → M.Sub Unit) : HarderNarasimhan.directSumSub U = span (1 : Matrix ρ ρ K) U := by
  have e : HarderNarasimhan.directSumSub U = ⨅ j, (U j).comap (selectionMatrix₂ K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => mem_span_one.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact mem_comap_selectionMatrix.1 (iInf_le (fun j => (U j).comap (selectionMatrix₂ K fun _ : Unit => j)) j hx)
  · exact mem_comap_selectionMatrix.2 (mem_span_one.1 hx j)

theorem length_sup_sub_length_le {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteLengthSystem.lg (B ⊔ C) - FiniteLengthSystem.lg B ≤ FiniteLengthSystem.lg (A ⊔ C) - FiniteLengthSystem.lg A := by
  have h₁ := ValLat.rel_anti_right C h
  rwa [ValLat.rel_eq_sup, ValLat.rel_eq_sup, sup_comm C, sup_comm C] at h₁

theorem length_sup_column_sub_le (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.col v ≤ B) :
    FiniteLengthSystem.lg (B ⊔ U'.col v) - FiniteLengthSystem.lg B ≤ FiniteLengthSystem.lg U' - FiniteLengthSystem.lg U := by
  refine (length_sup_sub_length_le hB _).trans ?_
  rw [sup_eq_right.2 (col_mono v h), ← FiniteLengthSystem.toReal_rel_of_le (col_mono v h), ← FiniteLengthSystem.toReal_rel_of_le h]
  exact ENNReal.toReal_mono (FiniteLengthSystem.rel_ne_top _ _) (M.toPreLen.rel_map_le _ _ _)

theorem length_span_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteLengthSystem.lg (M := M) (span (1 : Matrix ρ ρ K) U) = ∑ j, FiniteLengthSystem.lg (U j) := by
  unfold span
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [FiniteLengthSystem.length_bot₂]
  | insert i s hi ih =>
    have hcol : FiniteLengthSystem.lg (M := M) ((U i).col fun j => (1 : Matrix ρ ρ K) j i) = FiniteLengthSystem.lg (U i) := by
      have hs : selectionMatrix₂ K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [selectionMatrix_mul₂]
      have := FiniteLengthSystem.length_eq_map_add_ker (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [ker_eq_bot hs, inf_bot_eq, FiniteLengthSystem.length_bot₂, add_zero] at this
      exact this.symm
    have hker : (s.sup fun k => (U k).col fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).comap (selectionMatrix₂ K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := mem_col.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine mem_comap_selectionMatrix.2 (Sub.mem_bot.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).col fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).col fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := mem_col.1 hy.1
      have h₀ := congrFun (Sub.mem_bot.1 (mem_comap_selectionMatrix.1 (hker hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.mem_bot.2 ?_
      funext
      simp [h₀]
    have hmod := FiniteLengthSystem.length_modular₂ (M := M) ((U i).col fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).col fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, FiniteLengthSystem.length_bot₂, add_zero, hcol, ih] at hmod
    rw [Finset.sup_insert, Finset.sum_insert hi, hmod]
end FiniteLengthSystem

end RunBound
end AbcFoundations
