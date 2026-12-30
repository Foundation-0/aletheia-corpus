module

public import AbcConjecture.Foundations.Places.DegreeExistence.Nesting
public import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.Elements

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
open SubobjectElements
variable {A : Arith} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem Closes.reindex {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.Closes ι S a 0 X y)
    (e : ι ≃ κ) (hT : Arith.perm e S = T) (hb : ∀ i, b (e i) = a i) : A.Closes κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.perm e
  rwa [hT, hab] at h'

theorem eTotalTorsion_le_frame (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.eTotalTorsion (fstProjMatrix ι κ) S ≤
      A.eTotalTorsion (fstProjMatrix (ι ⊕ μ) (κ ⊕ ν)) (perm (Equiv.sumSumSumComm ι κ μ ν) (subDirectSum S (subDirectSum T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [fstProjMatrix_sum_sum, tauAtE_perm, tauAtE_fromBlocks_osum]
  exact le_self_add

theorem Closes.nest_frame {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.Closes (κ ⊕ ν) (subDirectSum (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.Closes (ι ⊕ μ) (subDirectSum (sharp S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.eTotalTorsion (fstProjMatrix ι κ) S + X ≤ X'' ∧ A.Closes ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (subDirectSum S (subDirectSum T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flat_frame (V := T)] at h'
  rw [← sharp_frame (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.nest h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact eTotalTorsion_le_frame S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.reindex (Equiv.sumSumSumComm ι κ μ ν).symm (perm_symm rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def Lifts (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.Closes ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.Closes κ T b 0 X' y'

namespace Lifts
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.Lifts S a T b d) (hd : d' ≤ d) : A.Lifts S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.Lifts S a T b d) (h' : A.Lifts T b V c d') : A.Lifts S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', hc''⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, hc''⟩

theorem reindex (e : ι ≃ κ) (hT : perm e S = T) (hb : ∀ i, b (e i) = a i) : A.Lifts S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindex e hT hb⟩

theorem assoc : A.Lifts (subDirectSum (subDirectSum S T) V) (Sum.elim (Sum.elim a b) c)
    (subDirectSum S (subDirectSum T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindex (Equiv.sumAssoc ι κ μ) perm_assoc (by rintro ((i | i) | i) <;> rfl)

theorem assoc_symm : A.Lifts (subDirectSum S (subDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (subDirectSum (subDirectSum S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindex (Equiv.sumAssoc ι κ μ).symm (perm_symm perm_assoc) (by rintro (i | i | i) <;> rfl)

theorem swap : A.Lifts (subDirectSum S (subDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (subDirectSum T (subDirectSum S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindex (swapLeft ι κ μ) perm_swapLeft (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : perm e S = T) (hb : ∀ i, b (e i) = a i) :
    A.Lifts (subDirectSum S V) (Sum.elim a c) (subDirectSum T V) (Sum.elim b c) 0 :=
  reindex (e.sumCongr (Equiv.refl μ)) (by rw [perm_sumCongr, hT, perm_refl])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : perm e S = T) (hb : ∀ i, b (e i) = a i) :
    A.Lifts (subDirectSum V S) (Sum.elim c a) (subDirectSum V T) (Sum.elim c b) 0 :=
  reindex ((Equiv.refl μ).sumCongr e) (by rw [perm_sumCongr, hT, perm_refl])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.Lifts S a S a' (α * FiniteLengthSystem.lg S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem gate {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.Lifts (subDirectSum (img g S) V) (Sum.elim b c) (subDirectSum (subDirectSum S ⊥) V) (Sum.elim (Sum.elim a b) c) (-sumLogRowSupport g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.gate hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.Lifts (subDirectSum (flat Q) V) (Sum.elim 0 c) (subDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := Closes.closes_by_unit_columns (subDirectSum (sharp Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.nest_frame h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.reindex
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [perm_sumCongr, perm_refl, perm_trans, perm_comm, perm_sumEmpty]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem sharp (Q : A.M.Sub (ι ⊕ κ)) : A.Lifts (subDirectSum (sharp Q) V) (Sum.elim 0 c) (subDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := Closes.closes_by_unit_columns (subDirectSum (Arith.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.nest_frame hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.reindex
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [perm_sumCongr, perm_refl, perm_sumEmpty]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end Lifts

theorem freshCostRowWeight_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.freshCostRowWeight (Sum.elim U U') (Sum.elim a a') = A.freshCostRowWeight U a + A.freshCostRowWeight U' a' := by
  simp [freshCostRowWeight, Fintype.sum_sum_type]

theorem freshCostRowWeight_comp (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.freshCostRowWeight (U ∘ e) (a ∘ e) = A.freshCostRowWeight U a :=
  e.sum_comp fun j => a j * FiniteLengthSystem.lg (U j) + Real.binEntropy (FiniteLengthSystem.lg (U j))

theorem freshCostRowWeight_bot (a : ι → ℝ) : A.freshCostRowWeight (fun _ => ⊥) a = 0 := by
  simp [freshCostRowWeight, FiniteLengthSystem.length_bot₂]

theorem freshCostRowWeight_empty [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.freshCostRowWeight U a = 0 := by
  simp [freshCostRowWeight]

end Arith
end AbcFoundations
