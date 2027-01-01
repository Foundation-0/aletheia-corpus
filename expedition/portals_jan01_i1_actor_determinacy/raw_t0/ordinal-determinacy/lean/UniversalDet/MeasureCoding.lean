import UniversalDet.MeasureInput

/-! Recover relations on pairs of ordinals from (8.2).
First use any partial enumeration in J, then specialize to a square
of an infinite ordinal large enough for both coordinates. -/
namespace UniversalDet.Measure
noncomputable section
open ZFSet Limit.Packing
variable {D J X Y F A I : Z} {α β : Ord}

theorem OrdinalEquality.listed (eq : OrdinalEquality D J)
    (m : ModelsZF D) (n : ModelsZF J) (sub : J ⊆ D)
    (ha : α.toZFSet ∈ J) (hx : X ∈ J) (l : Lists J α.toZFSet X)
    (hy : Y ∈ D) (inc : Y ⊆ X) : Y ∈ J := by
  obtain ⟨f,hf,u,c⟩ := l
  let T := α.toZFSet.sep fun i => ∃ y ∈ Y, pair i y ∈ f
  have ht : T ∈ D := by
    have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
    exact p.sep m (sub ha) ![Y,f] (by intro i; fin_cases i; exact hy; exact sub hf)
  have tj := eq _ (sub ha) _ ht sep_subset
  have h : Y = X.sep (fun y => ∃ i ∈ T, pair i y ∈ f) := by
    ext y
    rw [mem_sep]
    constructor
    · intro a
      obtain ⟨i,b,e⟩ := c _ (inc a)
      exact ⟨inc a,i,mem_sep.mpr ⟨b,y,a,e⟩,e⟩
    · rintro ⟨_,i,b,e⟩
      obtain ⟨_,z,hz,d⟩ := mem_sep.mp b
      exact (u d e) ▸ hz
  rw [h]
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  exact p.sep n hx ![T,f] (by intro i; fin_cases i; exact tj; exact hf)

/-- No hypothesis that products of ordinals are themselves ordinals. -/
theorem OrdinalEquality.relation (eq : OrdinalEquality D J)
    (m : ModelsZF D) (n : ModelsZF J) (sub : J ⊆ D)
    (ha : α.toZFSet ∈ J) (hb : β.toZFSet ∈ J) (hy : Y ∈ D)
    (inc : Y ⊆ prod α.toZFSet β.toZFSet) : Y ∈ J := by
  let γ := max (max α β) Ordinal.omega0
  have hc : (max α β).toZFSet ∈ J := by
    rcases le_total α β with l|l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  have hg : γ.toZFSet ∈ J := by
    unfold γ
    rcases le_total (max α β) Ordinal.omega0 with l|l
    · rw [max_eq_right l]
      exact n.omega_mem
    · rwa [max_eq_left l]
  have l : Lists J γ.toZFSet (prod γ.toZFSet γ.toZFSet) := square n hg (le_max_right _ _)
  apply eq.listed m n sub hg (n.product hg hg) l hy
  intro p hp
  obtain ⟨x,hx,y,hy',rfl⟩ := mem_prod.mp (inc hp)
  exact pair_mem_prod.mpr ⟨Limit.Packing.sub ((le_max_left _ _).trans (le_max_left _ _)) hx,
    Limit.Packing.sub ((le_max_right _ _).trans (le_max_left _ _)) hy'⟩

end
end UniversalDet.Measure
