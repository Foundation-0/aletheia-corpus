import Erdos1183.TerminalTwin

/-! A fixed covered cube can be read through its projected giant
sum. This sum is additive over the two factors and stays constant
at every temporal position of the displayed row. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {I F : Finset α} {R : Finset β}
variable {e T t j a q u v : ℕ}

omit [PartialOrder α] in
theorem mass_project (wt : α → ℕ) (T : ℕ) (F I : Finset α) :
    mass (inducedWeight wt F) T (Tree.restrict F I) = mass wt T (F ∩ I) := by
  have he : Tree.extend (Tree.heavy (inducedWeight wt F) T ∩ Tree.restrict F I) =
      Tree.heavy wt T ∩ (F ∩ I) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2⟩,
        mem_inter.mpr ⟨y.property,Tree.mem_restrict.mp h₂⟩⟩
    · intro hx
      obtain ⟨hm,hx⟩ := mem_inter.mp hx
      obtain ⟨hf,hi⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,hf⟩,mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩,Tree.mem_restrict.mpr hi⟩,rfl⟩
  unfold mass
  rw [← he,Tree.extend_weight]
  rfl

omit [PartialOrder α] [PartialOrder β] in
theorem mass_sum (wt : α → ℕ) (cw : β → ℕ) (T : ℕ) (I : Finset α) (R : Finset β) :
    mass (combined wt cw) T (I.disjSum R) = mass wt T I + mass cw T R := by
  unfold mass
  rw [← weight_combined]
  apply congrArg (weight _)
  ext x
  rcases x with x | x <;>
    simp only [Tree.heavy,mem_inter,mem_filter,inl_mem_disjSum,inr_mem_disjSum,mem_univ,true_and] <;>
    rfl

omit [PartialOrder β] in
theorem mass_block (wt : α → ℕ) (cw : β → ℕ) (T u v : ℕ) (I : Finset α) (R : Finset β) :
    mass (inducedWeight (combined wt cw) (largeBlock α β u v)) T
      (Tree.restrict (largeBlock α β u v) (I.disjSum R)) =
      mass wt T (body α u v ∩ I) + mass cw T R := by
  rw [mass_project,← mass_sum]
  apply congrArg (mass _ _)
  ext x
  rcases x with x | x <;> simp [largeBlock]

def Contains (p : Side wt) (I : Finset α) := p.base ⊆ I ∧ I ⊆ p.base ∪ p.movers

variable {p : Side wt}

theorem Contains.fixed (hh : Contains p I) (hs : p.step ≤ T)
    {A : Finset α} (ha : A ⊆ p.movers) :
    mass wt T (p.base ∪ A) = mass wt T I := by
  apply congrArg (weight wt)
  ext x
  simp only [mem_inter,mem_union]
  apply and_congr_right
  intro hx
  have hn : x ∉ p.movers := fun h =>
    (mem_filter.mp hx).2.not_ge ((p.cube.equal _ h).le.trans hs)
  exact ⟨fun h => hh.1 (h.resolve_right fun h' => hn (ha h')),
    fun h => Or.inl ((mem_union.mp (hh.2 h)).resolve_right hn)⟩

theorem Contains.temporal (hh : Contains p I) (hs : p.step ≤ T)
    (hc : Fintype.card α ≤ q) (ht : t ≤ p.movers.card) (a j : ℕ) :
    a + mass wt T I + j ≤ Angle.point (p.display a) j t ∧
    Angle.point (p.display a) j t ≤ a + mass wt T I + j + q*T := by
  obtain ⟨A,ha,rfl⟩ := exists_subset_card_eq ht
  have hm := mass_range (cw := wt) (T := T) (p.base ∪ A) hc
  rw [hh.fixed hs ha,p.selected ha] at hm
  unfold Angle.point Side.display
  dsimp
  omega

end
end Erdos1183.Terminal.Giant
