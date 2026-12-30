module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableEndomorphisms.Rank
public import AbcConjecture.Foundations.HadamardValuedLattices.Cells

@[expose] public section

open MeasureTheory
noncomputable section
namespace AbcFoundations.DefinableEnd
universe u
open PP PP.Sub FiniteLengthSystem

variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : CellAlg Ω (M.Sub Unit))

theorem exists_idem_cell : ∃ e : Set Ω → M.toPP.defEnd, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => exists_idem_of_isCompl (C.isCompl_cell hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem ext_cells {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toPP.defEnd}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ :=
    fun G hG s t x hx => mem_comapEnd.2 (mem_bot.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have half : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ comapEnd (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.cell_union _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← mapEnd_top_eq_bot, ← le_bot_iff, gc_mapEnd, ← (C.isCompl_cell hE).sup_eq_top]
  exact sup_le (half E hE (.inl subset_rfl)) (half _ hE.compl (.inr subset_rfl))

section Idem
variable {C} {e : Set Ω → M.toPP.defEnd} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.mapEnd (e E) ⊤ = C.cell E ∧ Sub.mapEnd (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem idem_on (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  apply_of_mem_image (he E hE).1 ((he E hE).2.1.ge (C.cell_mono hG hE h.eventuallyLE hx)) ()

theorem idem_off (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  apply_eq_zero_of_mem_image (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_mono hG hE.compl h.eventuallyLE hx)) ()

theorem idem_univ : e Set.univ = 1 :=
  ext_cells C .univ .univ fun G hG _ _ _ hx => idem_on he .univ hG hx G.subset_univ

theorem idem_inter (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine ext_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [idem_on he hF hG hx t]
    obtain s | s := s
    · rw [idem_on he hE hG hx s, idem_on he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [idem_off he hE hG hx s,
        idem_off he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [idem_off he hF hG hx t, map_zero,
      idem_off he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem idem_union (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine ext_cells C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [idem_on he hE hG hx s, idem_off he hF hG hx (s.trans h.subset_compl_right), add_zero,
      idem_on he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [idem_off he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [idem_on he hF hG hx t, idem_on he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [idem_off he hF hG hx t, idem_off he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem keepsSub_iff_idem (S : M.Sub Unit) : C.KeepsSub S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [mapEnd_le_iff (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end Idem

end AbcFoundations.DefinableEnd
