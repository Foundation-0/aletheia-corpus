import Comparison.Reduction

/-! Uniform normal measures on an ordinal. The diagonal property is
tested with internal indexed families. A family of subsets of the
varying initial segments agrees almost everywhere with cuts of one
internal subset. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


def ordDiagonal (I V F : Z) :=
  I.sep fun i => ∀ x ∈ i, ∃ A ∈ V, pair x A ∈ F ∧ i ∈ A

structure OrdNormal (D I V : Z) : Prop extends IsMeasure D I V where
  tails : ∀ x ∈ I, I.sep (fun i => x ∈ i) ∈ V
  diagonal : ∀ F ∈ D, IsFunc I V F → ordDiagonal I V F ∈ V

def collapsed (I R V : Z) := I.sep (fun x => fiber I R x ∈ V)

theorem collapsed_mem (m : ModelsZF D) (hi : I ∈ D) (hr : R ∈ D) (v : IsMeasure D I V) :
    collapsed I R V ∈ powers D I := by
  have p : Expressible (fun _ (t : Option (Fin 3) → Z) =>
    ∃ A ∈ t (some 0), ∀ i ∈ t (some 1), i ∈ A ↔ pair i (t none) ∈ t (some 2)) := by firstOrder
  have eq : collapsed I R V = I.sep (fun x => ∃ A ∈ V, ∀ i ∈ I, i ∈ A ↔ pair i x ∈ R) := by
    ext x
    rw [collapsed,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · exact fun k => ⟨_,k,fun _ h => mem_sep.trans (and_iff_right h)⟩
    · rintro ⟨A,h,e⟩
      have t : A = fiber I R x := by
        ext i
        rw [fiber,mem_sep]
        exact ⟨fun l => ⟨(v.parts h).2 l,(e _ ((v.parts h).2 l)).mp l⟩,fun l => (e _ l.1).mpr l.2⟩
      exact t ▸ h
  rw [eq]
  exact mem_powers.mpr ⟨p.sep m hi ![V,I,R] (by intro i; fin_cases i; exact v.internal; exact hi; exact hr),
    sep_subset⟩

theorem OrdNormal.predict (v : OrdNormal D I V) (m : ModelsZF D) (hi : I ∈ D) (o : I.IsOrdinal)
    (hr : R ∈ D) : ∃ A ∈ powers D I, ∃ S ∈ V, ∀ i ∈ S, ∀ x ∈ i, (pair i x ∈ R ↔ x ∈ A) := by
  let A := collapsed I R V
  have h := collapsed_mem m hi hr v.toIsMeasure
  let G := fun x => I.sep fun i => pair i x ∈ R ↔ x ∈ A
  have good (x : Z) (hx : x ∈ I) : G x ∈ V := by
    by_cases e : x ∈ A
    · have eq : G x = fiber I R x := by ext i; simp [G,fiber,e]
      exact eq.symm ▸ (mem_sep.mp e).2
    · have eq : G x = I \ fiber I R x := by
        ext i
        unfold G
        rw [mem_sep,mem_sdiff,fiber,mem_sep]
        tauto
      have t := v.decides _ (show fiber I R x ∈ powers D I from
        mem_powers.mpr ⟨fiber_in m hi hr (m.trans _ hi hx),sep_subset⟩)
      exact eq.symm ▸ t.resolve_left (fun k => e (mem_sep.mpr ⟨hx,k⟩))
  have c : Definable (α := Fin 2) (fun _ t x i => pair i x ∈ t 0 ↔ x ∈ t 1) := by
    intro β g x i; firstOrder
  obtain ⟨F,hf,fn,a⟩ := section_graph m hi hi (@c) (v := ![R,A])
    (by intro i; fin_cases i; exact hr; exact (mem_powers.mp h).1)
  have f : IsFunc I V F := by
    refine ⟨?_,fn.2⟩
    intro z hz
    obtain ⟨x,hx,Y,_,rfl⟩ := mem_prod.mp (fn.1 hz)
    have eq : Y = G x := (fn.2 _ hx).unique hz (a x hx)
    exact pair_mem_prod.mpr ⟨hx,eq.symm ▸ good x hx⟩
  refine ⟨A,h,_,v.diagonal _ hf f,?_⟩
  intro i ei x ex
  obtain ⟨l,k⟩ := mem_sep.mp ei
  obtain ⟨Y,_,p,q⟩ := k x ex
  have eq : Y = G x := (fn.2 _ (o.mem_trans ex l)).unique p (a _ (o.mem_trans ex l))
  rw [eq] at q
  exact (mem_sep.mp q).2

theorem OrdNormal.separate (v : OrdNormal D I V) (ha : A ⊆ I) (hb : B ⊆ I) (hs : s ∈ V)
    (e : ∀ i ∈ s, A ∩ i = B ∩ i) : A = B := by
  ext x
  by_cases h : x ∈ I
  · obtain ⟨i,_,f,g⟩ := v.toIsMeasure.somewhere hs (v.tails x h)
    have a := (mem_sep.mp g).2
    exact (mem_inter.trans (and_iff_left a)).symm.trans
      ((show x ∈ A ∩ i ↔ x ∈ B ∩ i by rw [e i f]).trans (mem_inter.trans (and_iff_left a)))
  exact iff_of_false (fun l => h (ha l)) (fun l => h (hb l))

end
end UniversalDet.TA
