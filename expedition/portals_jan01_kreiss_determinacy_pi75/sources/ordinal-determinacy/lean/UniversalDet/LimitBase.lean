import UniversalDet.LimitStage
import UniversalDet.Alternation

/-!
# The initial stage at an inaccessible cardinal

Ambient regularity bounds the images of small domains, including images
of relations picked externally. The same bound gives countable closure
and internal choice functions.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Cardinal
open scoped Cardinal
variable {Ω : Cardinal.{0}} (hΩ : Ω.IsInaccessible) {X : Z}
include hΩ

theorem base_omega : omegaZ ∈ vonNeumann Ω.ord := by
  rw [omegaZ, mem_vonNeumann, Ordinal.rank_toZFSet, ← Cardinal.ord_aleph0, ord_lt_ord]
  exact hΩ.aleph0_lt

omit hΩ in
theorem base_ord (i : Ord) (hi : i < Ω.ord) : i.toZFSet ∈ vonNeumann Ω.ord :=
  mem_vonNeumann.mpr ((Ordinal.rank_toZFSet i).trans_lt hi)

theorem base_small (hx : X ∈ vonNeumann Ω.ord) : #X < Cardinal.lift.{1} Ω := by
  have h := rank_small hΩ (mem_vonNeumann.mp hx)
  rw [cardinalMk_coe_sort] at h ⊢
  exact (Cardinal.lift_le.mpr (ZFSet.card_mono (subset_vonNeumann.mpr le_rfl))).trans_lt h

theorem base_range (hx : X ∈ vonNeumann Ω.ord) (f : X → Z)
    (hf : ∀ x, f x ∈ vonNeumann Ω.ord) : ZFSet.range f ∈ vonNeumann Ω.ord := by
  rw [mem_vonNeumann, rank_range]
  exact sup_small hΩ (base_small hΩ hx) (f := fun x => (f x).rank)
    (fun x => mem_vonNeumann.mp (hf x))

theorem base_replacement (hx : X ∈ vonNeumann Ω.ord)
    {R : Z → Z → Prop} (h : ∀ x ∈ X, ∃! y, y ∈ vonNeumann Ω.ord ∧ R x y) :
    ∃ Y ∈ vonNeumann Ω.ord,
      ∀ y, y ∈ Y ↔ y ∈ vonNeumann Ω.ord ∧ ∃ x ∈ X, R x y := by
  let f (x : X) := (h _ x.property).choose
  have spec (x : X) : f x ∈ vonNeumann Ω.ord ∧ R x.val (f x) := (h _ x.property).choose_spec.1
  refine ⟨_, base_range hΩ hx f (fun x => (spec x).1),?_⟩
  intro y
  rw [mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(spec x).1,x.val,x.property,(spec x).2⟩
  · rintro ⟨hy,x,hx',r⟩
    exact ⟨⟨x,hx'⟩,(h x hx').unique (spec ⟨x,hx'⟩) ⟨hy,r⟩⟩

theorem base_zf : ModelsZF (vonNeumann Ω.ord) := by
  have lim := isSuccLimit_ord hΩ.aleph0_lt.le
  constructor
  · exact isTransitive_vonNeumann _
  · rw [mem_vonNeumann,rank_empty]
    exact lim.pos
  · intro x hx y hy
    rw [mem_vonNeumann,rank_pair]
    exact max_lt (lim.succ_lt (mem_vonNeumann.mp hx)) (lim.succ_lt (mem_vonNeumann.mp hy))
  · intro x hx
    exact mem_vonNeumann.mpr ((rank_sUnion_le x).trans_lt (mem_vonNeumann.mp hx))
  · intro x hx
    apply mem_vonNeumann_of_subset (fun _ h => (mem_inter.mp h).1)
    rw [mem_vonNeumann,rank_powerset]
    exact lim.succ_lt (mem_vonNeumann.mp hx)
  · rw [← omegaZ_eq]
    exact base_omega hΩ
  · intro _ _ _ _ _ hx
    exact mem_vonNeumann_of_subset sep_subset hx
  · intro _ p v _ _ hx h
    exact base_replacement hΩ hx (R := fun x y =>
      Holds (vonNeumann Ω.ord) p (bindVar y (bindVar x v))) h

theorem base_closed : Closed (vonNeumann Ω.ord) := by
  intro f hf
  rw [seqZ, mem_vonNeumann, rank_range]
  apply countable_sup_small hΩ (f := fun n => (pair (natZ n) (f n)).rank)
  intro n
  have hn := (base_zf hΩ).trans _ (base_omega hΩ) (natZ_in_omega n)
  exact mem_vonNeumann.mp ((base_zf hΩ).ordered hn (hf n))

theorem base_stage : Stage Ω (vonNeumann Ω.ord) :=
  ⟨base_zf hΩ,fun _ h => h,base_ord,base_closed hΩ⟩

theorem base_choice : ChoiceIn (vonNeumann Ω.ord) := by
  intro X hx h
  let f (x : X) := (h _ x.property).choose
  have mem (x : X) : f x ∈ x.val := (h _ x.property).choose_spec
  let g (x : X) := pair x.val (f x)
  have hg (x : X) : g x ∈ vonNeumann Ω.ord := by
    have h' := (base_zf hΩ).trans _ hx x.property
    exact (base_zf hΩ).ordered h' ((base_zf hΩ).trans _ h' (mem x))
  have spec (x : X) (y : Z) : pair x.val y ∈ ZFSet.range g ↔ y = f x := by
    rw [mem_range]
    constructor
    · rintro ⟨z,e⟩
      obtain ⟨a,b⟩ := pair_inj.mp e
      have ez : z = x := Subtype.ext a
      exact b.symm.trans (congrArg f ez)
    · exact fun e => ⟨x,congrArg (pair x.val) e.symm⟩
  refine ⟨_,base_range hΩ hx g hg,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,rfl⟩ := mem_range.mp hp
    exact pair_mem_prod.mpr ⟨x.property,mem_sUnion.mpr ⟨x.val,x.property,mem x⟩⟩
  · intro x h'
    exact ⟨_,(spec ⟨x,h'⟩ _).mpr rfl,fun y => (spec ⟨x,h'⟩ y).mp⟩
  · intro x h' y hp
    rw [(spec ⟨x,h'⟩ y).mp hp]
    exact mem ⟨x,h'⟩

theorem base_zfc : ModelsZFC (vonNeumann Ω.ord) := ⟨base_zf hΩ,base_choice hΩ⟩

end
end UniversalDet.Limit
