import Foundations.LiftSeeds

/-! Club membership at any elementary image seed for which the two
required pointwise images are available in the target. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

theorem map_subset (m : ModelsZF M) (j : Image M) (hx : X ∈ M) (hy : Y ∈ M) (sub : X ⊆ Y) :
    j.map X ⊆ j.map Y := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
  exact fun _ h => (c.transfer j.elem m.trans j.trans ![X,Y] (by
    intro i; fin_cases i; exact hx; exact hy)).mp (fun _ t => sub t) _ h

variable {C : Z}

theorem club_image (m : ModelsZF M) (j : Image M) (n : ModelsZF j.target)
    (hx : X ∈ M) (c : ClosedUnbounded M X C) : ClosedUnbounded j.target (j.map X) (j.map C) := by
  have w := ((ClubCode.club_code (0 : Fin 3) 1 2).transfer j.elem m.trans n.trans
    ![omegaZ,X,C] (by intro i; fin_cases i; exact m.omega_mem; exact hx; exact c.member)).mp
      ((ClubCode.club m hx c.member).mpr c)
  change ClubCode.Club j.target (j.map omegaZ) (j.map X) (j.map C) at w
  rw [j.omega] at w
  exact (ClubCode.club n (j.elem.maps hx) (j.elem.maps c.member)).mp w

theorem club_point (m : ModelsZF M) (j : Image M) (n : ModelsZFC j.target)
    (hx : X ∈ M) (c : ClosedUnbounded M X C)
    (hc : imageSupport j.map (CountableIn M X) ∈ j.target)
    (hy : imageSupport j.map X ∈ CountableIn j.target (j.map X)) :
    imageSupport j.map X ∈ j.map C := by
  let T := imageSupport j.map C
  let Y := imageSupport j.map X
  change Y ∈ j.map C
  have ht : T ∈ j.target := by
    rw [show T = _ from seed_part m j c.member (countable_in m hx) c.domain]
    exact n.1.intersection hc (j.elem.maps c.member)
  have y := (countable_parts hy).1
  have e : ∅ ∈ CountableIn M X := mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ l => (notMem_empty _ l).elim),m.empty⟩,
      .inl (fun ⟨_,l,_⟩ => notMem_empty _ l)⟩
  obtain ⟨a,ha,_⟩ := c.cofinal _ e
  have tn : T.Nonempty := ⟨_,mem_range.mpr ⟨⟨a,ha⟩,rfl⟩⟩
  have inc : ∀ z ∈ T, z ⊆ Y := by
    intro z hz
    obtain ⟨u,rfl⟩ := mem_range.mp hz
    have d := c.domain u.property
    rw [countable_image m j d]
    intro v hv
    obtain ⟨w,rfl⟩ := mem_range.mp hv
    exact mem_range.mpr ⟨⟨_,(countable_parts d).2 w.property⟩,rfl⟩
  have sub : T ⊆ j.map C := seed_in m j c.member
  by_cases ne : Y.Nonempty
  · let O := (prod T Y).sep fun z => ∃ r ∈ T, ∃ x ∈ Y, z = pair r x ∧ x ∈ r
    have ho : O ∈ j.target := by
      have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
          ∃ r ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair r x ∧ x ∈ r) := by firstOrder
      exact code.sep n.1 (n.1.product ht y) ![T,Y] (by intro i; fin_cases i; exact ht; exact y)
    have add : ∀ r ∈ T, ∀ x ∈ Y, ∃ t ∈ T, relates (refinement T) t r ∧ pair t x ∈ O := by
      intro r hr x h
      obtain ⟨u,rfl⟩ := mem_range.mp hr
      obtain ⟨v,rfl⟩ := mem_range.mp h
      obtain ⟨b,hb,i⟩ := c.cofinal _ (adjoin_countable m hx (c.domain u.property) v.property)
      have t : j.map b ∈ T := mem_range.mpr ⟨⟨b,hb⟩,rfl⟩
      have le := map_subset m j (m.trans _ c.member u.property) (m.trans _ c.member hb)
        (fun _ k => i (mem_insert_of_mem _ k))
      refine ⟨_,t,(refines t hr).mpr le,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨t,h⟩,_,t,_,h,rfl,?_⟩⟩
      exact (j.elem.mem (m.trans _ hx v.property) (m.trans _ c.member hb)).mp (i (mem_insert _ _))
    obtain ⟨f,hf,step,all⟩ := cover_countable (refinement_base n.1 ht) (dc_zfc n) ho hy ne tn add
    have cc := (club_image m j n.1 hx c).closed (fun i => (f i).val) hf
      (fun i => sub (f i).property) (fun i => (refines (f (i+1)).property (f i).property).mp (step i))
    have eq : Y = ⋃₀ (ZFSet.range fun i => (f i).val) := by
      ext x
      rw [mem_sUnion]
      constructor
      · intro h
        obtain ⟨i,k⟩ := all _ h
        obtain ⟨_,_,_,_,l,t⟩ := (mem_sep.mp k).2
        obtain ⟨rfl,rfl⟩ := pair_inj.mp l
        exact ⟨_,mem_range.mpr ⟨i,rfl⟩,t⟩
      rintro ⟨z,hz,k⟩
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact inc _ (f i).property k
    exact eq ▸ cc
  obtain ⟨z,hz⟩ := tn
  have eq : Y = z := ZFSet.ext fun _ => ⟨fun k => (ne ⟨_,k⟩).elim,fun k => inc _ hz k⟩
  exact eq ▸ sub hz

end
end UniversalDet.Foundations.Persist
