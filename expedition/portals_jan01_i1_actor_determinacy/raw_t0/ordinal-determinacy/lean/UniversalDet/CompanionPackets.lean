import UniversalDet.CompanionForward

/-! A reduction on a trace can still be used on the full alphabet.
Its announced partial graphs are finite messages supported on that trace,
even when the history did not come from the trace. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X Y a b g F x : Z}

theorem finite_packet (d : ModelsZF D) (hx : x ∈ X) (ha : x ∈ a)
    (builds : Builds omegaZ ∅ X Y (packets D Y) a g) (hb : b ⊆ prod omegaZ (Y ∩ a))
    (fin : Collapse.finite b) : b ∈ packets D Y ∧ pair x b ∈ g := by
  obtain ⟨l,h⟩ := fin
  induction l generalizing b with
  | nil =>
    have e : b = ∅ := ZFSet.ext fun z => by simp [h]
    rw [e]
    exact ⟨(pass d Y).property,(builds _ hx ha).1⟩
  | cons q l ih =>
    let r := b.sep fun z => z ∈ l
    have eq (z) : z ∈ r ↔ z ∈ l :=
      mem_sep.trans (and_iff_right_of_imp fun e => (h _).mpr (List.mem_cons_of_mem _ e))
    obtain ⟨hr,t⟩ := ih (b := r) (fun _ k => hb (sep_subset k)) eq
    have k : q ∈ b := (h _).mpr List.mem_cons_self
    have e : insert q r = b := ZFSet.ext fun z => by
      rw [mem_insert_iff,eq,h,List.mem_cons]
    obtain ⟨i,hi,y,hq,rfl⟩ := mem_prod.mp (hb k)
    obtain ⟨u,hu,v,p⟩ := (builds _ hx ha).2 _ hr t _ hi _ (mem_inter.mp hq).1
      (mem_inter.mp hq).2
    rw [← e,(added_iff.mp v)]
    exact ⟨hu,p⟩

theorem announce_in (d : ModelsZF D) (hy : Y ∈ D) (u : Letter X) (hu : u.val ∈ a)
    (builds : Builds omegaZ ∅ X Y (packets D Y) a g) (f : MapsIn W (X ∩ a) (Y ∩ a) F)
    (l : List (Letter (prod X (packets D Y)))) : (announce d hy W F u l).val ∈ g := by
  refine (finite_packet d u.property hu builds ?_ (partial_finite _ _ _ _ _ _ _)).2
  intro q h
  obtain ⟨p,hp,v,hv,e,r⟩ := (mem_sep.mp h).2.2.1
  have k := (mem_sep.mp h).2.2.2 _ hp _ hv e r
  exact (mem_sep.mp (pair_mem_prod.mp (f.2.1 e)).2).2.1 k

theorem continuous_trace (f : MapsIn W (X ∩ a) (Y ∩ a) F)
    (c : ContinuousOnPlays (X ∩ a) (Y ∩ a) F) : ContinuousOnPlays X Y F := by
  intro x y e n
  obtain ⟨u,v⟩ := pair_mem_prod.mp (f.2.1 e)
  let p := inside_play (x := x) u
  let q := inside_play (x := y) v
  obtain ⟨k,h⟩ := c (narrow p) (narrow q) e n
  refine ⟨k,?_⟩
  intro x' y' e' same
  obtain ⟨u',v'⟩ := pair_mem_prod.mp (f.2.1 e')
  let p' := inside_play (x := x') u'
  let q' := inside_play (x := y') v'
  exact to_wide.mpr (h (narrow p') (narrow q') e' (fun i hi =>
    to_wide.mp (show widenPlay (narrow p) i = widenPlay (narrow p') i from same i hi)))

end
end UniversalDet.Companion
