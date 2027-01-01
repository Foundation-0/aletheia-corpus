import UniversalDet.SeedPull

/-! Five external tables suffice for the countable collapse. Their
entries belong to the ground, but the tables themselves may exceed
its height. -/
namespace UniversalDet.Seed
open ZFSet Iteration Limit
noncomputable section
variable {D E U V : Z} {π : Z → Z}

theorem inner_map (e : Map U V π) (hd : D ∈ U) (m : ModelsZF (π D)) : Map D (π D) π :=
  ⟨(e.zf hd m).trans,m.trans,e.count.mono (e.left _ hd),restriction e.elem e.left e.right hd,
    (e.zf hd m).omega_mem,e.fix⟩

theorem named_value (e : Map U V π) (hd : D ∈ U) {y : Z}
    (hy : y ∈ π D) (k : Named U π y) : Named D π y := by
  obtain ⟨x,hx,rfl⟩ := k
  exact ⟨x,(e.elem.mem hx hd).mpr hy,rfl⟩

theorem tables (m : ModelsZF E) (s : Supply E) :
    ∃ a : Set Z, a.Countable ∧ ∀ {U V D : Z} {π : Z → Z}, Map U V π →
      D ∈ U → π D = E → (∀ x ∈ a, Named U π x) → Supply D := by
  have ex (x : Z) (hx : x ∈ E) := s x.rank (m.rankOrdinal hx)
  choose! k high M N t j witness using ex
  let K := graphOn E (fun x => (k x).toZFSet)
  let T := graphOn E (fun x => (t x).toZFSet)
  let L := graphOn E M
  let H := graphOn E N
  let G := graphOn E (fun x => graphOn (M x) (j x))
  refine ⟨{K,T,L,H,G},((((Set.countable_singleton _).insert _).insert _).insert _).insert _,?_⟩
  intro U V D π e hd ep named
  subst E
  have r := inner_map e hd m
  intro b hb
  let x := π b.toZFSet
  have hx : x ∈ π D := r.elem.maps hb
  have hu := e.left _ hd hb
  have w := witness x hx
  have read {f : Z → Z} (h : graphOn (π D) f ∈ ({K,T,L,H,G} : Set Z)) (val : f x ∈ π D) :
      Named D π (f x) := named_value e hd val (e.graph (named _ h) hu hx)
  obtain ⟨z,hz,ez⟩ := read (f := fun y => (k y).toZFSet) (Or.inl rfl)
    (m.trans _ w.left w.critical.high)
  obtain ⟨d,hd,ed⟩ := pull_ordinal r hz ez
  subst z
  obtain ⟨z,hz,ez⟩ := read (f := fun y => (t y).toZFSet) (Or.inr (Or.inl rfl))
    (m.trans _ w.right w.high)
  obtain ⟨a,ha,ea⟩ := pull_ordinal r hz ez
  subst z
  obtain ⟨A,hA,eA⟩ := read (f := M) (Or.inr (Or.inr (Or.inl rfl))) w.left
  obtain ⟨B,hB,eB⟩ := read (f := N) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) w.right
  obtain ⟨Y,hY,eY⟩ := read (f := fun y => graphOn (M y) (j y))
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) w.graph
  have ll : b < d := (r.lt hb ‹d.toZFSet ∈ D›).mpr ((high x hx).trans_eq ed.symm)
  refine ⟨d,ll,A,B,a,pull (q := j x) r hA hB ‹d.toZFSet ∈ D› hz hY ?_ ?_⟩
  · rw [eA]; exact eY
  · rw [eA,eB,ed,ea]
    exact w

end
end UniversalDet.Seed
