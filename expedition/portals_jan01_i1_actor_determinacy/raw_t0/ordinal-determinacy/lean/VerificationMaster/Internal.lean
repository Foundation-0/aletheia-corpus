import VerificationMaster.Seed

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


variable {L P : Z} {j : Z → Z} 
theorem preimage (m : ModelsZF M) (d : D.IsTransitive) (t : X.IsTransitive)
    (e : Elementary (fun _ => False) D X j) (g : graphOn D j ∈ M)
    (dm : D ∈ M) (f : Full M D) (xm : X ∈ M) (l : L ∈ D) (i : I ∈ D)
    (p : P ∈ D) (r : j P = powers M (j I)) :
    ∃ U ∈ D, Derived M I U j (im L j) ∧ im L j ∈ M := by
  have ll := m.trans _ dm l
  have a := reflect_pow m xm dm e d t f i p r
  let F := graphOn D j
  let S := im L j
  have l' : S = im L (ev F) := by
    ext x
    rw [im_iff,im_iff]
    exact exists_congr fun y => and_congr_right fun h => by rw [show ev F y = j y from ev_graph (d _ l h)]
  have hs : S ∈ M := l'.symm ▸ im_mem m ll (by unfold F; model)
  let U := P.sep fun x => S ∈ ev F x
  have u : U ∈ M := Rel.sep m (m.trans _ dm p) (by unfold F; model)
  refine ⟨_,f _ p (mem_powers.mpr ⟨u,show U ⊆ P from sep_subset⟩),?_,hs⟩
  intro A
  rw [←a,mem_sep]
  apply and_congr_right
  intro h
  rw [show ev F A = j A from ev_graph (d _ p h)]

theorem seed_mem (m : ModelsZF M) (d : D.IsTransitive)
    (e : Elementary (fun _ => False) D X j) (g : graphOn D j ∈ M)
    (dm : D ∈ M) (l : L ∈ D) (b : im L j ∈ M) :
    im L j ⊆ j L ∧ Sieve.embeds (Sieve.inside M) (im L j) L := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,k,rfl⟩ := im_iff.mp hx
    exact (e.mem (d _ l k) l).mp k
  have a := m.trans _ dm l
  have k := m.restrictGraph g a (fun _ h => d _ l h)
  have y : IsFunc L (im L j) (graphOn L j) := graph_fn fun _ h => im_iff.mpr ⟨_,h,rfl⟩
  have p : Onto L (im L j) (graphOn L j) := by
    refine ⟨y,?_⟩
    intro x hx
    obtain ⟨z,h,rfl⟩ := im_iff.mp hx
    exact ⟨_,h,pair_graphOn.mpr ⟨h,rfl⟩⟩
  have q : Bounds.Injects L (im L j) (graphOn L j) := by
    refine ⟨(UniversalDet.isFunc_iff.mp y).2.2,?_⟩
    intro x hx z hz w _ r s
    have v : InModel D ![x,z] := by intro i; fin_cases i; exact d _ l hx; exact d _ l hz
    exact (e.2 2 (.eq 0 1) _ v).mpr ((pair_graphOn.mp r).2.symm.trans (pair_graphOn.mp s).2)
  obtain ⟨f,h,r,_⟩ := invert m a b k p q
  exact ⟨f,h,r⟩

theorem exists_index (m : ModelsZF M) (k : δ.toZFSet ∈ M) (l : L ∈ M) :
    ∃ I ∈ M, ∀ x, x ∈ I ↔ x ∈ M ∧ x ⊆ L ∧ Fits M δ.toZFSet x := by
  let B := powers M L
  have q : B ∈ M := m.power _ l
  have p : Expressible (fun V (v : Option (Fin 1) → Z) =>
      ∃ b ∈ v (some 0), ∃ f ∈ V, IsFunc (v none) b f ∧
      ∀ x ∈ v none, ∀ y ∈ v none, ∀ z ∈ b, pair x z ∈ f → pair y z ∈ f → x = y) := by firstOrder
  refine ⟨_,p.sep m q (fun _ => δ.toZFSet) (fun _ => k),?_⟩
  intro x
  rw [mem_sep,mem_powers]
  constructor
  · rintro ⟨⟨a,r⟩,b,h,f,v,c,u⟩
    refine ⟨a,r,b,h,f,maps_iff.mpr ⟨v,c⟩,?_⟩
    intro i j z p q
    have e := pair_mem_prod.mp (c.1 (at_iff.mp p))
    have s := pair_mem_prod.mp (c.1 (at_iff.mp q))
    exact u _ e.1 _ s.1 _ e.2 (at_iff.mp p) (at_iff.mp q)
  rintro ⟨a,r,b,h,f,v,u⟩
  obtain ⟨s,t⟩ := maps_iff.mp v
  exact ⟨⟨a,r⟩,b,h,f,s,t,fun _ _ _ _ _ _ e p => u _ _ _ (at_iff.mpr e) (at_iff.mpr p)⟩

end
end VerificationMaster.SC
