import UniversalDet.MeasureMatrix

/-!
# Moving graphs on arbitrary alphabets

Push the recovered graph forward along a surjection and its image.
No section of the surjection and no wellordering of the alphabet is used.
-/
namespace UniversalDet.Measure
noncomputable section
open ZFSet Search.Code Iteration
variable {J M N C Y V A Z' R T X : Z} {q : Z → Z} {E : Z → Prop}

def forward (Y Z' C X V T R : Z) :=
  filterPairs (prod Y Z') fun y z => ∃ a ∈ C, pair a y ∈ V ∧
    ∃ b ∈ X, pair a b ∈ R ∧ pair b z ∈ T

theorem forward_mem (m : ModelsZF J) (hy : Y ∈ J) (hz : Z' ∈ J) (hc : C ∈ J)
    (hx : X ∈ J) (hv : V ∈ J) (ht : T ∈ J) (hr : R ∈ J) : forward Y Z' C X V T R ∈ J := by
  let k := fun j : Fin 5 => some (some (some j))
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 5))) → Z) =>
      ∃ a ∈ v (k 0), pair a (v (some none)) ∈ v (k 1) ∧
        ∃ b ∈ v (k 2), pair a b ∈ v (k 3) ∧ pair b (v none) ∈ v (k 4)) := by firstOrder
  obtain ⟨φ,hφ⟩ := p
  have inM : InModel J ![C,V,X,R,T] := by
    intro j; fin_cases j; exact hc; exact hv; exact hx; exact hr; exact ht
  have d := m.product hy hz
  apply m.filter d _ _ inM φ
  intro x a i b j c
  exact hφ _ m.trans _ (bindVar i (bindVar x (bindVar j ![C,V,X,R,T])))
    (((inM.cons (m.trans _ d c)).cons a).cons b)

theorem forward_eq (e : Elementary E M N q) (m : M.IsTransitive) (n : N.IsTransitive)
    (hc : C ∈ M) (hy : Y ∈ M) (hv : V ∈ M) (v : Onto C Y V) :
    forward Y (q Y) C (q C) V (q V) (graphOn C q) = graphOn Y q := by
  have p : Expressible (fun _ (a : Fin 3 → Z) => IsFunc (a 0) (a 1) (a 2)) := by firstOrder
  have f : IsFunc (q C) (q Y) (q V) :=
    (p.transfer e m n ![C,Y,V] (by intro i; fin_cases i; exact hc; exact hy; exact hv)).mp v.1
  have maps (a y : Z) (ha : a ∈ C) (h : y ∈ Y) (link : pair a y ∈ V) :
      pair (q a) (q y) ∈ q V := by
    have l := m _ hv link
    have t := (e.mem l hv).mp link
    rwa [e.ordered m n (m _ hc ha) (m _ hy h) l] at t
  ext t
  constructor
  · intro h
    unfold forward filterPairs at h
    obtain ⟨b,y,z,rfl,a,ha,link,w,_,hw,r⟩ := mem_sep.mp h
    obtain rfl := (pair_graphOn.mp hw).2
    have yY := (pair_mem_prod.mp b).1
    exact pair_graphOn.mpr ⟨yY,isFunc_unique f r (maps a y ha yY link)⟩
  · intro g
    obtain ⟨y,h,rfl⟩ := mem_graphOn.mp g
    obtain ⟨a,ha,link⟩ := v.2 _ h
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,(e.mem (m _ hy h) hy).mp h⟩,
      a,ha,link,_,(e.mem (m _ hc ha) hc).mp ha,pair_graphOn.mpr ⟨ha,rfl⟩,
      maps a y ha h link⟩

theorem preimage (e : Elementary E M N q) (m : M.IsTransitive)
    (n : ModelsZF J) (hy : Y ∈ M) (ha : A ∈ M) (inc : A ⊆ Y)
    (yJ : Y ∈ J) (aJ : q A ∈ J) (g : graphOn Y q ∈ J) : A ∈ J := by
  have h : A = Y.sep (fun y => ∃ z ∈ q A, pair y z ∈ graphOn Y q) := by
    ext y
    rw [mem_sep]
    constructor
    · exact fun a => ⟨inc a,_,(e.mem (m _ ha a) ha).mp a,pair_graphOn.mpr ⟨inc a,rfl⟩⟩
    · rintro ⟨b,z,hz,w⟩
      exact (e.mem (m _ hy b) ha).mpr ((pair_graphOn.mp w).2 ▸ hz)
  rw [h]
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ z ∈ v (some 0), pair (v none) z ∈ v (some 1)) := by firstOrder
  exact p.sep n yJ ![q A,graphOn Y q] (by intro i; fin_cases i; exact aJ; exact g)

end
end UniversalDet.Measure
