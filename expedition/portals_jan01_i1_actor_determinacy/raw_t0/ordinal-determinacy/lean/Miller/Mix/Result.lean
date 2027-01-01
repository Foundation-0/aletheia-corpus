import Miller.Basic

/-! Mixing a given family of raw names needs no choice. First restrict
every entry to common strengthenings of its condition and the indexing
antichain member. Predensity then supplies a member for every generic
through the original condition, even for a preorder. -/
namespace UniversalDet.Miller.Mix
noncomputable section
open ZFSet Forcing Iteration Search.Code
variable {M P R p g A F T : Z}

theorem meets (m : ModelsZF M) (b : Base M P R) (hp : p ∈ P) (ha : A ∈ M)
    (sub : A ⊆ P) (pre : Predense P R p A) (gen : Generic M P R g) (h : p ∈ g) :
    ∃ a ∈ A, a ∈ g := by
  let D := P.sep fun r => relates R r p ∧ ∃ a ∈ A, relates R r a
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      relates (v (some 0)) (v none) (v (some 1)) ∧
        ∃ a ∈ v (some 2), relates (v (some 0)) (v none) a) := by
    unfold relates
    firstOrder
  have hd : D ∈ M := code.sep m b.order.conditions ![R,p,A] (by
    intro i; fin_cases i; exact b.order.order; exact b.point hp; exact ha)
  have dense : ∀ q ∈ P, relates R q p → ∃ r ∈ D, relates R r q := by
    intro q hq le
    obtain ⟨a,x,r,k,t⟩ := pre q hq le
    exact ⟨r,mem_sep.mpr ⟨b.left k,b.chain k le,a,x,t⟩,k⟩
  obtain ⟨r,k,t⟩ := b.below gen hd h dense
  obtain ⟨a,x,l⟩ := (mem_sep.mp t).2.2
  exact ⟨a,x,gen.upward r k a (sub x) l⟩

/-- A single mixed name works at every member of the antichain, with
no requirement that their names have any special syntactic form. -/
theorem combine (m : ModelsZF M) (b : Base M P R) (ha : A ∈ M) (sub : A ⊆ P)
    (anti : Antichain R A) (hf : F ∈ M) (fn : IsFunc A T F) :
    ∃ t ∈ M, ∀ g, Generic M P R g → ∀ a ∈ A, a ∈ g →
      ∀ y, pair a y ∈ F → val g t = val g y := by
  let Y := Forcing.coords F
  let U := Forcing.coords (⋃₀ Y)
  have hy : Y ∈ M := coords_mem m hf
  have hu : U ∈ M := coords_mem m (m.union _ hy)
  let test := fun (_ : Z) (v : Fin 5 → Z) u r =>
    ∃ a ∈ v 0, ∃ y ∈ v 1, pair a y ∈ v 2 ∧ ∃ q ∈ v 3,
      pair u q ∈ y ∧ relates (v 4) r a ∧ relates (v 4) r q
  have code : Definable test := by
    intro α f x z
    unfold test relates
    firstOrder
  have env : InModel M ![A,Y,F,P,R] := by
    intro i; fin_cases i
    exact ha
    exact hy
    exact hf
    exact b.order.conditions
    exact b.order.order
  refine ⟨_,TA.internal_pairs m (m.product hu b.order.conditions) (@code) env,?_⟩
  intro g gen a x k y f
  ext z
  rw [mem_val,mem_val]
  constructor
  · rintro ⟨u,r,h,e,rfl⟩
    obtain ⟨a',x',y',_,f',q,j,c,l,s⟩ := (pair_filterPairs.mp e).2
    have h' := gen.upward r h a' (sub x') l
    obtain ⟨w,_,i,t⟩ := gen.directed _ h' _ k
    obtain rfl := anti a' x' a x ⟨w,i,t⟩
    obtain rfl := (fn.2 _ x).unique f' f
    exact ⟨u,q,gen.upward r h q j s,c,rfl⟩
  rintro ⟨u,q,h,c,rfl⟩
  obtain ⟨r,h',l,s⟩ := gen.directed _ k _ h
  have d : y ∈ Y := (Forcing.components f).2
  have e : u ∈ U := (Forcing.components (mem_sUnion_of_mem c d)).1
  exact ⟨u,r,h',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,gen.cond r h'⟩,
    a,x,y,d,f,q,gen.cond q h,c,l,s⟩,rfl⟩

theorem mix (m : ModelsZF M) (b : Base M P R) (hp : p ∈ P) (ha : A ∈ M)
    (sub : A ⊆ P) (anti : Antichain R A) (pre : Predense P R p A)
    (hf : F ∈ M) (fn : IsFunc A M F) :
    ∃ t ∈ M, ∀ g, Generic M P R g → p ∈ g →
      ∃ a ∈ A, a ∈ g ∧ ∀ y, pair a y ∈ F → val g t = val g y := by
  obtain ⟨t,ht,eq⟩ := combine m b ha sub anti hf fn
  refine ⟨t,ht,?_⟩
  intro g gen h
  obtain ⟨a,x,k⟩ := meets m b hp ha sub pre gen h
  exact ⟨a,x,k,eq g gen a x k⟩

end
end UniversalDet.Miller.Mix
