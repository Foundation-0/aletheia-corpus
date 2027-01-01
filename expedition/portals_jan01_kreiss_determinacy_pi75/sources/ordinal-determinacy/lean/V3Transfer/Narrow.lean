import V3Transfer.Bounds
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

theorem rel_pairs (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M) {f : Z → Z → Prop}
    (h : Pred₂ M f) : filterPairs (prod X Y) f ∈ M := by
  have t : filterPairs (prod X Y) f =
      (prod X Y).sep (fun z => ∃ x ∈ M, ∃ y ∈ M, z = pair x y ∧ f x y) := by
    ext z
    rw [filterPairs,mem_sep,mem_sep]
    apply and_congr_right
    intro k
    exact ⟨by rintro ⟨x,y,rfl,u⟩; exact ⟨_,m.trans _ a (pair_mem_prod.mp k).1,
      _,m.trans _ b (pair_mem_prod.mp k).2,rfl,u⟩,fun ⟨_,_,_,_,e,q⟩ => ⟨_,_,e,q⟩⟩
  rw [t]
  apply Rel.sep m (m.product a b)
  apply Rel.ex
  apply Rel.ex
  exact Rel.conj (by model) h.use

theorem choose (m : ModelsZFC M) (a : X ∈ M) (b : Y ∈ M) {f : Z → Z → Prop}
    (h : Pred₂ M f) (ex : ∀ i ∈ X, ∃ y ∈ Y, f i y) :
    ∃ F ∈ M, IsFunc X Y F ∧ ∀ i y, pair i y ∈ F → f i y := by
  have t (i) (k : i ∈ X) : ∃ y ∈ Y, pair i y ∈ filterPairs (prod X Y) f := by
    obtain ⟨y,r,u⟩ := ex i k
    exact ⟨_,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,r⟩,u⟩⟩
  obtain ⟨F,v,g,q⟩ := Omega.select m a b (rel_pairs m.1 a b h) t
  exact ⟨_,v,g,fun _ _ l => (pair_filterPairs.mp (q l)).2⟩

theorem intersect_short (m : ModelsZF M) (_k : Λ ∈ M) (u : OrdNormal M Λ U)
    (z : Short M κ X) (s : X ⊆ U) : ∃ T ∈ U, ∀ A ∈ X, T ⊆ A := by
  obtain ⟨α,l,F,f,j,w⟩ := z
  obtain ⟨T,v,t⟩ := u.complete_below m (isOrdinal_toZFSet _) _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) _ f (Companion.widen s j)
  refine ⟨_,v,?_⟩
  intro A h
  obtain ⟨i,b,a⟩ := w _ h
  exact t _ b _ a

/-- Constant Boolean rows indexed by any internally short set. -/
theorem flat_short (m : ModelsZF M) (b : Omega.Big M κ) (v : OrdNormal M Λ U)
    (x : X ∈ M) (a : Short M κ X) (r : R ∈ M) :
    ∃ S ∈ U, ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ X, (pair i z ∈ R ↔ pair j z ∈ R) := by
  obtain ⟨α,t,F,f,g,c⟩ := a
  let Q := filterPairs (prod Λ α.toZFSet) (fun i j => ∃ z ∈ X, pair j z ∈ F ∧ pair i z ∈ R)
  have q : Q ∈ M := rel_pairs m b.card.1 (b.low m t) (by unfold Pred₂; zf)
  obtain ⟨S,h,p⟩ := flat m b v t q
  have s := (v.toIsMeasure.parts h).2
  refine ⟨S,h,?_⟩
  intro i l j u z w
  obtain ⟨y,e,d⟩ := c z w
  have eq (n) (k : n ∈ S) : pair n y ∈ Q ↔ pair n z ∈ R := by
    refine ⟨?_,fun y' => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨s k,e⟩,_,w,d,y'⟩⟩
    intro b
    obtain ⟨_,_,_,m,t⟩ := pair_filterPairs.mp b
    exact isFunc_unique g m d ▸ t
  exact (eq _ l).symm.trans ((p _ l _ u _ e).trans (eq _ u))

/-- Every extension subset of κ is constant on an old measure-one set. -/
theorem homogeneous (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (v : OrdNormal M Λ U) (a : A ∈ powers (extension M G) Λ) :
    ∃ S ∈ U, S ⊆ A ∨ S ⊆ Λ \ A := by
  obtain ⟨T,t,_,e⟩ := (nice_iff o g b.card.1 (mem_powers.mp a).2).mp (mem_powers.mp a).1
  obtain ⟨S,h,k⟩ := flat_short o.model b v o.order.conditions l (mem_inter.mp t).2
  have s := (v.toIsMeasure.parts h).2
  obtain ⟨i,d⟩ := v.toIsMeasure.nonempty h
  have eq (j) (p : j ∈ S) : i ∈ A ↔ j ∈ A := by
    rw [e,readBits,mem_sep,mem_sep,and_iff_right (s d),and_iff_right (s p)]
    exact exists_congr fun z => and_congr_right fun y => k i d j p z (g.cond z y)
  refine ⟨S,h,?_⟩
  by_cases q : i ∈ A
  · exact .inl fun _ j => (eq _ j).mp q
  exact .inr fun _ j => mem_sdiff.mpr ⟨s j,fun m => q ((eq _ j).mpr m)⟩

end
end V3Transfer
