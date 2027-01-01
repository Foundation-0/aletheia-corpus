import V3Transfer.Narrow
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

def plus (V I U : Z) := (powers V I).sep (fun A => ∃ B ∈ U, B ⊆ A)
def restrictTo (M I U : Z) := (powers M I).sep (fun A => A ∈ U)

theorem upwards (s : M ⊆ V) (a : A ∈ powers M I) : A ∈ powers V I := by
  obtain ⟨k,t⟩ := mem_powers.mp a
  exact mem_powers.mpr ⟨s k,t⟩

theorem inside (s : M ⊆ V) (v : OrdNormal M I U) : U ⊆ plus V I U :=
  fun _ k => mem_sep.mpr ⟨upwards s (v.onAlgebra k),_,k,fun _ h => h⟩

theorem plus_filter (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (u : OrdNormal M Λ U) :
    Cutoffs.FilterOn (extension M G) Λ (plus (extension M G) Λ U) := by
  have s := o.ground g
  have m := o.zf g
  have t := s u.internal
  have e := s b.card.1
  refine ⟨Rel.sep m (m.power _ e) ?_,fun _ a => (mem_sep.mp a).1,
    inside s u u.unit,?_,?_,?_,?_⟩
  · change Pred _ (fun A => ∃ B ∈ U, ∀ i ∈ B, i ∈ A)
    zf
  · intro h
    obtain ⟨_,A,r,a⟩ := mem_sep.mp h
    obtain ⟨i,k⟩ := u.toIsMeasure.nonempty r
    exact notMem_empty _ (a k)
  · intro A h B r a
    obtain ⟨_,T,v,z⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨r,_,v,fun _ k => a (z k)⟩
  · intro A h B r
    obtain ⟨d,T,v,z⟩ := mem_sep.mp h
    obtain ⟨d',T',v',z'⟩ := mem_sep.mp r
    obtain ⟨x,y⟩ := mem_powers.mp d
    have x' := (mem_powers.mp d').1
    have x'' : A ∩ B ∈ extension M G := by
      rw [show A ∩ B = A.sep (fun i => i ∈ B) by ext i; rw [mem_inter,mem_sep]]
      exact Rel.sep m x (by zf)
    refine mem_sep.mpr ⟨mem_powers.mpr ⟨x'',fun _ k => y (mem_inter.mp k).1⟩,_,u.inter _ v _ v',?_⟩
    exact fun _ k => mem_inter.mpr ⟨z (mem_inter.mp k).1,z' (mem_inter.mp k).2⟩
  · intro A h
    obtain ⟨T,v,z|z⟩ := homogeneous o g l b u h
    · exact .inl (mem_sep.mpr ⟨h,_,v,z⟩)
    have x := (mem_powers.mp h).1
    have x' : Λ \ A ∈ extension M G := by
      rw [show Λ \ A = (Λ).sep (fun i => i ∉ A) by ext i; rw [mem_sdiff,mem_sep]]
      exact Rel.sep m e (by zf)
    exact .inr (mem_sep.mpr ⟨mem_powers.mpr ⟨x',fun _ k => (mem_sdiff.mp k).1⟩,_,v,z⟩)

theorem shrink (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) (b : Omega.Big M κ) (u : OrdNormal M Λ U)
    (j : J ∈ M) (t : F ∈ extension M G) (f : IsFunc J (plus (extension M G) Λ U) F) :
    ∃ E ∈ M, IsFunc J U E ∧ ∀ i A B, pair i A ∈ E → pair i B ∈ F → A ⊆ B := by
  have s := o.ground g
  have v := o.zfc g m.2
  have m₁ := v.1
  have m₀ := m.1
  have w := u.internal
  have w' := s w
  have e₀ := s b.card.1
  have e : powers (extension M G) Λ ∈ extension M G := m₁.power _ (s b.card.1)
  let R₁ := fun (i A : Z) => ∀ B ∈ powers (extension M G) Λ, pair i B ∈ F → ∀ x ∈ A, x ∈ B
  have ex (i) (k : i ∈ J) : ∃ A ∈ U, R₁ i A := by
    obtain ⟨B,q,r⟩ := f.2 i k
    obtain ⟨_,A,y,d⟩ := mem_sep.mp (pair_mem_prod.mp (f.1 q)).2
    exact ⟨_,y,fun _ _ h _ a => (r _ h).symm ▸ d a⟩
  obtain ⟨D,d,h,hh⟩ := choose v (s j) w' (f := R₁) (by unfold Pred₂ R₁; zf) ex
  obtain ⟨H,y,i,_,z⟩ := Gap.uniform_cover o g l _ j _ w _ d h.1 (isFunc_unique h)
  let R₂ := fun (i T : Z) => ∀ A ∈ U, pair i A ∈ H → ∀ x ∈ T, x ∈ A
  have ex' (i) (k : i ∈ J) : ∃ T ∈ U, R₂ i T := by
    obtain ⟨T,p,q⟩ := intersect_short m₀ b.card.1 u (z i k) (fun _ t => (mem_sep.mp t).1)
    exact ⟨_,p,fun _ h d _ a => q _ (mem_sep.mpr ⟨h,d⟩) a⟩
  obtain ⟨E,r,a,p⟩ := choose m j w (f := R₂) (by unfold Pred₂ R₂; zf) ex'
  refine ⟨_,r,a,?_⟩
  intro n A B c q x t
  obtain ⟨X,dx,_⟩ := h.2 n (pair_mem_prod.mp (a.1 c)).1
  exact hh _ _ dx B (mem_sep.mp (pair_mem_prod.mp (f.1 q)).2).1 q x
    (p _ _ c _ (pair_mem_prod.mp (h.1 dx)).2 (i dx) _ t)

theorem normal_plus (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (u : OrdNormal M Λ U) :
    OrdNormal (extension M G) Λ (plus (extension M G) Λ U) := by
  have v := o.zf g
  have s := o.ground g
  have t := plus_filter o g l b u
  have d := inside s u
  have e := s b.card.1
  have w := t.internal
  have ord := isOrdinal_toZFSet κ
  refine ⟨Cutoffs.FilterOn.measure v t (Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable) ?_,
    fun _ k => d (u.tails _ k),?_⟩
  · intro J j F h f
    obtain ⟨E,a,q,y⟩ := shrink m o g l b u (m.1.trans _ b.card.1 j) h f
    obtain ⟨T,t,p⟩ := u.complete_below m.1 ord _ j _ a q
    refine ⟨_,d t,?_⟩
    intro i i₀ B b₀ x r
    obtain ⟨A,c,_⟩ := q.2 i i₀
    exact y _ _ _ c b₀ (p _ i₀ _ c r)
  · intro F h f
    obtain ⟨E,a,q,y⟩ := shrink m o g l b u b.card.1 h f
    refine t.upward _ (d (u.diagonal _ a q)) _ (mem_powers.mpr ⟨?_,fun _ r => (mem_sep.mp r).1⟩) ?_
    · exact Rel.sep v e (by zf)
    intro i r
    obtain ⟨i₀,z⟩ := mem_sep.mp r
    refine mem_sep.mpr ⟨i₀,?_⟩
    intro x k
    obtain ⟨B,b₀,_⟩ := f.2 x (ord.1 _ i₀ k)
    obtain ⟨A,_,c,p⟩ := z x k
    exact ⟨_,(pair_mem_prod.mp (f.1 b₀)).2,b₀,y _ _ _ c b₀ p⟩

theorem restrict_plus (s : M ⊆ V) (v : OrdNormal M I U) :
    restrictTo M I (plus V I U) = U := by
  ext A
  rw [restrictTo,mem_sep]
  refine ⟨?_,fun h => ⟨v.onAlgebra h,inside s v h⟩⟩
  rintro ⟨a,h⟩
  obtain ⟨_,B,k,l⟩ := mem_sep.mp h
  exact v.upward _ k _ a l

end
end V3Transfer
