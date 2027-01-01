import UniversalDet.SeedRun

/-! Solve on an ordinal-covered alphabet in an arbitrary ZF model.
The same selector can choose a name for each value of a short list. -/
namespace UniversalDet.Seed
open ZFSet Iteration Forcing
noncomputable section
variable {M I R X F D B x y t : Z}

def Covered (M X : Z) :=
  ∃ D ∈ M, D.IsOrdinal ∧ ∃ B ∈ M, CoversFrom X D B

def Pick (X R D B t x : Z) :=
  pair t x ∈ R ∧ ∃ i ∈ D, pair i x ∈ B ∧
    ∀ j ∈ i, ¬ ∃ y ∈ X, pair t y ∈ R ∧ pair j y ∈ B

theorem pick_unique (hx : x ∈ X) (hy : y ∈ X) (ord : D.IsOrdinal) (u : UniqueValues B)
    (a : Pick X R D B t x) (b : Pick X R D B t y) : x = y := by
  obtain ⟨h,i,hi,e,k⟩ := a
  obtain ⟨g,j,hj,d,l⟩ := b
  -- The minimum comparison uses the range restriction to X.
  rcases (ord.mem hi).mem_trichotomous (ord.mem hj) with lt|eq|lt
  · exact (l i lt ⟨x,hx,h,e⟩).elim
  · subst j; exact u e d
  · exact (k j lt ⟨y,hy,g,d⟩).elim

theorem selector (m : ModelsZF M) (hi : I ∈ M) (hx : X ∈ M) (hr : R ∈ M)
    (c : Covered M X) : ∃ S ∈ M, UniqueValues S ∧ S ⊆ R ∧ S ⊆ prod I X ∧
      ∀ t ∈ I, (∃ x ∈ X, pair t x ∈ R) → ∃ x ∈ X, pair t x ∈ S := by
  obtain ⟨D,hd,ord,B,hb,u,onto⟩ := c
  let S := filterPairs (prod I X) (Pick X R D B)
  let v := ![X,R,D,B]
  have hv : InModel M v := by
    intro i; fin_cases i; exact hx; exact hr; exact hd; exact hb
  let k := fun i : Fin 4 => some (some (some i))
  have code : Expressible (fun _ (w : Option (Option (Option (Fin 4))) → Z) =>
      Pick (w (k 0)) (w (k 1)) (w (k 2)) (w (k 3)) (w (some none)) (w none)) := by
    unfold Pick
    firstOrder
  have h : S ∈ M := by
    obtain ⟨φ,hφ⟩ := code
    have hp := m.product hi hx
    apply m.filter hp _ v hv φ
    intro a ha b hb z hz
    exact hφ M m.trans _ (bindVar b (bindVar a (bindVar z v))) (((hv.cons
      (m.trans _ hp hz)).cons ha).cons hb)
  refine ⟨S,h,?_,?_,by unfold S filterPairs; exact sep_subset,?_⟩
  · intro t x y e f
    obtain ⟨h₁,k₁⟩ := pair_filterPairs.mp e
    obtain ⟨h₂,k₂⟩ := pair_filterPairs.mp f
    exact pick_unique (pair_mem_prod.mp h₁).2 (pair_mem_prod.mp h₂).2 ord u k₁ k₂
  · intro z hz
    obtain ⟨_,a,b,rfl,k⟩ := mem_sep.mp hz
    exact k.1
  · rintro t ht ⟨x,hx,e⟩
    obtain ⟨i,hi,k⟩ := onto _ hx
    obtain ⟨j,⟨hj,y,hy,r,d⟩,l⟩ := ZFSet.mem_wf.has_min
      {j | j ∈ D ∧ ∃ y ∈ X, pair t y ∈ R ∧ pair j y ∈ B} ⟨i,hi,x,hx,e,k⟩
    exact ⟨y,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ht,hy⟩,r,j,hj,d,
      fun a ha q => l a ⟨ord.mem_trans ha hj,q⟩ ha⟩⟩

theorem solve (m : ModelsZF M) (ord : I.IsOrdinal) (hi : I ∈ M)
    (hx : X ∈ M) (hr : R ∈ M) (c : Covered M X) (tot : Total M I X R) :
    ∃ F ∈ M, Run M I X R F := by
  obtain ⟨S,hs,u,s,_,pick⟩ := selector m (histories_mem m hi hx) hx hr c
  have total : Total M I X S := fun i h f hf k =>
    pick f (in_histories (ord.isTransitive _ h) hf k) (tot i h f hf k)
  obtain ⟨F,hF,g,l⟩ := deterministic m ord hi hx hs u total
  refine ⟨F,hF,g,?_⟩
  intro i h x hx e
  obtain ⟨f,hf,k,a,b⟩ := l i h x hx e
  exact ⟨f,hf,k,a,s b⟩

end
end UniversalDet.Seed
