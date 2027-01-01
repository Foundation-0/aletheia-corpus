import V3Transfer.Closed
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

theorem simultaneous (m : ModelsZFC M) (h : I ∈ M) (u : OrdNormal M I U)
    {φ : Z → Z → Prop} (p₀ : Pred₂ M φ) (e : ∀ i ∈ I, ∃ S ∈ U, ∀ j ∈ S, φ i j) :
    ∃ S ∈ U, ∀ i ∈ S, ∀ j ∈ i, φ j i := by
  have m₀ := m.1
  have t := u.internal
  let ψ := fun (i S : Z) => ∀ j ∈ S, φ i j
  obtain ⟨F,f,q,r⟩ := choose m h t (f := ψ) (by
    unfold Pred₂ ψ
    zf
    exact p₀.use) e
  refine ⟨_,u.diagonal _ f q,?_⟩
  intro i j x y
  obtain ⟨_,_,a,b⟩ := (mem_sep.mp j).2 _ y
  exact r _ _ a _ b

theorem press (m : ModelsZFC M) (h : I ∈ M) (u : OrdNormal M I U)
    {φ : Z → Z → Prop} (p₀ : Pred₂ M φ) (a : A ∈ U) (e : ∀ i ∈ A, ∃ j ∈ i, φ j i) :
    ∃ j ∈ I, ∃ S ∈ U, ∀ i ∈ S, φ j i := by
  have m₀ := m.1
  by_contra y
  have w (j) (l : j ∈ I) : ∃ S ∈ U, ∀ i ∈ S, ¬ φ j i := by
    have t := m₀.trans _ h l
    let X := I.sep (φ j)
    let H := filterPairs (prod I I) φ
    have y' : H ∈ M := rel_pairs m₀ h h p₀
    have x : X ∈ M := by
      rw [show X = I.sep (fun i => pair j i ∈ H) by
        ext i
        rw [show X = I.sep (φ j) from rfl, mem_sep,mem_sep]
        exact and_congr_right fun k =>
          ⟨fun z => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,k⟩,z⟩,fun z => (pair_filterPairs.mp z).2⟩]
      exact Rel.sep m₀ h (by zf)
    have z : X ∉ U := fun b => y ⟨_,l,_,b,fun _ k => (mem_sep.mp k).2⟩
    have d := (u.decides _ (mem_powers.mpr ⟨x,fun _ v => (mem_sep.mp v).1⟩)).resolve_left z
    exact ⟨_,d,fun _ k r => (mem_sdiff.mp k).2 (mem_sep.mpr ⟨(mem_sdiff.mp k).1,r⟩)⟩
  obtain ⟨S,s,b⟩ := simultaneous m h u (φ := fun j i => ¬ φ j i)
    (by unfold Pred₂; zf) w
  obtain ⟨i,j,k⟩ := two u a s
  obtain ⟨_,d,c⟩ := e i j
  exact b _ k _ d c

end
end V3Transfer
