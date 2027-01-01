import Continuum.TwoNames
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

theorem meets_mono (h : Meets M I A) (s : A ⊆ B) : Meets M I B := by
  intro C c
  obtain ⟨x,i,k⟩ := h _ c
  exact ⟨x,i,s k⟩

theorem thin (m : ModelsZFC M) (n : Next M Ordinal.omega0 α) (r : R ∈ M)
    (d : D ∈ M) (a : A ∈ M) (b : B ∈ M) (h : H ∈ M)
    (k : DirectedWitness M Λ P R p D A B H) :
    ∃ U ∈ M, Lists M Λ U ∧ DirectedWitness M Λ P R p D A B U := by
  obtain ⟨c,z,v,e,u,f⟩ := k
  have w := m.1.un n.mem h
  have s : H ⊆ Λ ∪ H := fun _ i => mem_union.mpr (.inr i)
  have req := Hull.Require.and m (hold m w (s z)) (Hull.Require.and m
    (refine_sample m w h s r v) (Hull.Require.and m (retain (I := Λ) m w h s d)
      (Hull.Require.and m (retain (I := Λ) m w h s a) (retain (I := Λ) m w h s b))))
  obtain ⟨L,t,_,j,y,i₁,i₂,i₃,i₄,i₅⟩ := hull m n w (fun _ i => mem_union.mpr (.inl i)) req
  have ne : L.Nonempty :=
    ⟨_,j (Ordinal.toZFSet_mem_toZFSet_iff.mpr (n.above m.1 m.1.omega_mem))⟩
  refine ⟨_,m.1.intersection t h,y.adjust (fun _ i => i) (fun _ i => (mem_inter.mp i).1),
    fun _ i => c (mem_inter.mp i).2,mem_inter.mpr ⟨i₁ ne,z⟩,i₂,?_,
    meets_mono u (i₄ j),meets_mono f (i₅ j)⟩
  intro i l
  exact (mem_sep.mp (i₃ j (mem_sep.mpr ⟨l,e _ l⟩))).2

end
end CanonicalContinuum.Reflection
