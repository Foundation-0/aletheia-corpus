import Continuum.PairOfNames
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
local notation "L₀" => sectionAt P R p
local notation "R₀" => induced R L₀
local notation "A₀" => upward P R H

theorem mm_names (w : World M α) (mm : MMPlusPlus M α) : TwoNames M α := by
  intro P R t b top cl p k D d _ z A a _ B y _ h
  have r : Step M P R t α := ⟨w,b,top,cl⟩
  have v := portion r k
  let L := sectionAt P R p
  have m := w.model.1
  have u := m.product w.first.mem v.base.order.conditions
  have e := m.intersection d u
  have j : DenseRows Λ L (induced R L) (D ∩ prod Λ L) := by
    intro i l a x
    obtain ⟨i',x'⟩ := mem_sep.mp x
    obtain ⟨q,f,g,n⟩ := z _ l _ i'
    have f' : q ∈ L := mem_sep.mpr ⟨f,b.chain g x'⟩
    exact ⟨_,f',imposed.mpr ⟨g,f',x⟩,mem_inter.mpr ⟨n,pair_mem_prod.mpr ⟨l,f'⟩⟩⟩
  obtain ⟨H,u,⟨ne,s,l,g⟩,f,x,i⟩ := two_tables w mm v.base v.top v.closed e
    (fun _ q => (mem_inter.mp q).2) j
    (restrict_mem b k w.first.mem a) (by unfold restrictName filterPairs; exact sep_subset)
    (restrict_mem b k w.first.mem y) (by unfold restrictName filterPairs; exact sep_subset) (by
      intro G hG
      have s : G ⊆ L := fun _ u => hG.cond _ u
      obtain ⟨gen,a,eq⟩ := cone_generic r k hG
      rw [restrict_read s,restrict_read s,eq]
      exact h _ gen a)
  obtain ⟨q,q'⟩ := ne
  have t := g _ q' _ v.top.1 (v.top.2 _ (s q'))
  obtain ⟨c,p',d',i'⟩ := enlarge b s t l
  rw [restrict_read s] at x i
  refine ⟨_,upward_mem m b.order.conditions b.order.order u,c,p',d',?_,x,i⟩
  intro j z
  obtain ⟨q,r,t⟩ := f j z
  exact ⟨_,i' r,(mem_inter.mp t).1⟩

theorem note92 : ∃ φ : Form (Fin 2), ∀ high V U α β γ ψ χ D G P R H Q T,
    Long.Pair91 high V U α β γ ψ χ D G P R H Q T → MMPlusPlus V α →
    Recognizes V D φ ∧ Recognizes V (extension D H) φ ∧
    (Weak.Universal (Berkeley.N V).carrier →
      Recovered V D (extension D H) ∧
      (UniversalOD (extension D G) ∧ UniversalOD (extension D H) ↔ Psi D)) := by
  obtain ⟨φ,e⟩ := recognition
  refine ⟨φ,?_⟩
  intro high V U α β γ ψ χ D G P R H Q T p h
  exact e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p
    (mm_names ⟨p.outer,p.count,p.large,p.first⟩ h)

end
end CanonicalContinuum.Reflection
