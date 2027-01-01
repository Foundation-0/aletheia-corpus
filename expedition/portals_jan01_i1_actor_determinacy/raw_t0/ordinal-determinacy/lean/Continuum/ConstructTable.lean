import Continuum.SelectLabels
namespace CanonicalContinuum.Mixture
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition
local notation "Y₀" => Matrix.space M (prod A P)

theorem good (w : Control M P R δ) (c : SmallChoice M δ) (v : B ∈ M) (a : A ∈ M)
    (z : T ∈ M) (h : p ∈ P) (r : ReadyAt P R B A T p) (d : x ∈ B) :
    ∃ Y ∈ Y₀, Good P R A T p x Y := by
  have m := w.base.model
  have o := w.base.order
  let D := P.sep (fun q => relates R q p ∧ ∃ y ∈ A, pair (pair x y) q ∈ T)
  have e : Expressible (fun _ (f : Option (Fin 5) → Z) =>
      relates (f (some 0)) (f none) (f (some 1)) ∧
        ∃ y ∈ f (some 2), pair (pair (f (some 3)) y) (f none) ∈ f (some 4)) := by
    apply Expressible.conj (by firstOrder)
    apply Expressible.bounded
    exact Limit.pair_link _ _ _ _
  have b : D ∈ M := e.sep m o.conditions ![R,p,A,x,T] (by
    intro i; fin_cases i; exact o.order; exact m.trans _ o.conditions h; exact a
    exact m.trans _ v d; exact z)
  obtain ⟨α,l,F,k,f,n,j⟩ := w.maximal b sep_subset
  obtain ⟨L,i,u,t⟩ := labels m c w.length l a o.conditions z (m.trans _ v d) k f
    (fun _ h => ⟨(mem_sep.mp h).1,(mem_sep.mp h).2.2⟩)
  have y := m.trans _ w.length (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  refine ⟨_,selected_mem m y a o.conditions i k,?_,?_,?_⟩
  · intro a _ q _ h
    obtain ⟨_,i,b,r,s⟩ := pair_filterPairs.mp h
    exact t i b _ r q s
  · exact fun _ _ _ q e _ _ _ r f => single (isOrdinal_toZFSet α) n u q r e f
  intro q g s
  obtain ⟨q',h',e',a',v',t'⟩ := r x d q g s
  obtain ⟨i,b,y,k,h,w,m',l',z'⟩ :=
    j q' (mem_sep.mpr ⟨h',o.trans _ _ _ e' s,a',v',t'⟩)
  obtain ⟨a,b',_⟩ := u.2 i b
  have c' := (pair_mem_prod.mp (u.1 b')).2
  exact ⟨a,c',y,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨c',k⟩,i,b,b',h⟩,
    w,m',o.trans _ _ _ l' e',z'⟩

def ReadsOne (G A Y a : Z) :=
  Reads G Y a ∧ ∀ b ∈ A, Reads G Y b → b = a

theorem evaluate (b : Base M P R) (g : Forcing.Generic M P R G)
    (a : A ∈ M) (y : Y ∈ Y₀) (i : p ∈ G) (e : Good P R A T p x Y) :
    ∃ a ∈ A, ReadsOne G A Y a ∧ ∃ r ∈ G, pair (pair x a) r ∈ T := by
  let D := P.sep (fun s => ∃ b ∈ A, ∃ r ∈ P, pair b r ∈ Y ∧ relates R s r)
  have k : Expressible (fun _ (f : Option (Fin 4) → Z) =>
      ∃ b ∈ f (some 0), ∃ r ∈ f (some 1),
        pair b r ∈ f (some 2) ∧ relates (f (some 3)) (f none) r) := by firstOrder
  have d : D ∈ M := k.sep b.model b.order.conditions ![A,P,Y,R] (by
    intro j; fin_cases j; exact a; exact b.order.conditions; exact (mem_inter.mp y).2
    exact b.order.order)
  obtain ⟨s,v,z⟩ := b.below g d i (by
    intro q h l
    obtain ⟨a,m,r,n,t,u,w,j,f⟩ := e.2.2 q h l
    exact ⟨u,mem_sep.mpr ⟨w,a,m,r,n,t,f⟩,j⟩)
  obtain ⟨_,a,h,r,n,t,u⟩ := mem_sep.mp z
  have l := g.upward _ v _ n u
  refine ⟨a,h,⟨⟨r,l,t⟩,?_⟩,r,l,e.1 a h r n t⟩
  rintro c j ⟨q,m,w⟩
  obtain ⟨s,o,k,f⟩ := g.directed q m r l
  exact e.2.1 c j q (g.cond _ m) w a h r n t ⟨s,g.cond _ o,k,f⟩

end
end CanonicalContinuum.Mixture
