import Continuum.FixedExterior

/- Meet dense subclasses of the product as well as all bounded cross-genericity requirements. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

local notation "V₂" => extension K G

variable {Q T O J : Z} {s₀ s₁ : Forcing.Presentation}

def DensePair (P R Q T E : Z) :=
  ∀ p ∈ P, ∀ q ∈ Q, ∃ x ∈ P, ∃ y ∈ Q,
    relates R x p ∧ relates T y q ∧ pair x y ∈ E

def MeetPair (U P R Q T G H : Z) :=
  ∀ E ∈ U, DensePair P R Q T E → ∃ x ∈ G, ∃ y ∈ H, pair x y ∈ E

def probe (P R Q T E q : Z) := P.sep fun p =>
  ∃ x ∈ P, ∃ y ∈ Q, relates R p x ∧ relates T y q ∧ pair x y ∈ E

def responses (G Q T E : Z) := Q.sep fun q =>
  ∃ x ∈ G, ∃ y ∈ Q, relates T q y ∧ pair x y ∈ E

theorem ext_sep {c : Z → Env (Option (Fin n)) → Prop} (t : U.IsTransitive)
    (s : Separates U) (k : Expressible c) (p : P ∈ U)
    {v : Env (Fin n)} (u : InModel U v) : P.sep (fun x => c U (bindVar x v)) ∈ U := by
  obtain ⟨φ,h⟩ := k
  have e : P.sep (fun x => c U (bindVar x v)) = P.sep (fun x => Holds U φ (bindVar x v)) := by
    ext x
    rw [mem_sep,mem_sep]
    exact and_congr_right fun i => (h U t _ _ (u.cons (t _ p i))).symm
  rw [e]
  exact s _ _ _ u _ p

theorem response_dense (u : Presented s₀ U K G P R)
    (v : GroundOrder U Q T) (h : J ∈ U) (d : DensePair P R Q T J) :
    Search.Code.Dense (fun p => p ∈ Q) (relates T) (responses G Q T J) := by
  refine ⟨fun _ x => (mem_sep.mp x).1,?_,?_⟩
  · intro q k
    have o := u.order
    have c : Expressible (fun _ (w : Option (Fin 6) → Z) =>
        ∃ x ∈ w (some 0), ∃ y ∈ w (some 2), pair (w none) x ∈ w (some 1) ∧
          pair y (w (some 5)) ∈ w (some 3) ∧ pair x y ∈ w (some 4)) := by firstOrder
    have e : probe P R Q T J q ∈ U :=
      ext_sep u.trans u.sep c o.conditions (v := ![P,R,Q,T,J,q]) (by
        intro i; fin_cases i; exact o.conditions; exact o.order; exact v.conditions
        exact v.order; exact h; exact u.trans _ v.conditions k)
    have b : Search.Code.Dense (fun p => p ∈ P) (relates R) (probe P R Q T J q) := by
      refine ⟨fun _ x => (mem_sep.mp x).1,?_,?_⟩
      · intro p g
        obtain ⟨x,a,y,r,l,z,w⟩ := d _ g q k
        exact ⟨x,mem_sep.mpr ⟨a,x,a,y,r,o.refl _ a,z,w⟩,l⟩
      intro p g r i y
      obtain ⟨_,s,t,b,m,n⟩ := mem_sep.mp g
      exact mem_sep.mpr ⟨i,s,t,b,m,o.trans _ _ _ y n.1,n.2⟩
    obtain ⟨p,g,i⟩ := u.generic.meet _ e b
    obtain ⟨_,x,a,y,r,l,z,w⟩ := mem_sep.mp i
    exact ⟨y,mem_sep.mpr ⟨r,x,u.generic.upward _ g _ a l,y,r,v.refl _ r,w⟩,z⟩
  intro q g p r l
  obtain ⟨_,x,a,y,i,k,z⟩ := mem_sep.mp g
  exact mem_sep.mpr ⟨r,x,a,y,i,v.trans _ _ _ l k,z⟩

end
end CanonicalContinuum.Reuse
