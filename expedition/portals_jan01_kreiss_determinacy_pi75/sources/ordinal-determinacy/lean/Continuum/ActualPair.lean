import Continuum.SizeReflection
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

local notation "S₀" => stages φ M
local notation "Sκ" => stages φ M κ

open CanonicalContinuum.Collapse
local notation "W₀" => extension M G
local notation "W₁" => extension M H

def targetWidth (high : Bool) (α β : UniversalDet.Ord) := if high then β else α

structure Pair91 (high : Bool) (V U : Z) (α β γ : UniversalDet.Ord)
    (φ ψ : Form (Fin 1)) (M G P R H Q T : Z) : Prop where
  outer : ModelsZFC V
  count : (V : Set Z).Countable
  large : UnboundedExtendibles V
  ambient : V ∈ U
  first : Next V Ω₀ α
  second : Next V α β
  third : Next V β γ
  exactGround : M = listModel V (targetWidth high α β)
  before : ListsFrom M V (targetWidth high α β)
  link : Linked (pres φ) (pres ψ) U M G P R H Q T
  shortBound : (stages φ M 0).γ = α
  longBound : (stages ψ M 0).γ = targetWidth high β γ
  shortLists : ListsFrom M (extension M G) Ω₀
  longLists : ListsFrom M (extension M H) (targetWidth high α β)
  ch : CH (extension M G)
  split : high = true → Canonical.ContinuumTwo V →
    Canonical.ContinuumTwo (extension M H) ∧ ¬ CH (extension M H)

theorem actual_pair (v : Vopenka Ω) (high : Bool) (cnt : a₀.Countable) :
    ∃ (V U : Z) (σ : Z → Z) (α β γ : UniversalDet.Ord) (φ ψ : Form (Fin 1))
      (M G P R H Q T : Z), Limit.Map V V₀ σ ∧ (∀ x ∈ a₀, Limit.Named U σ x) ∧
        Pair91 high V U α β γ φ ψ M G P R H Q T := by
  obtain ⟨f,g,h,_,_,_,t⟩ := requested_levels
  obtain ⟨V,U,r,σ,G,P,R,H,Q,T,m,c,l,e,i,n,w,y,z⟩ :=
    copied_models v high f (if high then h else g) cnt
  obtain ⟨α,β,a,b,rfl⟩ := w
  obtain ⟨γ,o⟩ := next_exists m.1 b.mem
  let M := listModel V (targetWidth high α β)
  have s := t M V z.left.basis z.left.count _ _ _ a b o
  have k : (stages f M 0).γ = α ∧
      (stages (if high then h else g) M 0).γ = targetWidth high β γ := by
    cases high
    · exact s.1 y
    exact s.2 y
  have next : Next M Ω₀ α := (y.successor y.ground.omega_mem y.infinite).mpr a
  have r₁ := retained z.left (ρ := Ω₀) le_rfl y.ground.omega_mem
    ((a.above m.1 m.1.omega_mem).trans_eq k.1.symm)
  have lt : targetWidth high α β < targetWidth high β γ := by
    cases high
    · exact b.above m.1 a.mem
    exact o.above m.1 b.mem
  have r₂ := retained z.right y.infinite y.width (lt.trans_eq k.2.symm)
  refine ⟨V,U,σ,α,β,γ,f,_,M,G,P,R,H,Q,T,e,n,m,c,l,i,a,b,o,rfl,y,z,k.1,k.2,r₁,r₂,
    column_ch z.left next k.1,?_⟩
  rintro rfl
  exact (wide_split z y a b o k.1 k.2).2.2

theorem continuum_split (v : Vopenka Ω) (size : Canonical.ContinuumTwo V₀) :
    ∃ (V U : Z) (α β γ : UniversalDet.Ord) (φ ψ : Form (Fin 1)) (M G P R H Q T : Z),
      Pair91 true V U α β γ φ ψ M G P R H Q T ∧ Canonical.ContinuumTwo V ∧
      CH (extension M G) ∧ Canonical.ContinuumTwo (extension M H) ∧ ¬ CH (extension M H) := by
  obtain ⟨V,U,σ,α,β,γ,φ,ψ,M,G,P,R,H,Q,T,e,_,p⟩ := actual_pair v true Set.countable_empty
  have s := (two_iff e p.outer.1 (base_zf v.1)).mpr size
  exact ⟨V,U,α,β,γ,φ,ψ,M,G,P,R,H,Q,T,p,s,p.ch,p.split rfl s⟩
end
end CanonicalContinuum.Long
