import Continuum.AcrossProduct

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

open UniversalDet.Successor
variable {G₀ H₀ : Z}

def ClassProduct (W P R Q T G H : Z) :=
  ∀ n (φ : Form (Option (Fin n))) (v : Env (Fin n)), InModel W v →
    (∀ p ∈ P, ∀ q ∈ Q, ∃ x ∈ P, ∃ y ∈ Q, relates R x p ∧ relates T y q ∧
      Holds W φ (bindVar (pair x y) v)) →
    ∃ x ∈ G, ∃ y ∈ H, Holds W φ (bindVar (pair x y) v)

theorem class_product (t : U.IsTransitive) (s : Separates U) (k : W ∈ U)
    (m : ModelsZF W) (a : P ⊆ W) (b : Q ⊆ W)
    (h : MeetPair U P R Q T G H) : ClassProduct W P R Q T G H := by
  intro n φ v x d
  let g : Option (Fin n) → Option (Fin (n+1)) := Option.map Fin.succ
  let e : Fin (n+1) → Z := Fin.cons W v
  have c : InModel U e := by
    intro i
    cases i using Fin.cases with
    | zero => exact k
    | succ j => exact t _ k (x j)
  let f := relativize (some 0) g φ
  let D := W.sep fun z => Holds U f (bindVar z e)
  have y : D ∈ U := s _ _ _ c _ k
  have r (z : Z) : z ∈ D ↔ z ∈ W ∧ Holds W φ (bindVar z v) := by
    have p : bindVar z e ∘ g = bindVar z v := by
      funext i
      cases i with
      | none => rfl
      | some j => change e j.succ = v j; simp [e]
    unfold D f
    rw [mem_sep]
    exact and_congr_right fun _ => (sat_relativize (t _ k) φ (some (0 : Fin (n+1))) g
      (bindVar z e) rfl).trans (by rw [p])
  have den : DensePair P R Q T D := by
    intro p u q w
    obtain ⟨i,o,j,l,li,lj,z⟩ := d _ u _ w
    exact ⟨i,o,j,l,li,lj,(r _).mpr ⟨m.ordered (a o) (b l),z⟩⟩
  obtain ⟨i,o,j,l,z⟩ := h _ y den
  exact ⟨i,o,j,l,((r _).mp z).2⟩

end
end CanonicalContinuum.Reuse
