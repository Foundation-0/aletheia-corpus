import Continuum.RestoredTags

/- Lift the retained links at the actual cuts and derive the simultaneous comparison tags. -/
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

theorem fixed_subset (e : Limit.Map M N j)
    (h : ∀ x ∈ W, x ∈ M ∧ j x = x) (a : X ⊆ W)
    (u : Y ∈ M) (y : j Y = X) : Y = X := by
  ext z
  constructor
  · intro k
    have b := e.left _ u k
    have l : j z ∈ X := y ▸ (e.elem.mem b u).mp k
    obtain ⟨f,g⟩ := h _ (a l)
    have q := e.inj f b g
    exact q ▸ l
  intro k
  obtain ⟨f,g⟩ := h _ (a k)
  exact (e.elem.mem f u).mpr (by rwa [g,y])

theorem fixed_elements (e : Limit.Map M N j) (t : W.IsTransitive)
    (h : ∀ x ∈ W, Named M j x) : ∀ x ∈ W, x ∈ M ∧ j x = x := by
  intro x k
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨y,u,p⟩ := h x k
    have g : ∀ z ∈ x, z ∈ M ∧ j z = z := fun z i => ih z i (t _ k i)
    obtain rfl := fixed_subset e g (fun _ k => k) u p
    exact ⟨u,p⟩

theorem separating {Q T : Z} (m : W.IsTransitive) (c : (W : Set Z).Countable)
    (k : K ⊆ W) (a : P ⊆ W) (s : R ⊆ W) (q : Q ⊆ W) (t : T ⊆ W) :
    ∃ U : Z, U.IsTransitive ∧ Separates U ∧ (U : Set Z).Countable ∧ W ∈ U ∧
      K ∈ U ∧ P ∈ U ∧ R ∈ U ∧ Q ∈ U ∧ T ∈ U := by
  let B := insert W (insert K (insert P (insert R (insert Q (insert T (W : Set Z))))))
  have u : B.Countable := (((((c.insert _).insert _).insert _).insert _).insert _).insert _
  obtain ⟨U,N,j,e,h,n,_⟩ := high_separating u (fun _ _ => False)
  have f := fixed_elements e m (fun x i => n x (by simp [B,i]))
  have g (A : Z) (p : A ⊆ W) (v : A ∈ B) : A ∈ U := by
    obtain ⟨y,b,o⟩ := n A v
    exact (fixed_subset e f p b o) ▸ b
  exact ⟨U,e.left,h,e.count,g W (fun _ z => z) (by simp [B]),
    g K k (by simp [B]),g P a (by simp [B]),g R s (by simp [B]),
    g Q q (by simp [B]),g T t (by simp [B])⟩

end
end CanonicalContinuum.Reuse
