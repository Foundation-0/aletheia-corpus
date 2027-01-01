import Continuum.IntervalScript
namespace CanonicalContinuum.Obstruction
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary hiding turn
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}

local notation "Τ₀" => τ.toZFSet
variable {s₁ : Strategy (Letter κ.toZFSet)} {r₁ : Play (Letter η.toZFSet)}
local notation "S₀" => Ordinal.toZFSet (Order.succ σ)
variable {n₁ n₂ : ℕ} {a₁ a₂ b₁ b₂ : Z}
variable (d : Table M C D E F κ η σ)
local notation "Bin₀" => Bin Σ₀ S₀ C D E F
local notation "P₁" => Positions M Δ
local notation "P₂" => (fun n => posZ (prefixAt r₁ n))
variable {y₁ x₃ x₄ : Play (Letter κ.toZFSet)}

def Traces (S T C D E F : Z) (r : Play (Letter η.toZFSet)) (y : Play (Letter κ.toZFSet)) :=
  (∀ a ∈ C, (y 0).val ∈ a) ∧ ∀ k : ℕ, 0 < k →
    let n := (k-1)/2
    ∃ a b, Bin S T C D E F (natZ n) (posZ (prefixAt r n)) a b ∧ Inside a b (y k).val

def Reads (w J K S T C D E F G z : Z) :=
  ∃ P ∈ J, z ∈ P ∧ ∃ n ∈ w, ∃ a ∈ C, ∃ b ∈ C, Bin S T C D E F n P a b ∧
    ∃ i ∈ w, ∃ x ∈ K, pair i x ∈ G ∧ Inside a b x

def decode (L J K S T C D E F G : Z) :=
  (prod omegaZ L).sep (Reads omegaZ J K S T C D E F G)

include d
theorem Table.decode_mem (k : Λ ∈ M) (h : G ∈ M) :
    decode Δ P₁ Λ Σ₀ S₀ C D E F G ∈ M := by
  have m := d.model.1
  have e : Expressible (fun _ (v : Option (Fin 10) → Z) =>
    Reads (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
      (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9)) (v none)) := by
    unfold Reads Inside; firstOrder
  apply e.sep m (m.product m.omega_mem d.alphabet) ![omegaZ,P₁,Λ,Σ₀,S₀,C,D,E,F,G]
  intro i; fin_cases i
  · exact m.omega_mem
  · exact positions_in m d.alphabet
  · exact k
  · exact d.length
  · exact up m d.length
  · exact d.club.mem
  · exact d.stack.inside
  · exact d.enum
  · exact d.stack.graph
  exact h

theorem Table.extract (k : Λ ∈ M) (t : Traces Σ₀ S₀ C D E F r₁ y₁)
    (h : playZ x₃ ∈ M) {f : ℕ → ℕ} (l : StrictMono f) (e : ∀ i, x₃ i = y₁ (f i)) :
    playZ r₁ ∈ M := by
  suffices playZ r₁ = decode Δ P₁ Λ Σ₀ S₀ C D E F (playZ x₃) by
    rw [this]; exact d.decode_mem k h
  ext z
  constructor
  · intro v
    refine mem_sep.mpr ⟨(play_isFunc r₁).1 v,?_⟩
    obtain ⟨j,rfl⟩ := mem_range.mp v
    let i := 2*j+3
    have hi : 2*j+3 ≤ f i := l.id_le i
    let n := (f i - 1)/2
    have u : j < n := by dsimp [n]; omega
    obtain ⟨a,b,w,p⟩ := t.2 (f i) (by omega)
    have q := (Match.history_mem r₁ n (pair (natZ j) (r₁ j).val)).mpr ⟨j,u,rfl⟩
    refine ⟨_,position d.model.1 d.alphabet (prefixAt r₁ n),q,_,natZ_in_omega n,
      a,w.1,b,w.2.1,w,_,natZ_in_omega i,_,(x₃ i).property,(seqZ_apply _ _ _).mpr rfl,?_⟩
    rw [e i]; exact p
  intro v
  obtain ⟨P,_,u,n,n',a,a',b,_,w,i,i',x,_,g,r⟩ := (mem_sep.mp v).2
  obtain ⟨j,rfl⟩ := omegaZ_cases n'
  obtain ⟨s,rfl⟩ := omegaZ_cases i'
  obtain rfl := (seqZ_apply _ _ _).mp g
  rw [e s] at r
  by_cases h₀ : f s = 0
  · rw [h₀] at r
    have o := t.1 _ a'
    rcases r.1 with p|p
    · rw [p] at o; exact absurd o (mem_irrefl _)
    exact absurd o (mem_asymm p)
  obtain ⟨c,b',w',r'⟩ := t.2 _ (Nat.pos_of_ne_zero h₀)
  rw [d.disjoint w w' r r'] at u
  exact history_subset _ u

end
end CanonicalContinuum.Obstruction
