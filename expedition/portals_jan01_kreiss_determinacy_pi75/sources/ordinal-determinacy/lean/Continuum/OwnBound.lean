import Continuum.OwnFinite
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def Safe (M K Y : Z) (seat : Seat) (b : List (Letter K)) (z : Z) :=
  (∀ a ∈ b, a.val ∈ z) ∧ ∀ n ≤ 2*b.length, Secures M K Y seat b n z

theorem Family.extend (d : Family M K Y) (seat : Seat) (b : List (Letter K)) :
    ∃ z ∈ K, Safe M K Y seat b z := by
  choose f i l using fun j : Fin (2*b.length+1) => d.secure seat j.val b
  let t : Fin b.length ⊕ Fin (2*b.length+1) → Z :=
    Sum.elim (fun j => (b.get j).val) f
  have e : ∀ j, t j ∈ K := by
    rintro (j|j)
    · exact (b.get j).property
    exact i j
  obtain ⟨z,k,r⟩ := finite_top d.ordinal d.limit e
  refine ⟨z,k,?_,?_⟩
  · intro a h
    obtain ⟨j,p,rfl⟩ := List.mem_iff_getElem.mp h
    exact r (.inl ⟨j,p⟩)
  intro n h σ u x v g w y
  let j : Fin (2*b.length+1) := ⟨n,by omega⟩
  exact (d.ordinal.mem k).mem_trans (l j σ u x v g w y) (r (.inr j))

def Allowed (w K R i L F : Z) :=
  ∀ j ∈ i, ¬ Mine w R j → ∀ x ∈ K, pair j x ∈ F → ∃ n ∈ w, pair n x ∈ L

def Gate (M w o K Y H U R L z : Z) :=
  ∃ n ∈ w, IsFunc n K L ∧ (∀ i ∈ n, ∀ a ∈ K, pair i a ∈ L → a ∈ z) ∧
    ∃ m ∈ w, Doubling M w o n m ∧ ∀ j ∈ w, (j ∈ m ∨ j = m) → Mine w R j →
      ∀ S ∈ Y, ∀ F ∈ U, Acts w K H R S F → Allowed w K R j L F →
        ∀ y ∈ K, pair j y ∈ F → y ∈ z

theorem gate_code (w o k y h u r l z : ι) :
    Expressible (fun M v =>
      Gate M (v w) (v o) (v k) (v y) (v h) (v u) (v r) (v l) (v z)) := by
  unfold Gate Doubling Mine Acts Allowed
  unfold Mine Succ
  firstOrder

theorem allowed_iff : Allowed w₀ K (rounds seat) (natZ n) (posZ b₀) (playZ x₁) ↔
    ∀ j < n, turn j ≠ seat → x₁ j ∈ b₀ := by
  constructor
  · intro h j p r
    obtain ⟨i,k,t⟩ := h _ (natZ_lt.mpr p) (mt mine_iff.mp r) _ (x₁ j).property
      ((at_nat _ _).mpr rfl)
    obtain ⟨l,rfl⟩ := omegaZ_cases k
    obtain ⟨u,e⟩ := (posZ_iff _ _ _).mp t
    exact List.mem_iff_getElem.mpr ⟨_,u,Subtype.ext e.symm⟩
  intro h j p r x _ t
  obtain ⟨l,q,rfl⟩ := natZ_cases p
  obtain rfl := (at_nat x₁ l).mp t
  obtain ⟨i,v,e⟩ := List.mem_iff_getElem.mp (h _ q (mt mine_iff.mpr r))
  exact ⟨_,natZ_in_omega i,(posZ_iff _ _ _).mpr ⟨v,congrArg Subtype.val e.symm⟩⟩

end
end CanonicalContinuum.OwnMoves
