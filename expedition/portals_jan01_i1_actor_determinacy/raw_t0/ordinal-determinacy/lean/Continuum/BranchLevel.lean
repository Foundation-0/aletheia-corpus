import Continuum.BranchCopy
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

theorem realize (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (x : X ∈ M)
    (r : R ∈ M) (a : R ⊆ omegaZ) (v : playZ c ∈ M) (w : WinsWith M K X .first σ)
    (b : Bounds M K {strategyZ σ} .first c) (u : D.IsOrdinal) (p : Approaches D c) :
    ∃ G Y, Copy M K G Y (branch σ c R) ∧ AtLevel K D X R Y := by
  obtain ⟨G,h⟩ := build m k o x r v w b
  let Y := outputs M X G
  have t (A) (a : A ∈ re) := place_branch m k v w b r (in_space.mp a).2
  have j (A) (i : A ∈ re) (B) (g : B ∈ re) (e : A ≠ B) :=
    pair_info o p.1 (in_space.mp i).1 (in_space.mp g).1 e (t A i) (t B g)
  have q (y) (i : y ∈ Y) (z) (l : z ∈ Y) (e : y ≠ z) : Reads R y z := by
    obtain ⟨A,d,rfl⟩ := h.onto _ i
    obtain ⟨B,g,rfl⟩ := h.onto _ l
    exact (j A d B g (by rintro rfl; exact e rfl)).1
  refine ⟨G,Y,h,⟨fun _ i => (mem_sep.mp i).1,?_,?_,q,?_⟩⟩
  · intro z i
    obtain ⟨A,d,rfl⟩ := h.onto _ i
    exact ⟨_,rfl,approaches o u (t A d) (strict R A) p⟩
  · intro x y i l e
    obtain ⟨A,d,g⟩ := h.onto _ i
    obtain ⟨B,z,s⟩ := h.onto _ l
    obtain rfl := playZ_injective g
    obtain rfl := playZ_injective s
    exact (j A d B z (by rintro rfl; exact e rfl)).2.1
  exact fun _ u _ i _ g e => (q _ i _ g e).inside u a

theorem every_level (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (w : WinnerIn M Λ (OwnMoves.payoff M Λ X)) :
    ∃ E, Omega.Club M κ E ∧ ∀ δ : UniversalDet.Ord, δ < κ → δ.toZFSet ∈ E → Omega.CofOmega M δ →
      ∀ R ∈ M, R ⊆ omegaZ → ∃ G Y f, Copy M Λ G Y f ∧ AtLevel Λ δ.toZFSet X R Y := by
  obtain ⟨σ,b,E,e,h⟩ := first_club m k l r a w
  refine ⟨E,e,?_⟩
  intro δ i v u
  obtain ⟨d,C,c,t,q⟩ := h _ v
  obtain ⟨_,F,g,j,z⟩ := u
  have y := m.1.trans _ k (e.sub v)
  obtain ⟨s,p,n,o⟩ := read_run m.1 k y c.mem (isOrdinal_toZFSet δ)
    (Limit.Packing.sub i.le) d t g j z (dc_zfc m)
  intro R y l
  obtain ⟨_,_,g,t⟩ := realize m.1 k (isOrdinal_toZFSet _) x y l p b
    (q s n.1 o) (isOrdinal_toZFSet _) n
  exact ⟨_,_,_,g,t⟩

end
end CanonicalContinuum.Branches
