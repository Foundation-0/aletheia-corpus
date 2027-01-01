import Continuum.RefereeTurns
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}


theorem NextRow.source (e : NextRow w n p q a b) : Row M K b₀ n p := by
  obtain ⟨_,h,_,v,r,i,j,_⟩ := e
  exact ⟨_,h,_,v,r,i,j⟩

def Twin (w : Weak.Program M K) (A : Z) (n : ℕ) (p q u v : Z) :=
  Row M K w.state (n+1) u ∧ Row M K w.state (n+1) v ∧
  ∃ a ∈ K, ∃ b ∈ K, ∃ x ∈ K, ∃ y ∈ K, NextRow w n p u a b ∧ NextRow w n q v x y ∧
    ((natZ n ∈ A ∧ b ∈ x) ∨ (natZ n ∉ A ∧ y ∈ a))

theorem Twin.rows (h : Twin w A n p q u v) : Row M K b₀ n p ∧ Row M K b₀ n q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,i,j,_⟩ := h
  exact ⟨i.source,j.source⟩

theorem steps_iff : pair (pair p q) (pair u v) ∈ steps w A ↔ ∃ n, Twin w A n p q u v := by
  constructor
  · intro h
    obtain ⟨_,_,i,_,_,a,_,_,b,_,_,d,_,_,e,_,_,_,_,_,_,_,_,z,y,g,f,c⟩ := pair_filterPairs.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp z
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    obtain rfl := (rounds_at _ _ _).mp a
    obtain rfl := (succ_iff _ _).mp b
    obtain rfl := (succ_iff _ _).mp d
    obtain rfl := (succ_iff _ _).mp e
    refine ⟨n,?_,?_,c⟩ <;> unfold Row <;> rw [Nat.mul_succ]
    · exact g
    exact f
  rintro ⟨n,h⟩
  obtain ⟨i,j⟩ := h.rows
  obtain ⟨a,b,c⟩ := h
  have d := states_iff.mpr ⟨n,p,q,rfl,i,j⟩
  have e := states_iff.mpr ⟨n+1,u,v,rfl,a,b⟩
  refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨d,e⟩,_,natZ_in_omega n,_,natZ_in_omega _,
    (rounds_at _ _ _).mpr rfl,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,
    _,natZ_in_omega _,(succ_iff _ _).mpr rfl,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,
    _,i.mem,_,j.mem,_,a.mem,_,b.mem,rfl,rfl,?_,?_,c⟩
  · unfold Row at a; rw [Nat.mul_succ] at a; exact a
  unfold Row at b; rw [Nat.mul_succ] at b; exact b

theorem total (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (l : Limit.NoLast K) :
    ∀ x ∈ states M K b₀, ∃ y ∈ states M K b₀, pair x y ∈ steps w A := by
  intro x h
  obtain ⟨n,p,q,rfl,i,j⟩ := states_iff.mp h
  obtain ⟨_,z,_⟩ := l.1
  by_cases a : natZ n ∈ A
  · obtain ⟨_,r,_,b,_,c,_,t⟩ := advance (w := w) m k o l i z
    obtain ⟨_,s,_,d,_,e,u,v⟩ := advance (w := w) m k o l j c
    exact ⟨_,states_iff.mpr ⟨_,_,_,rfl,r,s⟩,steps_iff.mpr
      ⟨_,r,s,_,b,_,c,_,d,_,e,t,v,.inl ⟨a,u⟩⟩⟩
  obtain ⟨_,s,_,d,_,e,_,v⟩ := advance (w := w) m k o l j z
  obtain ⟨_,r,_,b,_,c,u,t⟩ := advance (w := w) m k o l i e
  exact ⟨_,states_iff.mpr ⟨_,_,_,rfl,r,s⟩,steps_iff.mpr
    ⟨_,r,s,_,b,_,c,_,d,_,e,t,v,.inr ⟨a,u⟩⟩⟩

end
end CanonicalContinuum.RefereePlay
