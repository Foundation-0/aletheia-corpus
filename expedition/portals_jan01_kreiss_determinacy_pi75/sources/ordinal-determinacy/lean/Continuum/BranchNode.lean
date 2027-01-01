import Continuum.BranchCofinal
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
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

/- The positive dyadic block at depth n. Its orientation can be changed
independently of all the other depths. -/
open Classical in
def node (A : Z) (d : Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * node A d n + (if natZ n ∈ A ↔ d = true then 1 else 0)

open Classical in
def path (R A : Z) (n : ℕ) := node A (if natZ n ∈ R then true else false) n

def Agree (A B : Z) (n : ℕ) := ∀ j < n, natZ j ∈ A ↔ natZ j ∈ B

def Prior (A B : Z) (n : ℕ) := Agree A B n ∧ natZ n ∉ A ∧ natZ n ∈ B

theorem split_at (a : A ⊆ omegaZ) (b : B ⊆ omegaZ) (q : A ≠ B) :
    ∃ n, Prior A B n ∨ Prior B A n := by
  classical
  have t : ∃ n, ¬ (natZ n ∈ A ↔ natZ n ∈ B) := by
    by_contra h
    apply q
    ext x
    by_cases p : x ∈ omegaZ
    · obtain ⟨n,rfl⟩ := omegaZ_cases p
      exact Classical.byContradiction fun r => h ⟨n,r⟩
    exact iff_of_false (fun r => p (a r)) (fun r => p (b r))
  let n := Nat.find t
  have u : Agree A B n := fun _ i => not_not.mp (Nat.find_min t i)
  refine ⟨n,?_⟩
  have e := Nat.find_spec t
  by_cases i : natZ n ∈ A
  · exact .inr ⟨fun j h => (u j h).symm,fun a => e (iff_of_true i a),i⟩
  exact .inl ⟨u,i,not_not.mp (fun a => e (iff_of_false i a))⟩

theorem node_same (h : Agree A B n) (d : Bool) : node A d n = node B d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [node,node,ih (fun j l => h j (by omega))]
    by_cases p : natZ n ∈ A
    · simp [p,(h _ (Nat.lt_succ_self _)).mp p]
    simp [p,mt (h _ (Nat.lt_succ_self _)).mpr p]

theorem node_bounds (A : Z) (d : Bool) (n : ℕ) :
    2*node A d n ≤ node A d (n+1) ∧ node A d (n+1) ≤ 2*node A d n + 1 := by
  rw [node]
  split <;> omega

theorem depth (A : Z) (d : Bool) (n : ℕ) :
    2^n ≤ node A d n ∧ node A d n < 2^(n+1) := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have h := node_bounds A d n
    rw [pow_succ (2 : ℕ) (n+1),pow_succ (2 : ℕ) n]
    rw [pow_succ] at ih
    omega

theorem separate (R A B : Z) (u : n < h) : path R A n < path R B h := by
  unfold path
  exact (depth A _ n).2.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) u).trans
    (depth B _ h).1)

theorem strict (R A : Z) : StrictMono (path R A) := fun _ _ h => separate R A A h

theorem Prior.order (p : Prior A B n) (l : n < h) :
    node A true h < node B true h ∧ node B false h < node A false h := by
  induction h with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
    · have := ih t
      have a := node_bounds A true j
      have b := node_bounds B true j
      have c := node_bounds A false j
      have d := node_bounds B false j
      omega
    simp [node,node_same p.1,p.2.1,p.2.2]

theorem Prior.oriented (p : Prior A B n) (R : Z) (l : n < h) :
    (path R A h < path R B h ↔ natZ h ∈ R) ∧
    (path R B h < path R A h ↔ natZ h ∉ R) := by
  have t := p.order l
  by_cases u : natZ h ∈ R <;> simp [path,u,t.1,t.2,t.1.not_gt,t.2.not_gt]

end
end CanonicalContinuum.Branches
