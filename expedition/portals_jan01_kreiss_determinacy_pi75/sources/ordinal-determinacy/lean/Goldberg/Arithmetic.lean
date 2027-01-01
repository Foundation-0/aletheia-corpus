import Goldberg.SlotsReal

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

def FiniteGraphs (M : Z) :=
  ∀ f : ℕ → ℕ, (∀ i, i ≤ f i) → ∀ b : ℕ, ∃ F ∈ M, (∀ x ∈ omegaZ, ∀ y ∈ omegaZ, ∀ z ∈ omegaZ, cell F x y → cell F x z → y = z) ∧
    ∀ i ≤ b, cell F (natZ i) (natZ (f i))

def routine (U w o a b c : Z) (P : Z → Z → Prop) :=
  ∃ F ∈ U,
    (∀ x ∈ w, ∀ y ∈ w, ∀ z ∈ w, cell F x y → cell F x z → y = z) ∧
    cell F o a ∧ cell F b c ∧ ∀ i ∈ b, ∃ j ∈ w, Succ i j ∧
      ∃ x ∈ w, ∃ y ∈ w, cell F i x ∧ cell F j y ∧ P x y

theorem routine_iff (r : FiniteGraphs M) {P : Z → Z → Prop} (f : ℕ → ℕ)
    (g : ∀ i, i ≤ f i) (p : ∀ i, ∀ y ∈ omegaZ, P (natZ (f i)) y ↔ y = natZ (f (i+1)))
    (b : ℕ) (a : c ∈ omegaZ) :
    routine M omegaZ (natZ 0) (natZ (f 0)) (natZ b) c P ↔ c = natZ (f b) := by
  constructor
  · rintro ⟨F,_,u,h,k,t⟩
    have g (i) (j : i ≤ b) : cell F (natZ i) (natZ (f i)) := by
      induction i with
      | zero => exact h
      | succ i ih =>
        obtain ⟨_,_,e,x,v,y,w,l,s,q⟩ := t _ (natZ_lt.mpr j)
        obtain rfl := (succ_iff i _).mp e
        have x' := u _ (natZ_in_omega _) _ v _ (natZ_in_omega _) l (ih (Nat.le_of_succ_le j))
        subst x
        exact (p _ _ w |>.mp q) ▸ s
    exact u _ (natZ_in_omega _) _ a _ (natZ_in_omega _) k (g b le_rfl)
  rintro rfl
  obtain ⟨F,k,u,t⟩ := r f g b
  refine ⟨_,k,u,t _ (Nat.zero_le _),t _ le_rfl,?_⟩
  intro i j
  obtain ⟨i,g,rfl⟩ := natZ_cases j
  exact ⟨_,natZ_in_omega _,(succ_iff i _).mpr rfl,_,natZ_in_omega _,_,natZ_in_omega _,
    t i g.le,t _ g,(p i _ (natZ_in_omega _)).mpr rfl⟩

def addTest (U w o a b c : Z) := routine U w o a b c Succ
def mulTest (U w o a b c : Z) := (a = o ∧ c = o) ∨ (a ≠ o ∧ routine U w o o b c (fun x y => addTest U w o x a y))

theorem add_test_iff (r : FiniteGraphs M) (a b : ℕ) (i : c ∈ omegaZ) :
    addTest M omegaZ (natZ 0) (natZ a) (natZ b) c ↔ c = natZ (a+b) :=
  routine_iff r (fun j => a+j) (fun _ => Nat.le_add_left _ _) (fun j _ _ => (succ_iff (a+j) _).trans eq_comm) b i

theorem mul_test_iff (r : FiniteGraphs M) (a b : ℕ) (i : c ∈ omegaZ) :
    mulTest M omegaZ (natZ 0) (natZ a) (natZ b) c ↔ c = natZ (a*b) := by
  unfold mulTest
  by_cases q : a = 0
  · subst a; simp
  have ne : natZ a ≠ natZ 0 := fun e => q (natZ_inj.mp e)
  simp only [Ne,ne,false_and,not_false_eq_true,true_and,false_or]
  have h := routine_iff (P := fun x y => addTest M omegaZ (natZ 0) x (natZ a) y) r
    (fun j => a*j) (fun j => by simpa using Nat.mul_le_mul_right j (show 1 ≤ a by omega)) (by intro j _ w; rw [add_test_iff r _ _ w,Nat.mul_succ]) b i
  rwa [Nat.mul_zero] at h
end
end VerificationMaster.Goldberg
