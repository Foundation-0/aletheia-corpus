import Goldberg.ScriptBuild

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

theorem opcode_zero (m : ModelsZF D) (k i : ℕ) :
    opcode D k (natZ i) ∅ = natZ (token k i 0) := by
  simpa only [natZ, Nat.cast_zero, Ordinal.toZFSet_zero] using opcode_token m k i 0

theorem script_truth (m : ModelsZF D) (a : X ∈ D) (ψ : Form ι) (f : ι → ℕ)
    (n : ℕ) (l : ∀ i, f i < n) :
    ∃ A ∈ D, Proved D D X (natZ (serial ψ f n)) (natZ n) A ∧ Truth D X ∅ ψ f n A := by
  have h := home_zf m
  induction ψ generalizing n with
  | eq i j =>
    obtain ⟨A,b,t⟩ := Construct.table (R := fun X i j p => Match X i j p Eq)
      m a (by intro ι x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    exact ⟨_,b,h.beginScript b (.inl ⟨_,natZ_lt.mpr (l i),_,natZ_lt.mpr (l j),
      .inl ⟨(opcode_token m _ _ _).symm,t⟩⟩),
      meaning m b t fun _ _ u _ k => atom_iff u k i j Eq⟩
  | mem i j =>
    obtain ⟨A,b,t⟩ := Construct.table (R := fun X i j p => Match X i j p (· ∈ ·))
      m a (by intro ι x i j p; unfold Match; firstOrder)
      (natZ_mem m (f i)) (natZ_mem m (f j)) n
    exact ⟨_,b,h.beginScript b (.inl ⟨_,natZ_lt.mpr (l i),_,natZ_lt.mpr (l j),
      .inr ⟨(opcode_token m _ _ _).symm,t⟩⟩),
      meaning m b t fun _ _ u _ k => atom_iff u k i j (· ∈ ·)⟩
  | pred i =>
    obtain ⟨A,b,t⟩ := Construct.table (R := fun X i F p => ∃ x ∈ X, pair i x ∈ p ∧ x ∈ F)
      m a (by intro ι x i j p; firstOrder) (natZ_mem m (f i)) m.empty n
    exact ⟨_,b,h.beginScript b (.inr ⟨_,natZ_lt.mpr (l i),(opcode_zero m _ _).symm,t⟩),
      tag_truth m b i t⟩
  | neg ψ ih =>
    obtain ⟨B,b,u,g⟩ := ih f n l
    obtain ⟨A,d,t⟩ := Construct.table (R := fun _ B _ p => p ∉ B)
      m a (by intro ι x i j p; firstOrder) b b n
    exact ⟨_,d,h.mergeScripts d u u (fun _ _ w _ =>
      .inr (.inl ⟨_,natZ_in_omega _,(opcode_zero m _ _).symm,_,b,w,t⟩)),
      negation m d g t⟩
  | conj ψ θ ih ih' =>
    obtain ⟨B,b,u,g⟩ := ih f n l
    obtain ⟨C,c,v,r⟩ := ih' f n l
    obtain ⟨A,d,t⟩ := Construct.table (R := fun _ B C p => p ∈ B ∧ p ∈ C)
      m a (by intro ι x i j p; firstOrder) b c n
    exact ⟨_,d,h.mergeScripts d u v (fun _ _ w k => .inr (.inr
      (.inl ⟨_,natZ_in_omega _,_,natZ_in_omega _,(opcode_token m _ _ _).symm,_,b,_,c,w,k,t⟩))),
      conjunction m d g r t⟩
  | ex ψ ih =>
    obtain ⟨B,b,u,g⟩ := ih (fun i => Option.elim i n f) (n+1)
      (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (l i))
    obtain ⟨A,d,t⟩ := Construct.table (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
      m a (by intro ι x i j p; firstOrder) b b n
    exact ⟨_,d,h.mergeScripts d u u (fun _ _ w _ => .inr (.inr (.inr
      ⟨_,natZ_in_omega _,(opcode_zero m _ _).symm,_,natZ_mem m _,(succ_iff n _).mpr rfl,_,b,w,t⟩))),
      binder m a d b g t⟩
end
end VerificationMaster.Goldberg
