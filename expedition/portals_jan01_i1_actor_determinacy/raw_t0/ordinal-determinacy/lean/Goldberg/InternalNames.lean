import Goldberg.OriginNames

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def MarkedValue (D w o A M x : Z) :=
  x ∈ M ∧ ∃ i ∈ w, ∃ j ∈ w, Succ i j ∧ ∃ B ∈ D, Construct.Derived D M o j B ∧
    ∃ p ∈ D, IsFunc i M p ∧ IsFunc i A p ∧ ∀ y ∈ M, Construct.Extract B p i y ↔ y = x

theorem marked_code (w o a m x : α) :
    Expressible (fun W v => MarkedValue W (v w) (v o) (v a) (v m) (v x)) := by
  unfold MarkedValue
  apply Expressible.conj (Expressible.member _ _)
  iterate 2 apply Expressible.bounded
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (Construct.derived_code _ _ _ _)
  unfold Construct.Extract
  firstOrder

theorem marked_iff_named (m : ModelsZF D) (a : M ∈ D) :
    MarkedValue D omegaZ ∅ A M x ↔ Named M (fun u => u ∈ A) x := by
  have e : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  constructor
  · rintro ⟨b,i,j,_,_,l,B,h,d,p,u,g,w,t⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    obtain rfl := (succ_iff n _).mp l
    obtain ⟨ψ,q⟩ := Construct.read m a h d
    let v := fun i : Fin n => ev p (natZ i.val)
    have k : OrdinalDefinition.Fits Fin.val v p :=
      fun i => Boundary.entry g (natZ_lt.mpr i.isLt)
    refine ⟨b,n,rename Construct.lastVar ψ,v,fun i => value g (natZ_lt.mpr i.isLt),
      fun i => value w (natZ_lt.mpr i.isLt),?_⟩
    intro y r
    have z := Construct.extract_iff m a h u g k (Construct.last_truth q) _ r
    rw [e] at z
    exact z.symm.trans (t _ r)
  rintro ⟨b,n,ψ,v,g,w,t⟩
  obtain ⟨B,h,d,q⟩ := Construct.build m a m.empty ψ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  have p := m.trans _ (Companion.positions_in m a) (Language.tuple_in m a g)
  have k : OrdinalDefinition.Fits Fin.val v (Language.tuple v) := Language.tuple_at _
  refine ⟨b,_,natZ_in_omega n,_,natZ_in_omega (n+1),(succ_iff n _).mpr rfl,
    _,h,d,_,p,Language.tuple_fn g,Language.tuple_fn w,?_⟩
  intro y r
  have z := Construct.extract_iff m a h p (Language.tuple_fn g) k q _ r
  rw [e] at z
  exact z.trans (t _ r)

theorem namable_old (m : ModelsZF D) (a : M ∈ D) (b : A ∈ D)
    (k : ∀ x, R₀ x ↔ x ∈ A) : namable M R₀ ∈ D := by
  have p := marked_code (some (0 : Fin 4)) (some 1) (some 2) (some 3) none
  have t := p.sep m a ![omegaZ,∅,A,M]
    (by intro i; fin_cases i; exact m.omega_mem; exact m.empty; exact b; exact a)
  have e : R₀ = fun x => x ∈ A := funext fun _ => propext (k _)
  rw [e]
  have w : namable M (fun x => x ∈ A) = M.sep (MarkedValue D omegaZ ∅ A M) := by
    ext x
    rw [namable,mem_sep,mem_sep,marked_iff_named m a]
  rw [w]
  exact t

end
end VerificationMaster.Goldberg
