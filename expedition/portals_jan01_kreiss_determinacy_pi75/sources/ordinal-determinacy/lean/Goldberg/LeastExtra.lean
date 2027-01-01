import Goldberg.SingleExtra

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

variable {P : Z → Prop} {Q : Z → Z → Prop}

def selects (M : Z) (P : Z → Prop) (Q : Z → Z → Prop) (a y : Z) :=
  Q a y ∧ P y ∧ ∀ z ∈ M, Q a z → z = y

def usable (M : Z) (P : Z → Prop) (Q : Z → Z → Prop) (a : Z) :=
  a.IsOrdinal ∧ ∃ y ∈ M, selects M P Q a y

def firstValue (M : Z) (P : Z → Prop) (Q : Z → Z → Prop) (y : Z) :=
  ∃ a ∈ M, usable M P Q a ∧ (∀ b ∈ M, b ∈ a → ¬ usable M P Q b) ∧ selects M P Q a y

theorem first_pred (r : M.IsTransitive)
    (p : ∀ (α : Type) (i : α), Predicate M R₀ (fun v => P (v i)))
    (q : ∀ (α : Type) (i j : α), Predicate M R₀ (fun v => Q (v i) (v j))) :
    Predicate M R₀ (fun v : Unit → Z => firstValue M P Q (v ())) := by
  have u (α : Type) (i j : α) : Predicate M R₀ (fun v => selects M P Q (v i) (v j)) := by
    apply named_and (q α i j)
    apply named_and (p α j)
    apply named_all
    apply named_imp (q _ (some i) none)
    exact named_base r (Expressible.eq none (some j))
  have l (α : Type) (i : α) : Predicate M R₀ (fun v => usable M P Q (v i)) := by
    unfold usable
    apply named_and
    · simp_rw [←Listing.ordinal_iff]
      apply named_base r
      unfold Listing.OrdinalTest
      firstOrder
    apply named_ex
    exact u _ (some i) none
  unfold firstValue
  apply named_ex
  apply named_and (l _ none)
  apply named_and _ (u _ none (some ()))
  apply named_all
  apply named_imp _ (named_neg (l _ none))
  exact named_base r (Expressible.member none (some none))

theorem remove_extra (r : M.IsTransitive) (i : a ∈ M) (o : a.IsOrdinal)
    (e : b ∈ M) (z : R₀ b)
    (p : ∀ (α : Type) (j : α), Predicate M R₀ (fun v => P (v j)))
    (h : Named M (Extra R₀ a) x) (l : P x) :
    ∃ y, Named M R₀ y ∧ P y := by
  obtain ⟨Q,q,d⟩ := replace_extra h e z
  have t : usable M P Q a := ⟨o,_,h.1,(d _ h.1).mpr rfl,l,fun _ w => (d _ w).mp⟩
  obtain ⟨u,⟨j,k⟩,m⟩ := ZFSet.mem_wf.has_min {a : Z | a ∈ M ∧ usable M P Q a} ⟨_,i,t⟩
  obtain ⟨y,v,s⟩ := k.2
  refine ⟨y,Support.Names.unique (first_pred r p q) v ?_,s.2.1⟩
  intro w b'
  constructor
  · rintro ⟨a,i,f,g,l⟩
    rcases f.1.mem_trichotomous k.1 with a'|a'|a'
    · exact (m _ ⟨i,f⟩ a').elim
    · subst a
      exact s.2.2 _ b' l.1
    exact (g _ j a' k).elim
  rintro rfl
  exact ⟨_,j,k,fun _ e z' v' => m _ ⟨e,v'⟩ z',s⟩

end
end VerificationMaster.Goldberg
