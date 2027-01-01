import Goldberg.SupplyInput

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

variable {Q₁ : Z → Z → Z → Z → Z → Z → Prop}

def parameterCode (Q : Z → Z → Z → Z → Z → Z → Prop) :=
  ∀ {α : Type} (w o x i z : α), Expressible (fun U v => Q U (v w) (v o) (v x) (v i) (v z))

def carryInput (φ : Form (Fin 2)) (Q : Z → Z → Z → Z → Z → Z → Prop) (U w o X t : Z) :=
  ∃ x ∈ X, columnAt 1 U t x ∧ ∃ z ∈ X, columnAt 2 U t z ∧
    ∃ i ∈ U, inputAt φ U w o X x i ∧ Q U w o X i z

theorem parameterCode.carry (e : parameterCode Q₁) (φ : Form (Fin 2)) :
    windowCode (carryInput φ Q₁) := by
  intro α w o x t
  unfold carryInput
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  apply Expressible.bound
  exact (inputAt_code _ _ _ _ _ _).conj (e _ _ _ _ _)

theorem parameter_reflection (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (e : parameterCode Q₁) (a : i ∈ firstSup D K) (b : z ∈ Cantor D)
    (q : Q₁ D omegaZ ∅ (Cantor D) i z) :
    ∃ U, Early D K U ∧ i ∈ U ∧ Q₁ U omegaZ ∅ (Cantor D) i z := by
  have m := lr.1.1
  obtain ⟨φ,x,c,j,h⟩ := input_code_below m (Sample.dependent w lr) ad t a
  obtain ⟨p,_,f,g⟩ := links m 0 c b
  have r := window_self m
  have l := m.trans _ (firstSup_old m t.1) a
  obtain ⟨U,d,v⟩ := early_reflection w lr ad t (e.carry φ) p
    ⟨_,c,(r.col _).mpr f.symm,_,b,(r.col _).mpr g.symm,_,l,j,q⟩
  unfold carryInput at v
  simp only [d.col,f,g] at v
  obtain ⟨_,_,rfl,_,_,rfl,k,u,y,s⟩ := v
  obtain rfl := h _ d.toWindow _ y
  exact ⟨_,d,u,s⟩

theorem first_step (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (a : i ∈ firstSup D K) : insert i i ∈ firstSup D K := by
  have m := lr.1.1
  obtain ⟨_,d,u,_⟩ := parameter_reflection (Q₁ := fun _ _ _ _ i _ => i = i)
    w lr ad t (fun _ _ _ i _ => Expressible.eq i i) a (empty_real m) rfl
  exact d.bound _ (d.home.extend _ u _ u)
    (next_ordinal ((firstSup_ord m (Sample.dependent w lr) ad t).mem a))

end
end VerificationMaster.Goldberg
