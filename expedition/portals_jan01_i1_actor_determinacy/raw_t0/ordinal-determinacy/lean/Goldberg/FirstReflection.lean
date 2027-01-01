import Goldberg.Timeline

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

variable {Q₀ : Z → Z → Z → Z → Z → Prop}

structure Early (D K U : Z) : Prop extends Window D U where
  inside : U ∈ D
  seed : Cantor D ∈ U
  levels : timeline U omegaZ ∅ (Cantor D)
  bound : ∀ i ∈ U, i.IsOrdinal → i ∈ firstSup D K

theorem early_reflection (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (e : windowCode Q₀) (b : z ∈ Cantor D)
    (q : Q₀ D omegaZ ∅ (Cantor D) z) :
    ∃ U, Early D K U ∧ Q₀ U omegaZ ∅ (Cantor D) z := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  have a : Cantor D ∈ D := m.power _ m.omega_mem
  let P := fun U w o X z => timeline U w o X ∧ Q₀ U w o X z
  have h : windowCode P := fun w o x z => (timeline_code w o x).conj (e w o x z)
  obtain ⟨ψ,j⟩ := h.binary
  have y : within P D (Cantor D) z :=
    (within_iff m m.trans (fun _ i => i)).mpr ⟨window_self m,timeline_zf m a,q⟩
  have f : Holds D ψ ![Cantor D,z] :=
    (j _ m.trans _ _ (by intro i; fin_cases i; exact a; exact m.trans _ a b)).mpr y
  obtain ⟨T,k,M,r,H,o⟩ := (reflection lr b f).start m a b
  have u := o.ord.mem o.top
  have l := strata_old m a k u
  have v : (strata (Cantor D) T).IsTransitive := Construct.trans (cantor_transitive m) _
  obtain ⟨x,c,g⟩ := o.first.1
  have p : within P (strata (Cantor D) T) (Cantor D) z :=
    (j _ v _ _ (by intro i; fin_cases i; exact x; exact c)).mp g
  obtain ⟨d,s,y⟩ := (within_iff m v (m.trans _ l)).mp p
  refine ⟨_,⟨d,l,x,s,?_⟩,y⟩
  intro i a h
  exact (firstSup_mem m dc ad t).mpr ⟨_,_,_,r,_,_,_,o,mem_insert_of_mem _
    (d.timeline_bound s u a h)⟩

theorem omega_before (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) :
    omegaZ ∈ firstSup D K := by
  obtain ⟨_,d,_⟩ := early_reflection (Q₀ := fun _ _ _ _ z => z = z) w lr ad t
    (fun _ _ _ z => Expressible.eq z z) (empty_real lr.1.1) rfl
  exact d.bound _ d.omega (isOrdinal_toZFSet _)

end
end VerificationMaster.Goldberg
