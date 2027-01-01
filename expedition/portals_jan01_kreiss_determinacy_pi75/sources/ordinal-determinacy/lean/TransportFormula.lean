import SieveInventory
import TransportRecursion

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Tower
open Search.Code.Listing
variable {ι : Type} {K N : Z}

theorem count_code (n x y : ι) :
    Expressible (fun w v => Count w (v n) (v x) (v y)) := by unfold Count; firstOrder
theorem value_code (f i y : ι) :
    Expressible (fun w v => Value w (v f) (v i) (v y)) := by unfold Value; firstOrder
theorem stop_code (x y : ι) :
    Expressible (fun w v => Stop w (v x) (v y)) := by
  unfold Stop Embed OrdinalTest
  firstOrder
theorem jump_code (n k x a : ι) :
    Expressible (fun w v => JumpMem w (v n) (v k) (v x) (v a)) := by
  unfold JumpMem Power Product
  firstOrder
theorem next_code (n k i f x : ι) :
    Expressible (fun w v => NextValue w (v n) (v k) (v i) (v f) (v x)) := by
  unfold NextValue
  firstOrder
theorem history_code (n k i x : ι) :
    Expressible (fun w v => History w (v n) (v k) (v i) (v x)) := by
  unfold History
  firstOrder
theorem level_code (i x : ι) :
    Expressible (fun w v => Level w (v i) (v x)) := by
  unfold Level First OrdinalTest
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  · apply history_code

theorem formula :
    ∃ p : Sieve.Form, ∀ W K : Z, ModelsZF W → OmegaOne W K →
      ∀ i ∈ W, i.IsOrdinal → ∀ X ∈ W,
        (Sieve.pureSat (Sieve.inside W) p [i,X] ↔ X = level W K i) := by
  obtain ⟨p,h⟩ := level_code (ι := Fin 2) 0 1
  refine ⟨encode p Fin.val,?_⟩
  intro W K m k i hi o X hx
  have u : InModel W ![i,X] := by intro j; fin_cases j; exact hi; exact hx
  exact (sat_encode p ![i,X] Fin.val [i,X] (by intro j; fin_cases j <;> rfl)).trans
    ((h W m.trans (fun _ => False) _ u).trans (level_eq m k hi o hx))

end Tower


end
end SieveTransport
