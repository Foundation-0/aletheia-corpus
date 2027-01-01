import Goldberg.HitLocal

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

theorem Window.index_iff (d : Window D U) (m : ModelsZF D) :
    legal D U p (natZ 7) ↔ ∃ ψ, p = indexOf ψ := by
  constructor
  · intro b
    obtain ⟨θ,h⟩ := (d.legal_iff m).mp b
    exact ⟨rename lastVar θ,by unfold indexOf lastIndex; rw [serial_last]; exact h⟩
  rintro ⟨ψ,rfl⟩
  obtain ⟨_,b,r,_⟩ := script_truth m m.empty ψ (lastIndex 6) 7
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  obtain ⟨i,h⟩ := d.script d.home.empty b r (natZ_in_omega _)
  exact ⟨natZ_in_omega _,_,i,h⟩

theorem Window.test_iff (d : Window D U) (m : ModelsZF D) (a : M ∈ U) (v : InModel M v₆)
    (i : y ∈ M) :
    tested D U M (indexOf p₆) (Language.tuple v₆) y ↔ Holds M p₆ (bindVar y v₆) := by
  rw [← readsName_iff m (d.old a) v p₆ i,readsName,← natZ_step]
  constructor
  · rintro ⟨_,b,h,g⟩
    obtain ⟨c,f⟩ := (d.up a).script d.trans d.home (home_zf m) b h (natZ_in_omega _)
    exact ⟨_,c,f,g⟩
  rintro ⟨_,b,h,g⟩
  obtain ⟨c,f⟩ := d.script a b h (natZ_in_omega _)
  exact ⟨_,c,f,g⟩

theorem Window.word_iff (d : Window D U) (m : ModelsZF D) (a : M ∈ U) (v : InModel M v₆)
    (i : y ∈ M) :
    wordTest D U M (indexAt D x) (Language.tuple v₆) (v₆ 0) y ↔
      Holds M (wording D x) (bindVar y v₆) := by
  unfold wordTest
  rw [d.index_iff m]
  by_cases b : ∃ ψ, indexAt D x = indexOf ψ
  · obtain ⟨ψ,e⟩ := b
    rw [wording_at e,e,d.test_iff m a v i]
    simp
  simp only [b,false_and,not_false_eq_true,true_and,false_or,wording,dite_eq_right]
  rfl

theorem Window.document_iff (d : Window D U) (m : ModelsZF D) (a : M ∈ U) (v : InModel M v₆) :
    document D U M (indexAt D x) (Language.tuple v₆) (v₆ 0) y ↔
      NamesOne M ((alphabet D).naming x) v₆ y := by
  have e (b) (i : b ∈ M) :
      uniqueAt M (wordTest D U M (indexAt D x) (Language.tuple v₆) (v₆ 0)) b ↔
        uniqueAt M (fun c => Holds M (wording D x) (bindVar c v₆)) b := by
    unfold uniqueAt
    refine and_congr (d.word_iff m a v i) (forall_congr' fun c => forall_congr' fun h => ?_)
    rw [d.word_iff m a v h]
  obtain ⟨u,h⟩ := guaranteed_total (wording D x) v
  unfold document assignOne
  have f : (∃ b ∈ M, uniqueAt M (wordTest D U M (indexAt D x) (Language.tuple v₆) (v₆ 0)) b)
      ↔ ∃ b ∈ M, uniqueAt M (fun c => Holds M (wording D x) (bindVar c v₆)) b :=
    exists_congr fun _ => and_congr_right (e _)
  rw [f]

  constructor
  · rintro ⟨i,l⟩
    rw [e _ i] at l
    have g := (h.2.2 _ i).mp (guaranteed_iff.mpr l)
    rw [g]
    exact h
  intro r
  have i := r.2.1
  refine ⟨i,?_⟩
  rw [e _ i]
  exact guaranteed_iff.mp ((r.2.2 _ i).mpr rfl)
end
end VerificationMaster.Goldberg
