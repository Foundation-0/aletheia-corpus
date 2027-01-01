import Erdos1183.WorldSigns
import Erdos1183.WorldModel
import Erdos1183.WorldPaySign

/-! The post-sign sample simultaneously retains every earlier cutoff. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

def Presentation.sign (w : Presentation P S A B i U V R Ξ Y ι) (hi : A ≤ i) :
    Presentation P S A B (i+1) U V (P.put S i R) Ξ Y (ι ⊕ P.Signs S i) where
  source := augment w.source (fair _) id
  pins := w.pins.extend P S i
  frozen := w.frozen
  valid := w.valid.extend
  reserved ξ := ⟨(w.reserved ξ).pos,(w.reserved ξ).precise,
    (w.reserved ξ).rich,(w.reserved ξ).floor⟩
  decoded ξ y := (w.decoded ξ y).extend hi

theorem Presentation.sign_law [Fintype α] (w : Presentation P S A B i U V R Ξ Y ι)
    (hi : A ≤ i) :
    (w.sign hi).source.law = w.source.law.step (fun _ => (fair _).law) :=
  augment_law w.source (fair _) id (fair _).law (fun _ => rfl)
end World
end
end Erdos1183

namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}

def Model.sign {K : α → Law (P.Signs S i → Bool)} (m : P.Model S A B i U V R μ c)
    (hi : A ≤ i) (hk : P.Draw S i R μ K) :
    P.Model S A B (i+1) U V (P.put S i R) (μ.step K) (c + signFee i) where
  ext := m.ext
  old := m.old
  addr := m.addr ⊕ P.Signs S i
  display := m.display.sign hi
  against := by
    rw [Presentation.sign_law]
    exact hk.evolves hi m.against

end World
end
end Erdos1183
