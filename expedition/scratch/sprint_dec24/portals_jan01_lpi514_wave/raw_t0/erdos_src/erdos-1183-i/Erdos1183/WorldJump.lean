import Erdos1183.WorldProjection
import Erdos1183.WorldToll
import Erdos1183.WorldArchive
import Erdos1183.WorldReport

/-! Full forward and backward conclusions of a successful round.
Trimming does not change the independent reference bank. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B : ℕ} {α β : Type*} [Fintype α] {R : α → Record} {μ ν ρ : Law α} {c : ℝ}
def packedFintype {κ : ℕ → ℕ → Type*} [∀ u l, Fintype (κ u l)]
    (round : Round α β κ) : Fintype round.Space := inferInstance

scoped instance (priority := high) finiteStore (P : World) (J : ℕ) (S L : Finset ℕ)
    (R : α → Record) : Fintype (P.task J S L R).Space :=
  packedFintype (P.task J S L R)

namespace Batch
variable {η : Law (P.task J S L R).Space}
variable (v : P.Batch J S L)
include v

theorem jump (hb : B ≤ J) (h : (P.task J S L R).done μ η)
    (ha : P.Against S A B R μ ν c) :
    P.Against S A B (P.ink J S L R) η ((P.task J S L R).raw.independent ν) (c + toll J) := by
  apply against_nonempty
  intro T ht hn
  have hv := h.upper (v.limits R) (w := P.asked ht) (v := fun _ => T.card)
    (ha _ ht) (Real.exp_pos _).le (fun _ _ _ => asked_size _ _ ht)
  have hq : Real.exp (((P.task J S L R).slots.map
      (((P.task J S L R).code μ).payment (fun _ => T.card))).sum) *
      Real.exp (c*T.card) ≤ Real.exp ((c+toll J)*T.card) := by
    rw [← Real.exp_add,add_mul,add_comm _ (c*(T.card:ℝ))]
    exact Real.exp_le_exp.mpr (add_le_add le_rfl (v.payment R μ hn))
  intro f hf
  exact (hv.bound hq) f (fun x y he => hf _ _ (trace_closed (P := P) (L := L) (A := A) (R := R) (ht := ht) (w := x) (w' := y) hb he))

theorem preserve (h : (P.task J S L R).done μ η)
    (hl : ∀ x, 0 < μ.mass x → (R x).Legal P S) (x) (hx : 0 < η.mass x) :
    0 < μ.mass x.1 ∧ (P.ink J S L R x).Legal P S ∧
    ∀ z : P.Item S L, (P.ink J S L R x).Holds P z.val (nextEpoch J) := by
  obtain ⟨hp,hh⟩ := h.2 x hx
  refine ⟨hp,ink_legal (hl _ hp),fun z => ink_holds v (hl _ hp) z ?_⟩
  rw [← finish_at]
  exact (hh z).1

end Batch
end World
end
end Erdos1183
