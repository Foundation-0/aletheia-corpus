import Erdos1183.StockKeep
import Erdos1183.StockAll
import Erdos1183.WorldInduction

/-! Supply the inventory condition for every finite stage. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}
variable {C : ℕ}

theorem inspection (hc : P.Conditions C) (h : Ready P.B) : P.Inspection C := by
  intro S n _ hr α _ R μ hl hv
  have hb := Lid.batch hc.ready (epoch_first P.B n) hr
  have hg := (hc.ready.late _ (P.day_pos n)).1
  have he := hb.exacted_le (u := P.day n) le_rfl (P.day_mono (Nat.lt_succ_self n))
  apply keep (f := fun b => {a | ¬ fits P S (P.day n) b R a})
    (p := Levy.prune (P.day n)) (Real.exp_pos _).le hg.tiny
  · intro a ha hw
    exact passes h hb.fixed (hl a ha) (fun b => not_not.mp (hw b))
  · exact per_key hc hb hv h
  exact hg.total P.kit rfl hr ((Nat.zero_lt_of_lt (P.day_pos n)).trans_le hb.room)
    le_rfl he (Nat.zero_le _)

theorem build (hc : P.Conditions C) (h : Ready P.B) (ht : slab (P.day n) ≤ P.top)
    (S : Finset ℕ) : Nonempty (P.State S C (n+1)) :=
  hc.run (inspection hc h) ht S

theorem any_height {H : ℕ} (v : Kit H) (C : ℕ) :
    ∀ᶠ B in atTop, ∀ n, ∀ top ≥ slab (first B n), ∀ shift fast, ∀ S : Finset ℕ,
      ∃ P : World, P.B = B ∧ P.top = top ∧ P.shift = shift ∧ P.fast = fast ∧
        P.book = v.book ∧ P.Conditions C ∧ Nonempty (P.State S C (n+1)) := by
  filter_upwards [sufficient v,conditions v C,ready] with B hs hc hr
  intro n top ht shift fast S
  obtain ⟨P,hp,hq,hh,hf,hv⟩ := hs top shift fast
  subst B top
  exact ⟨P,rfl,rfl,hh,hf,hv,hc P rfl hv,build (hc P rfl hv) hr ht S⟩
end Stock
end World
end
end Erdos1183
