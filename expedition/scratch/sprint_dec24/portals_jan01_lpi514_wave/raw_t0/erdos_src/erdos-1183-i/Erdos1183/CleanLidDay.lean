import Erdos1183.CleanLidPast
import Erdos1183.CleanLidFinal
import Erdos1183.WorldDay
import Erdos1183.WorldJump

/-!
The deterministic protection invariant in the physical day
schedule. The sign count and the correction cutoff move
independently until the ordinary sweep closes the day.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n C D : ℕ} {Q : Record}
    {Ω : Type*} {K : Type} {R : Ω → Record}

theorem oldSigns_day (P : World) (n : ℕ) : OldSigns P (P.beginSign n) (P.day n) := by
  cases n with
  | zero => exact oldSigns_initial P _
  | succ n => exact oldSigns_succ P (P.day n)

structure Guards (P : World) (S : Finset ℕ) (C D J : ℕ) (Q : Record) : Prop where
  legal : Q.Legal P S
  quiet : Q.Quiet P D
  seals : Seals P S D Q
  past : Past P S C J Q

namespace Guards

theorem initial (C : ℕ) (h : Q.Legal P S) (hq : Q.Quiet P (P.B+1)) :
    Guards P S C (P.beginSign 0) (P.day 0) Q :=
  ⟨h,hq,Seals.initial P S Q,Past.initial P S C Q⟩

theorem stitch (a : P.Partition S (slab J) K) (hj : epoch P.B J = J)
    {f : K → Record}
    (h : ∀ k, Guards P (a.part k) C (assign J) (nextEpoch J) (f k)) :
    Guards P S C (assign J) (nextEpoch J) (a.stitch f) := by
  have hp : P.B < J := hj ▸ epoch_gt P.B J
  exact ⟨a.legal (covers_signs hp) (fun k => (h k).quiet) (fun k => (h k).legal),
    a.quiet (fun k => (h k).quiet),
    Seals.stitch a (covers_signs hp) (fun k => (h k).seals),
    Past.stitch a (fun k => (h k).past)⟩

theorem join (a : P.Partition S (slab (P.day n)) K) {α : K → Type}
    (F : ∀ k, α k → Record) (z : ∀ k, α k)
    (h : ∀ k, Guards P (a.part k) C (P.beginSign (n+1)) (P.day (n+1)) (F k (z k))) :
    Guards P S C (P.beginSign (n+1)) (P.day (n+1)) (a.join F z) :=
  stitch a (epoch_first ..) (f := fun k => F k (z k)) h

theorem sign_step [Fintype Ω] {μ : Law Ω} {κ : Ω → Law (P.Signs S D → Bool)}
    (hi : P.beginSign n ≤ D)
    (h : ∀ x, 0 < μ.mass x → Guards P S C D (P.day n) (R x))
    (hd : P.Draw S D R μ κ) (a) (ha : 0 < (μ.step κ).mass a) :
    Guards P S C (D+1) (P.day n) (P.put S D R a) := by
  have hh := h a.1 (step_support ha).1
  refine ⟨addSign_legal hh.legal,?_,Seals.draw (fun x hx => (h x hx).seals) hd a ha,
    hh.past.sign_step (oldSigns_day P n) hi a.2⟩
  intro j hj x
  have he := (P.begin_early n).trans_le hi
  exact (addSign_old (by omega : j ≠ D)).trans (hh.quiet j (by omega) x)

end Guards
end
end Erdos1183.World.Lid
