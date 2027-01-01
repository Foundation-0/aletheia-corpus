import Erdos1183.WorldRetoss
import Erdos1183.WorldCutout

/-! A row test on any finite set of distinct refined letters.
The inequality with no allowed erasures is also useful at the
final observation, arbitrarily far past the birth of the row. -/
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
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

def hits {τ : Type*} (R : τ → Record) (P : World) (i x u : ℕ) :=
  {a | (R a).mask P u x (group i) = true}

def multiplier {τ : Type*} (R : τ → Record) (P : World) (i : ℕ) (H I : Finset ℕ) (a : τ) :=
  ∏ x ∈ H, (1 + ∑ u ∈ I, ind (hits R P i x u) a)

variable [Fintype ι] [DecidableEq ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (h : Span P i g A B D)
    (hs : H ⊆ S) (hu : Set.InjOn (P.refined i) ↑H)
    (ht : ∀ u ∈ I, i ≤ u ∧ u < U)

include hv h hs hu in
omit [Fintype ι] [DecidableEq ι] in
theorem inject : Set.InjOn (p.sign i) ↑H := by
  intro x hx y hy he
  have hg (z : ℕ) (hz : z ∈ H) : P.refined i (p.home (p.sign i z)) = P.refined i z :=
    (hv.signs.tag i h.start (h.seen.trans_le h.stop) z (hs hz)).2
  exact hu hx hy ((hg _ hx).symm.trans ((congrArg (P.refined i ∘ p.home) he).trans (hg _ hy)))

include hd hv h hs hu ht in
theorem read_bound :
    b.law.P {f | test P i g U H I w (read f)} ≤
      (1/2:ℝ)^H.card * b.law.E (multiplier read P i H I) := by
  have hp := h.seen.trans_le h.stop
  refine toss (inject hv h hs hu) (fun x hx => hd.fair i h.start hp x (hs hx))
    I (hits read P i) ?_
  intro f
  refine ⟨fun x => unsigned P i g U x (read f) ^^ w x,?_⟩
  intro f' hf x hx
  let z := renew (κ := fun _ : ι => Bool) (H.image (p.sign i)) f f'
  have he (v : ι) (hn : p.field v ≠ .sign i) : z v = f v := by
    apply renew_outside
    intro hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact hn (hv.signs.tag _ h.start hp y (hs hy)).1
  have hw : test P i g U H I w (read z) := hf
  rcases hw x hx with ha|⟨u,hm,hq⟩
  · left
    have h₁ : z (p.sign i x) = f' (p.sign i x) :=
      renew_inside (mem_image_of_mem _ hx) _ _
    rw [restore _ h.high h.seen,same_unsigned hd hv (hs hx) he h.stop,
      hd.sign z i h.start hp x (hs hx),h₁] at ha
    change f' (p.sign i x) = (_ ^^ w x)
    rw [← ha]
    cases unsigned P i g U x (read f) <;> cases f' (p.sign i x) <;> rfl
  right
  obtain ⟨hl,hh⟩ := ht u hm
  rw [same_mask hd hv (hs hx) he (h.high.trans_le hl) hh
    (group_mono (Nat.zero_lt_of_lt h.high) hl)] at hq
  exact ⟨u,hm,hq⟩

end Scan
end World
end
end Erdos1183
