import Erdos1183.TerminalAnchorSupport
import Erdos1183.CleanLidEvent

/-! Pay once on the footprint for all physical deficiencies and
all cap violations, at every requested height through the endpoint. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
open Terminal.Run
variable {C m₀ Q : ℕ} (v₀ : P.State S C (m₀+1))
    {X : v₀.sample → Finset ℕ} {E : Set v₀.sample}

theorem guarded {s : Record} {Y : Finset ℕ}
    (h : Lid.Window P S T m₀ l s) (hh : u < P.day (m₀+1))
    (hs : Y ⊆ T) (he : ∀ x ∈ Y, s.output P (P.day m₀) x = w) :
    Anchor.Guarded P S Y l u := by
  constructor
  · intro r hl hu hr hx
    apply h.full _ hl (hu.trans_lt hh) hr (fun j hj => hs (hx _ hj)) r.n le_rfl w
    intro j hj
    rw [he _ (hx _ hj),decide_eq_false (not_le.mpr hj),Bool.xor_false]
  intro r hl hu hr hd hx
  apply h.deficient _ hl ((hu.trans_lt hh).trans_le (P.begin_day _)) hr hd
    (fun j hj => hs (hx _ hj)) (r.n,r.n,w) (cut_iff.mpr ⟨le_rfl,le_rfl⟩)
  intro j hj
  simp [he _ (hx _ hj),cutBit,not_le.mpr hj]

theorem guard_price (hc : Lid.Available P.B C) (hd : 2*(d+1)+1 ≤ C) (hi : 5 ≤ l)
    (ht : T ⊆ S) (hh : u < P.day (m₀+1))
    (hs : ∀ a, X a ⊆ T) (he : ∀ a, ∀ x ∈ X a, (v₀.read a).output P (P.day m₀) x = w) :
    v₀.law.P {a | ¬ Anchor.Guarded P S (X a) l u} * 2^(2^(d*l):ℕ) ≤ T.card := by
  refine le_trans ?_ (Lid.Endpoint.window_price v₀ hc hd hi ht)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact v₀.law.P_mono (fun a ha h => ha (guarded h hh (hs a) (he a)))
end Barrier
end World
end
end Erdos1183
