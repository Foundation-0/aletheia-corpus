import Erdos1183.CleanJointBackground

/-!
Two successful fillings of the same unobserved table agree on all
the core signs, including any occurrence of those signs outside
the core. Every remaining eligible site then forces its final bit.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable [DecidableEq ι]

def off (p : Pins ι Y) (H K : Finset ℕ) (i J : ℕ) (f f' : ι → Bool) :=
  ∀ v ∉ H.image (key p K i J), f v = f' v

private theorem xor_only {a b c d e : Bool} (h : (a ^^ b ^^ d) = (a ^^ c ^^ e)) :
    (b = c ↔ d = e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

namespace Combined
variable (h : Combined P S H K A B D U i J g)
    (hv : p.Valid P S A B D U U) (he : off p H K i J f f')
include h hv he

theorem static : stable p i J f f' := by
  intro z hs ht
  apply he
  intro hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  by_cases hk : y ∈ K
  · rw [key,ite_eq_left hk] at hs
    exact hs (hv.signs.tag _ h.start (h.seen.trans_le h.stop) _ (h.legal hy)).1
  rw [key,ite_eq_right hk] at ht
  exact ht (hv.trials.tag J h.low h.bound _ le_rfl _ (h.legal hy)).1

theorem same_last (hx : x ∈ K) :
    f (p.trial J (group J) x) = f' (p.trial J (group J) x) := by
  apply he
  intro hz
  obtain ⟨y,hy,hyx⟩ := mem_image.mp hz
  by_cases hk : y ∈ K
  · rw [key,ite_eq_left hk] at hyx
    exact h.last_sign hv hy (h.kept hx) hyx
  rw [key,ite_eq_right hk] at hyx
  exact hk ((h.last_inj hv hy (h.kept hx) hyx).symm ▸ hx)

variable [Fintype ι] (hd : p.Decoded P S A B D U U r a b read)
    (hh : ∀ x ∈ H, (read f).shift P g U x = (read f').shift P g U x)
include hd hh

theorem balance (hx : x ∈ H) :
    f (p.sign i x) = f' (p.sign i x) ↔
      (pending P J x (read f) && f (p.trial J (group J) x)) =
        (pending P J x (read f) && f' (p.trial J (group J) x)) := by
  have ha := hh x hx
  have hn := h.static hv he
  have hm := h.seen.trans_le h.stop
  rw [h.split (read f),h.split (read f'),h.still hd hv hx hn,
    hd.sign _ _ h.start hm _ (h.legal hx),hd.sign _ _ h.start hm _ (h.legal hx),
    pending_last,pending_last,← h.unchanged_pending hd hv hx hn,
    hd.trial _ _ h.low h.bound _ le_rfl _ (h.legal hx),
    hd.trial _ _ h.low h.bound _ le_rfl _ (h.legal hx)] at ha
  exact xor_only ha

theorem locked (hx : x ∈ K) : f (p.sign i x) = f' (p.sign i x) :=
  (h.balance hv he hd hh (h.kept hx)).mpr (by rw [h.same_last hv he hx])

theorem all_signs (hx : x ∈ H) : f (p.sign i x) = f' (p.sign i x) := by
  by_cases hs : p.sign i x ∈ H.image (key p K i J)
  · obtain ⟨y,hy,hyx⟩ := mem_image.mp hs
    by_cases hk : y ∈ K
    · rw [key,ite_eq_left hk] at hyx
      rw [← hyx]
      exact h.locked hv he hd hh hk
    rw [key,ite_eq_right hk] at hyx
    exact False.elim (h.last_sign hv hx hy hyx.symm)
  exact he _ hs

theorem all_eligible (hx : x ∈ H) (hp : x ∈ K ∨ pending P J x (read f) = true) :
    f (key p K i J x) = f' (key p K i J x) := by
  have hh' := h.all_signs hv he hd hh hx
  rw [key]
  split
  · exact hh'
  rename_i hn
  have hk := (h.balance hv he hd hh hx).mp hh'
  rwa [hp.resolve_left hn,Bool.true_and,Bool.true_and] at hk

end Combined

end
end Erdos1183.World.Scan
