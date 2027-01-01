import Erdos1183.CleanEvent

/-!
A bad outgoing level above the original one must have had a first
live activation at a definite height. That height is found even if
the currently tested copy is the activating test itself.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {s J i n d : ℕ} {R : ℝ} {ι : Type*} {κ : ℕ → ℕ → Type*}

namespace Epoch

def rises (p : Epoch s κ) (J i : ℕ) (R : ℝ) (d : ℕ) :=
  (p.incoming J i R d).level = group i ∧
    (p.later i R d).promotes (p.incoming J i R d)

theorem activation {p : Epoch s κ} (hi : 0 < i)
    (h : group i < (p.incoming J i R n).level) :
    ∃ d < n, p.rises J i R d := by
  induction n with
  | zero => exact False.elim ((lt_irrefl _) h)
  | succ n ih =>
    let q := p.incoming J i R n
    let g := p.later i R n
    rcases (p.incoming_levels hi J n R).1.eq_or_lt with he|hl
    · refine ⟨n,Nat.lt_succ_self _,he.symm,?_⟩
      rw [p.incoming_step] at h
      change group i < (g.evolve q).level at h
      change group i = q.level at he
      by_cases hr : g.refresh q
      · rw [g.evolve_refresh hr] at h
        change group i < g.last at h
        exact hr.resolve_left (by omega)
      rw [g.evolve_erase hr] at h
      exact False.elim (h.ne he)
    obtain ⟨d,hd,hr⟩ := ih hl
    exact ⟨d,by omega,hr⟩

end Epoch

namespace Event

variable (r : Event s ι κ)

def height (d : ℕ) := r.i+(d+1)

def activated (d : ℕ) :=
  {x | x ∈ r.bad ∧ (r.sample x).rises r.J r.i r.R d}

theorem height_le (hd : d < r.age) : r.height d ≤ r.t := by
  unfold age at hd
  unfold height
  omega

theorem height_ge (d : ℕ) : r.i ≤ r.height d := Nat.le_add_right _ _

theorem activation (ha : r.actual) (hh : group r.i < r.h) {x : ι → Bool}
    (hx : x ∈ r.bad) : ∃ d ∈ range r.age, x ∈ r.activated d := by
  rw [← (r.status ha hx).1] at hh
  obtain ⟨d,hd,he⟩ := Epoch.activation r.scale.large.1 hh
  exact ⟨d,mem_range.mpr hd,hx,he⟩

theorem activation_live {x : ι → Bool} (hx : x ∈ r.activated d) :
    r.height d ≤ 2*r.i ∧ group (r.height d) = group r.i+1 := by
  have he : r.height d ≤ r.i + Schedule.live r.i := of_decide_eq_true hx.2.2.2.1
  have hl : ( (r.sample x).incoming r.J r.i r.R d).level < group (r.height d) := hx.2.2.1
  rw [hx.2.1] at hl
  exact ⟨he.trans r.scale.large.live_le,le_antisymm (live_width he) hl⟩

theorem following (hd : d < r.age) (x : ι → Bool) :
    r.terminal x =
      run (((r.sample x).later r.i r.R d).evolve ((r.sample x).incoming r.J r.i r.R d))
        ((r.sample x).span r.i r.R (r.height d + 1) (r.t-r.height d)) := by
  have he : r.age = (d+1)+(r.t-r.height d) := by unfold age height at *; omega
  have hh : r.i+1+(d+1) = r.height d + 1 := by unfold height; omega
  rw [terminal,he,Epoch.incoming,Epoch.span_add,run_append,hh,← Epoch.incoming_step]
  rfl

end Event
end
end Erdos1183.Near.Schedule
