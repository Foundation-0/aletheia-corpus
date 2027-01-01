import Erdos1183.TreeSite

/-! One high-ideal inequality plus a projected branch yields the
complete local score payment for the prescribed expansion. -/

namespace Erdos1183.Tree.Dyadic.Site
open Finset Nest Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {V β κ Ω γ U : Type*} [DecidableEq γ]
    {S : Words.System V β κ Ω} {v : V} {ω : Ω}
    {tag : ℕ → ℕ → γ} {name : ℕ → Tile → V}
    {cover : ℕ → ℕ → Tile → Prop} {fail : ℕ → Tile → Prop}
    {K d : ℕ} {C cross : ℝ}
    (s : Site P wt)

def High (fail : ℕ → Tile → Prop) (cover : ℕ → ℕ → Tile → Prop) (C cross : ℝ) : Prop :=
  ∀ o ∈ s.proposed.origins, ∀ k < s.q.a/4,
    let covered := (s.step fail cover).covered o k
    (P.copies:ℝ) * (highOutside (HighFamily (P.subwt wt) s.win.hcut) covered).card ≤
      cross + C * ((uncovered (P.subwt wt) s.J.entry covered : ℝ) +
        Rate.error (P.length wt) * P.length wt)

theorem combine {a b c z n q : ℝ} (hh : a ≤ z + c*(q+n))
    (hb : b ≤ n) (hq : 0 ≤ q) : a+b ≤ z + (c+1)*(q+n) := by
  linarith only [hh,hb,hq]

theorem paid (h : s.Projected S v name tag K) (hp : ¬ S.fails (d+1) v ω)
    (hh : s.High (fun o T => S.fails d (name o T) ω) cover C cross)
    (label : ℕ → ℕ → Tile → U) :
    ((s.step (fun o T => S.fails d (name o T) ω) cover).run label).Paid wt
      (Rate.error (P.length wt)) (C+1) cross := by
  let f := fun o T => S.fails d (name o T) ω
  let B := s.step f cover
  have hl := s.win.cheap (P.subwt_pos s.pos) s.hit
  intro o ho k hk
  have hk' : k < s.q.a/4 := mem_range.mp hk
  have h₁ := s.skipped (cover := cover) h hp ho hk'
  have h₂ := low_bits s.q.reserve s.q.positive s.carry (le_rfl : 2^s.q.r ≤ 2^s.q.r) s.q.scale
  have hr := low_price h₁ h₂
  have h₃ := outside_bound ((B.run label).sub o ho k hk) (fun t _ => hl t)
  have h₄ := Nat.mul_le_mul_left P.copies h₃
  rw [Nat.mul_add,← Nat.mul_assoc] at h₄
  have hw := hh o ho k hk'
  have hz := combine hw hr (Nat.cast_nonneg _)
  exact le_trans (by exact_mod_cast h₄) hz

end Erdos1183.Tree.Dyadic.Site

