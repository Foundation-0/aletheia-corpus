import Erdos1183.GrowthLocal

/-! The short-increment estimate adds along arbitrarily many steps.
Use a relative comparison at the initial height for whole groups. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def SmoothFrom (x : ℕ) :=
  ∀ i ≥ x, mass (i+1)*unit i ≤ mass i*unit i+mass i

theorem smooth : ∀ᶠ x in atTop, SmoothFrom x := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 small_growth
  filter_upwards [eventually_ge_atTop b] with x h
  exact fun _ hi => hb _ (h.trans hi)

theorem SmoothFrom.mono (h : SmoothFrom x) (he : x ≤ y) : SmoothFrom y :=
  fun _ hi => h _ (he.trans hi)

theorem SmoothFrom.increment (h : SmoothFrom x) (he : x ≤ y) :
    (mass y-mass x)*unit x ≤ (y-x)*mass y := by
  induction y,he using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have hh := h y hy
    have hg := mass_mono hy
    have ht : mass y ≤ mass (y+1) := mass_mono (Nat.le_succ _)
    have hu : (mass (y+1)-mass y)*unit x ≤ mass y := by
      refine (Nat.mul_le_mul_left _ (unit_mono hy)).trans ?_
      rw [Nat.sub_mul]
      omega
    rw [show y.succ-x = y-x+1 by omega,show mass y.succ-mass x =
      (mass y-mass x)+(mass (y+1)-mass y) by change mass (y+1)-_ = _; omega,
      add_mul,add_mul,one_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ ht)) (hu.trans ht)

theorem SmoothFrom.short (h : SmoothFrom x) (he : x ≤ y)
    (hw : 2*(y-x) ≤ unit x) : mass y ≤ 2*mass x := by
  have h1 := h.increment he
  have h2 := Nat.mul_le_mul_right (mass y) hw
  have h3 := mass_mono he
  rw [Nat.sub_mul] at h1
  apply Nat.le_of_mul_le_mul_right _ (unit_pos x)
  have h4 : mass y*unit x ≤ (y-x)*mass y + mass x*unit x := by omega
  linarith only [h2,h4]

theorem SmoothFrom.charge (h : SmoothFrom x) (he : x ≤ y)
    (hw : 2*(y-x) ≤ unit x) :
    (mass y-mass x)*unit x ≤ 2*(y-x)*mass x := by
  rw [mul_comm 2,mul_assoc]
  exact (h.increment he).trans (Nat.mul_le_mul_left _ (h.short he hw))

end
end Erdos1183.Growth
