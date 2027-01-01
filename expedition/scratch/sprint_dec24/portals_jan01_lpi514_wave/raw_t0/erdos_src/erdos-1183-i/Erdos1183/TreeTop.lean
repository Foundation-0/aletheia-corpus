import Erdos1183.TreeHorizon

/-! Quotient truncation after the far test. It applies also when
the common raw key uses a smaller exact range than the stopping
tests, and on the whole footprint of the node. -/

namespace Erdos1183.Tree.Remote
open Finset Terminal.Giant Growth Growth.Design Word Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L m e H c B i n x y Q : ℕ} {U : Layout} {p : Kit H}

structure Truncated (U : Layout) (m c : ℕ) (X : Finset ℕ) : Prop where
  same : ∀ x ∈ X, ∀ y ∈ X, ∀ e, U.W m e x = U.W m e y → U.Q c x = U.Q c y

theorem Truncated.gap {X : Finset ℕ} (h : Truncated U m c X)
    (hx : x ∈ X) (hy : y ∈ X) (he : U.W m e x = U.W m e y) :
    |(x:ℤ)-y| < U.D c :=
  lt_of_not_ge fun ha => Layout.Q_distinct ha (h.same _ hx _ hy e he)

theorem Truncated.lower {X : Finset ℕ} (h : Truncated U m c X) (hc : c ≤ m)
    (hx : x ∈ X) (hy : y ∈ X) (he : U.W m e x = U.W m e y) :
    U.W c e x = U.W c e y := by
  have hh := Layout.w_eq.mp he
  exact Layout.w_eq.mpr ⟨h.same _ hx _ hy e he,
    fun i hi hj => hh.raw i hi (hj.trans_le hc),
    fun i hi hj => hh.rough i hi (hj.trans_le hc),
    fun i hi hj => hh.fine i hi (hj.trans_le hc),
    fun i hi hj => hh.val i hi (hj.trans_le hc)⟩

theorem truncate (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global p m R.F.c) R.wt Q s ≤ R.cross s) (hc : R.F.c ≤ c)
    (hr : limit R.B (s.P.length R.wt) ≤ rank c) :
    Truncated p.book m c (s.P.footprint R.wt) := by
  have hclear := clear hg hz hp.unpaid
  constructor
  intro x hx y hy e he
  rcases le_total m c with hm|hm
  · exact p.book.Q_higher hm (Layout.w_eq.mp he).top
  apply Layout.upper he hm
  intro i hi hh
  have ht := Layout.mem_hidden.mp hi
  have hu := powerful (hr.trans (rank_mono hh))
  have hv : s.P.length R.wt ≤ mag i :=
    (Nat.le_self_pow (by unfold exponent;omega : exponent R.B ≠ 0) _).trans hu
  have hq : p.book.val i x = p.book.val i y := by
    by_contra hn
    have ha : Alias (openChannel p ht.2.2) (reading x y) := by
      apply (open_reads p ht.2.2).alias ((Layout.w_eq.mp he.symm).fine i
        (Nat.zero_le _) ht.1 (Nat.zero_le _))
      intro hd
      exact hn (Int.modEq_iff_dvd.mpr hd)
    have ho : Outer s.P R.wt (openChannel p ht.2.2) := ⟨x,hx,y,hy,ha⟩
    let j : ↥(p.book.hidden m R.F.c) :=
      ⟨i,Layout.mem_hidden.mpr ⟨ht.1,hc.trans hh,ht.2.2⟩⟩
    apply hclear j
    apply ho.tender R.pos (hp.reached.few.trans hv)
      (hv.trans (under_place p ht.2.2))
    change s.P.score*(s.P.copies:ℝ) ≤ credit i*(s.P.length R.wt:ℝ)
    exact_mod_cast Nat.mul_le_mul ((hp.healthy.trans hu).trans (credit_le _)) hp.reached.few
  rw [Layout.diff,hq,sub_self,mul_zero]

end
end Erdos1183.Tree.Remote


