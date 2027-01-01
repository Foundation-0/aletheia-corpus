import Erdos1183.TreeVerified
import Erdos1183.TerminalRecipeGrid

/-! The conic grid tests yield both incompatible-item estimates.
Only scales from the first band upwards are needed. In the incoming
factor, a forbidden short flat would lie in a single tested copy. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H Q K V C D k : ℕ} {v : Kit H} {S : Finset ℕ}
    {u : BandPlan H R.B R.F.c P}

structure View (R : Board α β κ Ω ι) (u : BandPlan H R.B R.F.c P) (v : Kit H)
    (m : ℕ) (S : Finset ℕ) (s : Tree.Stage α) : Prop where
  length : P.N = s.P.length R.wt
  actual : s.P.places R.wt ⊆ S
  padded : Padded s.P R.wt (v.book.D u.top) u.K
  few : Few v.book m u.e s.P R.wt u.labels
  tiny : ∀ t ∈ s.P.shifts R.wt, Many.SmallFree
    (Dyadic.colour R.word R.color (s.P.base+t) (s.P.length R.wt)) P.b (2^P.lower)

namespace View
variable (t : View R u v m S s)
include t

theorem shifts (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) :
    (s.P.shifts R.wt).card ≤ 2^u.g :=
  (shift_bound hg hp hz (u.hidden.trans u.exact_le) (t.length ▸ u.enough)
    (t.length ▸ u.small) u.positive t.padded t.few).trans u.names

theorem node (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hb : P.GridBudget K V C D u.g k)
    (hc : CubeFree (Dyadic.colour R.word R.color s.P.base (s.P.length R.wt)) k)
    (ht : ∀ i ∈ P.bands, P.GridTests i K V (v.book.W m u.e) S) : AtNode R u v m S s := by
  refine ⟨t.length,t.actual,t.padded,t.few,t.tiny,?_⟩
  intro i hi
  exact u.valid.directions hb u.reach (ht i hi) t.actual R.pos hp.reached.feasible hc
    (t.shifts hg hp hz)

omit t in
theorem place {x : ℕ} (hx : x ∈ s.P.shifts R.wt) : s.P.base+x ∈ s.P.places R.wt := by
  have h₀ : 0 ∈ s.P.levels R.wt :=
    mem_image.mpr ⟨_,trace_empty _,by simp [weight]⟩
  exact Nat.add_zero _ ▸ Node.place hx h₀

theorem floor (hp : R.Pending e₀ L s) {d : ℕ} (hd : 0 < d)
    {Y : Finset ↥s.P.carry} (hy : Flat (s.P.carrywt R.wt) d Y) (hb : P.b ≤ Y.card) :
    P.lower ≤ Nat.log 2 d := by
  refine Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) ?_
  by_contra! he
  let x := weight (s.P.carrywt R.wt) (predSet Y)
  have h₀ : x ∈ s.P.shifts R.wt := Node.carry_mem _ hy.pred_cube.bottom
  apply he.not_ge
  refine t.tiny _ h₀ d hd (s.P.base+x) ?_
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  have hxy : x+j*d ∈ s.P.shifts R.wt := by
    obtain ⟨I,_,_,hi,hI⟩ := hy.pred_cube.site
      (mem_row.mpr ⟨j,hj.trans hb,show x+j*d=x+j*d from rfl⟩)
    exact hI ▸ Node.carry_mem I hi
  have hl : j*d < s.P.length R.wt := by
    refine (Nat.mul_lt_mul_of_le_of_lt (by omega : j ≤ 2*P.b) he ?_).trans_le
      (u.tiny.trans_eq t.length)
    exact Nat.mul_pos (by decide) u.valid.positive
  have hz := (mem_filter.mp (hp.reached.feasible.homogeneous (place hxy))).2
  rw [← Nat.add_assoc] at hz
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr hl,rfl⟩,hz⟩

theorem incoming (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hb : P.GridBudget K V C D u.g k)
    (ht : ∀ i ≥ P.lower, P.GridTests i K V (v.book.W m u.e) S) :
    ∀ d, 0 < d → AntichainBound (s.P.carrywt R.wt) d P.Q P.h P.b P.p := by
  have hσ : (s.P.shifts R.wt).card ≤ 2^(D+u.g) :=
    (t.shifts hg hp hz).trans (Dyadic.two_mono (Nat.le_add_left _ _))
  have hs : SparseAnti (s.P.carrywt R.wt) (P.p+1) (D+u.g) := by
    refine SparseAnti.of_shifts (a := 0) hσ ?_
    intro I hi
    rw [zero_add]
    exact Node.carry_mem I hi
  have hm (I : Finset ↥s.P.carry) (hi : IsIdeal I) :
      s.P.base+weight (s.P.carrywt R.wt) I ∈ S :=
    t.actual (place (Node.carry_mem I hi))
  intro d hd Y hy hr
  have ht' := ht _ (t.floor hp hd hy hr)
  have hk : (P.plan (Nat.log 2 d)).Allowed d :=
    ⟨hd,(band_log hd).1.trans (Nat.le_mul_of_pos_left _ u.valid.pos),(band_log hd).2⟩
  exact u.valid.grid hb u.reach ht' hs hm _ hk Y hy
    (le_trans (by have := u.valid.flat;omega) hr)

end View
end
end Erdos1183.Tree.Compare.BandPlan
