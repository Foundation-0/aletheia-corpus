import Erdos1183.TreeCrossMenu
import Erdos1183.TerminalLocalStep

/-! Price both orderings of the stopping secondary. The short
secondary uses the small-step exclusion whenever it survives. -/

namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Terminal.Giant Tree.Compare
open scoped Classical BigOperators
noncomputable section

variable {H B τ C D L N n j r q i M : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U Y : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {v p u : RunRow} {R : Recipe} {γ : Type*} {W : ℤ → γ}

namespace Cross

variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)
    (a : LocalQuery A n R)

def enough (E : Set Ω) (X : Ω → Finset ℕ) (W : ℤ → γ) (R : Recipe) (u : RunRow) :=
  ∀ ω ∈ E, ∀ j, u.sites j ⊆ X ω → Ranked W u (R.b/128) j

include h z a

theorem main_rank (hi : i ∈ R.bands) (hv : (R.plan i).Main v) :
    enough E X (fullRead P (idx n-C)) R v :=
  fun _ hω _ hj => z.ranked h (z.allowed a hi hv.1) (a.span hi hv.1) a.rate hω hj

theorem side_rank (hb : R.b = lg n/A.heavy.A) (ht : Test R i M v u) :
    enough E X (fullRead P (idx n-C)) R u := by
  intro ω hω j hj
  have hs : row (u.base+j) u.step (2*(lg n/A.heavy.A)) ⊆ X ω := by
    rw [← hb,← ht.side]
    exact hj
  have hh : P.book.D (idx n-C) ≤ u.step := by
    have hp : 0 < 2^wAt n := by positivity
    exact (Nat.le_mul_of_pos_left _ hp).trans ((Nat.le_mul_of_pos_left _ hp).trans
      ((z.start P.kit).trans (h.tiny ω hω u.step ht.pos _ hs)))
  exact z.ranked h hh (a.below ht.band ht.step) a.rate hω hj

theorem one (hi : i ∈ R.bands) (hv : (R.plan i).Main v)
    (hl : R.floor i ≤ M) (hu : M < R.limit i)
    (hp : p.gaps ≤ v.gaps) (hw : u.gaps ≤ v.gaps)
    (hr : enough E X (fullRead P (idx n-C)) R p)
    (hs : enough E X (fullRead P (idx n-C)) R u) :
    Costs μ E (bill D (F.c+3) n) (4*(M+2))
      (fun ω => price R (fullRead P (idx n-C)) M v p u (X ω)) := by
  have hx : Bits v.gaps (rowBits n) := z.codes.sub (by have := a.vmax hv; omega)
  have hd : Bits (jointOffsets v p u).card (rowPool n) :=
    (jointOffsets_bits hx (hx.sub hp) (hx.sub hw)).mono
      (by unfold rowPool Layout.poolCost rowBits; omega)
  have hg : v.gaps+1+increment A n ≤ v.gaps+R.b/64 := by
    rw [increment.eq]
    have := z.len
    have := a.rate
    omega
  have hb : max M (R.floor i) ≤ M+1 := by omega
  refine (z.local_tariff h a hi hv hu).together (h := R.b/128) hd hg hb ?_
  intro ω hω j hj
  have h' := (mem_success.mp hj).2
  exact ⟨hr ω hω j (h' p (by simp)),hs ω hω j (h' u (by simp))⟩


theorem pair (hb : R.b = lg n/A.heavy.A) (ht : Test R i M v u) :
    Costs μ E (bill D (F.c+3) n) (n^8)
      (fun ω => paid R (fullRead P (idx n-C)) M v u (X ω)) := by
  have hl : u.gaps ≤ v.gaps := ht.side.le.trans ht.main.2.1
  have hp := main_rank h z a ht.band ht.main
  have hq := side_rank h z a hb ht
  have he := one h z a ht.band ht.main ht.low ht.high le_rfl hl hp hq
  have hf := one h z a ht.band ht.main ht.low ht.high hl le_rfl hq hp
  apply (he.both hf).raise
  have hh := z.large
  have hx := a.max_start ht.band ht.high
  have hs : 32 ≤ n^2 := hh.trans (Nat.le_self_pow (by decide) _)
  have hm : 16*n^2 ≤ n^3 := by
    rw [show n^3 = n*n^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans (by omega : _ ≤ n^3) (Nat.pow_le_pow_right (by omega) (by decide))

end Cross

theorem Trial.extra (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n) :
    Costs μ E (bill D (F.c+3) n) (allowance F n) (fun ω =>
      h.t.stop.plan.Extra P.kit P.top (X ω)) := by
  have a := z.heavy_query h
  refine Cross.collect (W := fullRead P (idx n-C)) z.large h.box.size h.subset a
    (lt_of_lt_of_le (by decide) z.len) z.fit ?_
  exact fun _ _ _ _ => Cross.pair h z a rfl

end
end Erdos1183.World

