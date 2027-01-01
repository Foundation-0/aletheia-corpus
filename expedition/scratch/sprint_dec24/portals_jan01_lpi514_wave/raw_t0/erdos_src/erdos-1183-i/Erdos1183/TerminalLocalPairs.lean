import Erdos1183.TerminalComparisons
import Erdos1183.TerminalLocalStep

/-! Fixed prices for all local pairs and for the arbitrary
secondary step. -/

namespace Erdos1183.World
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Giant
open scoped Classical
noncomputable section

variable {B D C n i d k j M N : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {P : World} {S U : Finset ℕ} {v p u : RunRow} {ω : Ω} {R : Recipe}

namespace RowRoom
variable (z : RowRoom A D C P.H P.B n) (h : Trial A P S U N C n μ E X)
variable (a : LocalQuery A n R)

include z a

theorem bonus : 1+increment A n ≤ R.b/64 := by
  rw [increment.eq]
  have := z.len
  have := a.rate
  omega

theorem triple_pool (hv : (R.plan i).Main v)
    (hp : p.gaps ≤ v.gaps) (hu : u.gaps ≤ v.gaps) :
    Bits (jointOffsets v p u).card (rowPool n) := by
  have hx : v.gaps ≤ Run.volume n := by have := a.vmax hv;omega
  have hh := z.codes.sub hx
  refine (jointOffsets_bits hh (hh.sub hp) (hh.sub hu)).mono ?_
  unfold rowPool Layout.poolCost rowBits
  omega

include h

theorem paired (hi : i ∈ R.bands) (hv : (R.plan i).Main v) (hl : R.floor i ≤ M)
    (hm : M < R.limit i) (he : Eligible (R.plan i) v p u) :
    Costs μ E (bill D (F.c+3) n) (4*(M+2))
      (fun ω => Paired (R.plan i) v p u M (fullRead P (idx n-C)) (X ω)) := by
  obtain ⟨hp,hu,_,_,hp',hu'⟩ := he
  have hw : v.gaps+1+increment A n ≤ (R.plan i).threshold v.gaps := by
    change _ ≤ v.gaps+R.b/64
    have := z.bonus a
    omega
  have ht := z.local_tariff h a hi hv hm
  refine ht.together (h := R.b/128) (z.triple_pool a hv hp' hu') hw (by omega) ?_
  intro ω hω j hj
  have hx := (mem_success.mp hj).2
  exact ⟨z.ranked h (z.allowed a hi hp) (a.span hi hp) a.rate hω (hx p (by simp)),
    z.ranked h (z.allowed a hi hu) (a.span hi hu) a.rate hω (hx u (by simp))⟩

theorem across (hi : i ∈ R.bands) (hv : (R.plan i).Main v) (hl : R.floor i ≤ M)
    (hm : M < R.limit i) (he : (R.plan i).ratio*(R.plan i).d ≤ p.step ∧ p.gaps = 2*(R.plan i).b) :
    Costs μ E (bill D (F.c+3) n) (4*(M+2))
      (fun ω => Across (R.plan i) v p M (X ω)) := by
  let e := exacted (epoch P.B (idx n-C))
  have hh := h.t.good _ h.t.fresh h.t.before
  have hr : Reach e (R.F^200) := by
    rw [a.power]
    exact h.t.active.plan.reach
  have hs : Growth.rank (padAt n)+1 ≤ R.F := by
    rw [a.power]
    exact h.t.active.plan.slots
  have hd : R.N^2 ≤ P.book.D (padAt n) := by
    apply Recipe.place_bound (B := B) P.kit a.valid.node hh.level
    rw [a.length]
    exact hh.enough
  have hal : ∀ ω ∈ E, AliasBound (P.book.W P.top e) (X ω) (P.book.D (padAt n)) :=
    fun ω hω => Recipe.alias_bound (h.truncated ω hω) (Subset.refl _)
  have hp : p.gaps ≤ v.gaps := he.2.le.trans hv.2.1
  have hu : p.gaps ≤ Run.volume n := hp.trans (by have := a.vmax hv;omega)
  have hb : 0 < R.b := lt_of_lt_of_le (lt_of_lt_of_le (by decide) z.len) a.rate
  refine a.valid.transverse (z := P.kit) hi hh.level hh.exact_le hr hs hd hal hv he.2 he.1 hl
    (z.local_tariff h a hi hv hm) (by omega) (z.triple_pool a hv le_rfl hp)
    (z.bonus a) ?_ ?_
  · intro ω hω j hx
    exact z.ranked h (z.allowed a hi hv.1) (a.span hi hv.1) a.rate hω hx
  intro ω hω j hx
  exact z.half h (z.crossed a hi he.1) hu he.2 hb hω hx

end RowRoom
end
end Erdos1183.World
