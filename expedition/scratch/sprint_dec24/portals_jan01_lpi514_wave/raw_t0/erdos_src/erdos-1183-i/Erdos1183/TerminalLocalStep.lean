import Erdos1183.TerminalLocalQuery
import Erdos1183.TerminalLocalLetters

/-! A supported local primary fits both step cutoffs. The common
pruned tariff is available at the precise floor of its dyadic band. -/

namespace Erdos1183.World
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Giant
open scoped Classical
noncomputable section

variable {B D C n i d k j M N : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {P : World} {S U : Finset ℕ} {v : RunRow} {ω : Ω} {R : Recipe}

theorem LocalQuery.below (a : LocalQuery A n R) (hi : i ∈ R.bands)
    (hd : d < (R.plan i).ratio*(R.plan i).d) : d ≤ n^2 := by
  have hh : 2^R.gap ≤ R.F := Nat.pow_le_pow_right (by decide) a.gap
  have hr : R.F^2 ≤ R.N := (R.power (by decide : 2 ≤ 19)).trans (a.valid.strong hi)
  change d < 2^R.gap*2^i at hd
  calc
    d ≤ R.F*(R.F*R.N) := hd.le.trans (Nat.mul_le_mul hh
      ((a.valid.high hi).trans (Nat.mul_le_mul_right _ a.valid.unit)))
    _ = R.F^2*R.N := by ring
    _ ≤ R.N*R.N := Nat.mul_le_mul_right _ hr
    _ = n^2 := by rw [a.length,sq]

namespace RowRoom
variable (z : RowRoom A D C P.H P.B n) (h : Trial A P S U N C n μ E X)
variable (a : LocalQuery A n R)

include z a

theorem floor_cut : R.Q * P.book.D (idx n-C) ≤ 2^R.lower := by
  have hh : 0 < 2^wAt n := by positivity
  rw [a.lower]
  exact (Nat.mul_le_mul_right _ (a.valid.unit.trans_eq a.power)).trans
    ((Nat.le_mul_of_pos_left _ hh).trans (z.start P.kit))

theorem allowed (hi : i ∈ R.bands) (hd : (R.plan i).Allowed d) :
    P.book.D (idx n-C) ≤ d := by
  have hh := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (a.valid.mem_bands.mp hi).1).trans hd.2.1
  exact Nat.le_of_mul_le_mul_left ((z.floor_cut a).trans hh) a.valid.pos

theorem crossed (hi : i ∈ R.bands) (hd : (R.plan i).ratio*(R.plan i).d ≤ d) :
    P.book.D (idx n-C) ≤ d := by
  have hp : 0 < (R.plan i).ratio := Nat.pow_pos (by decide)
  exact (Nat.le_mul_of_pos_left _ a.valid.pos).trans ((z.floor_cut a).trans
    ((Nat.pow_le_pow_right (by decide) (a.valid.mem_bands.mp hi).1).trans
      ((Nat.le_mul_of_pos_left _ hp).trans hd)))

theorem floors (hi : i ∈ R.bands) (hv : (R.plan i).Main v)
    (hs : Anchor.Step P n (idx n-C) (idx n+3) j v.step) (M : ℕ) :
    Floors v (bill D (F.c+3) n) (max M (R.floor i)) j (wAt n) := by
  obtain ⟨_,hr,hc,_⟩ := z.mask _ hs.lo hs.hi
  refine ⟨z.size,(by have := a.vmax hv; exact le_trans (by omega : v.gaps+1 ≤ Run.volume n) z.ready),
    z.reserved.trans z.ready,?_,hr,hc⟩
  rw [← a.power]
  exact hv.1.2.2.le.trans ((a.valid.reach hi).trans (Nat.mul_le_mul_left _ (le_max_right ..)))

include h

theorem local_tariff (hi : i ∈ R.bands) (hv : (R.plan i).Main v) (hm : M < R.limit i) :
    LocalTariff μ E X U (Anchor.fair P (idx n-C)) (fullRead P (idx n-C)) v M
      (epoch P.B (idx n-C)) (rowLimit n) (bill D (F.c+3) n) R.F (rowTrial n)
      (max M (R.floor i)) (rowPool n) (increment A n) := by
  have hl := z.len
  have hs := a.room hv
  have hu := a.span hi hv.1
  obtain ⟨j,hj⟩ := z.locate (z.allowed a hi hv.1) hu
  obtain ⟨hr,_,_,hd⟩ := z.mask j hj.lo hj.hi
  have hM := a.start_step hv.1 hm
  have hy : 0 < max M (R.floor i) := (a.valid.tiny_pos hi).trans_le (le_max_right ..)
  have h₀ : 0 < v.gaps := by omega
  have h₁ : v.gaps ≤ Run.volume n := by have := a.vmax hv; omega
  rw [a.power]
  refine (z.offer h (a.vmax hv) (a.max_start hi hm)).localRate h.samples h.subset hy
    (by omega) (z.floors a hi hv hj M) ?_ (by have := z.trial;omega) ?_
    ((z.field h).repetitions hj z.active hM.le h₀ (Bits.sub hr h₁))
  · intro ω hω x hx
    have he := (z.field h).distinct hj ((h.guarded ω hω).restrict (le_max_left ..))
      (h.subset ω hω) ((mem_success.mp hx).2 _ (by simp))
    omega
  intro ω hω
  exact (h.crowds ω hω j hj.lo hj.hi _ h₀
    (h₁.trans (z.fit.trans (Nat.le_self_pow (by decide) _))) hu hj.band).shorten hM.le

end RowRoom
end
end Erdos1183.World
