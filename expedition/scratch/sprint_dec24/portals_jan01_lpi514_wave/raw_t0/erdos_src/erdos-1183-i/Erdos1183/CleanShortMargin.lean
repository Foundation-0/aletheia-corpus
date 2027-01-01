import Erdos1183.TerminalLocalQuery
import Erdos1183.CleanShortEmpty

/-! Common angular room and the finite menu of primary rows
for either local clock. -/

namespace Erdos1183.World
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Terminal.Neighbourhood
open scoped Classical
noncomputable section

variable {B C D N n i M : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {v : RunRow} {R : Recipe}

theorem LocalQuery.short_broad (a : LocalQuery A n R) (hv : (R.plan i).Main v) :
    Conic.Broad v.gaps (R.F^2) ((R.F^200:ℕ):ℤ) := by
  have hf := a.valid.bits
  have ht : v.gaps+1 ≤ R.F :=
    (Nat.succ_le_succ (show v.gaps ≤ R.cap from hv.2.2)).trans
      (a.valid.levels.trans a.valid.two)
  refine ⟨hf.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
  · rw [sq]
    exact Nat.mul_le_mul (by omega) ht
  exact_mod_cast (show (R.F^2)^32 ≤ R.F^200 by rw [← pow_mul]; exact R.power (by decide))

theorem Trial.short_frame (h : Trial A P S U N C n μ E X) (a : LocalQuery A n R) :
    P.book.Ready P.top (exacted (epoch P.B (idx n-C))) (R.F^200) (R.F^48) := by
  have he : Reach (exacted (epoch P.B (idx n-C))) (R.F^200) := by
    rw [a.power]
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < (2:ℕ)))
      (by decide : 200 ≤ 256)) h.t.stop.z.reach
  exact P.kit.ready _ (Nat.pow_pos R.positive) (a.valid.twice.trans
    (Nat.le_self_pow (by decide) _)) he ((R.power (by decide : 48 ≤ 200)).trans he)

theorem LocalQuery.short_card (a : LocalQuery A n R) :
    R.bands.card ≤ n := by
  rcases R.bands.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  exact a.valid.card.trans (((Nat.le_self_pow (by decide : 19 ≠ 0) _).trans
    (a.valid.strong hi)).trans_eq a.length)

theorem short_once (hn : 32 ≤ n) (hm : M ≤ n^2) :
    1+(2*(M+2)+2*(M+2)) ≤ n^4 := by
  have hu : 32 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  rw [show n^4 = n^2*n^2 by ring]
  have := Nat.mul_le_mul_right (n^2) hu
  omega

theorem Trial.short_total (h : Trial A P S U N C n μ E X)
    (z : RowRoom A D C P.H P.B n) (a : LocalQuery A n R) :
    R.bands.card*((listRows U n).card*((n^2+1)*n^4)) ≤ n^(2*(F.c+3)+14) := by
  have hn : 2 ≤ n := le_trans (by decide) z.large
  refine (Nat.mul_le_mul a.short_card (Nat.mul_le_mul
    (listRows.polynomial hn h.box.size) (Nat.mul_le_mul_right _ (square_add hn)))).trans_eq ?_
  rw [← pow_add,← pow_add,← pow_succ']
  congr 1
  omega

end
end Erdos1183.World
