import Erdos1183.TreeVoteRegion
import Erdos1183.TreeVoteSeedList

/-! The full sparse names determine their complete supports. Their
common label fixes the early sign-reading band and colour. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {B H L N C i j m n τ : ℕ} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {ω : Ω} {s : List Name} {f : Flavor} {b : Bool}

theorem seed (hp : P.shift = 0) (hl : F.floor (exponent B) ≤ L)
    (ht : idx (N+1) < P.top) (hs : ∀ n ≥ L, Scale P.kit P.B F.R n)
    (hq : Seeded P.kit P.top P.B N L μ w)
    (j₀ : Fin s.length) (hω : ω ∈ fail A P S C N L w s)
    (Z : Ω → Fin s.length → Address)
    (hz : ∀ a ∈ fail A P S C N L w s, Found A P S C N L w s a (m,i,none,b) (Z a)) :
    μ.P (fail A P S C N L w s) ≤ Words.weight (price F) s := by
  let E := fail A P S C N L w s
  let r := Z ω
  have hr := hz _ hω
  have hLegal (j) : Legal F N L (r j) := (hr.selected j).1
  have hi (j) : idx (r j).n = m := (hr.selected j).2.2.1.1.symm
  have hk (j k : Fin s.length) (hjk : j ≠ k) :
      Terminal.Run.Apart (key P m) (r j).region (r k).region := by
    intro x hx y hy he
    apply hr.distinct j k hjk x hx y hy
    have hh (x : ℕ) : P.atPos x = (x:ℤ) := by
      simp [World.atPos,Near.Schedule.Phase.place,World.phase,hp]
    change P.book.plus P.top (back i) i (P.atPos x) = P.book.plus P.top (back i) i (P.atPos y)
    rw [hh,hh]
    exact Layout.w_plus he _ _

  have hcost : Words.weight (price F) s =
      ∏ j, 1/(2:ℝ)^(2*arity F (r j).n) := by
    rw [Words.weight,← Fin.prod_univ_fun_getElem]
    refine prod_congr rfl ?_
    intro j _
    change price F (s.get j) = _
    rw [← hr.named j]
    rfl
  rw [hcost]
  have he : ∀ a ∈ E, ∀ j ∈ (univ : Finset (Fin s.length)),
      ¬Setup.Thin P.kit P.top P.B (r j) (w a) b := by
    intro a ha j _
    have h := hz _ ha
    change ¬Setup.Thin P.kit P.top P.B (Z ω j) (w a) b
    rw [← same h hr j]
    exact (h.selected j).2.2.2.2.2
  have hm := seed_list r j₀ hq hl ht hLegal hi hs hk univ (Y := ∅) (d := 0)
    (empty_subset _) (by simp) (by simp)
    (fun _ _ x hx => (notMem_empty x hx).elim) (fun _ _ y hy => (notMem_empty y hy).elim) he
  simpa only [pow_zero,mul_one] using hm

end
end Erdos1183.Tree.Compare.Clock.Labels
