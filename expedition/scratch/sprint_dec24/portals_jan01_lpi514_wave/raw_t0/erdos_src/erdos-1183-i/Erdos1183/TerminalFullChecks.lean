import Erdos1183.TerminalPriceList
import Erdos1183.TerminalLocalPairs

/-! Complete payment of the full-letter tests. The same estimate
is used at either local clock. -/

namespace Erdos1183.World.Trial
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Giant
open scoped Classical
noncomputable section

variable {B D C n i d k j M N K V : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {P : World} {S U : Finset ℕ} {v p u : RunRow} {R : Recipe}

variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)
variable (a : LocalQuery A n R)
include h z a

theorem compare_prices (hi : i ∈ R.bands) (hv : (R.plan i).Main v)
    (hl : R.floor i ≤ M) (hm : M < R.limit i) :
    Prices μ E X (bill D (F.c+3) n) (R.plan i) v M (fullRead P (idx n-C)) :=
  ⟨fun _ _ he => z.paired h a hi hv hl hm he,fun _ he => z.across h a hi hv hl hm he⟩

theorem band_checks (hi : i ∈ R.bands) :
    Costs μ E (bill D (F.c+3) n) (bandPrice n (listRows U n).card)
      (fun ω => BandComparisons R i (X ω) (fullRead P (idx n-C))) := by
  let test (v : RunRow) (ω : Ω) := (R.plan i).Main v →
    ∀ M, R.floor i ≤ M → M < R.limit i →
      Comparisons (R.plan i) v M (fullRead P (idx n-C)) (X ω)
  have hp : 0 < (R.plan i).b :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide) z.len) a.rate
  have hh (v : RunRow) (hv : (R.plan i).Main v) : v.gaps ≤ n^2 := by
    have hs := a.vmax hv
    exact le_trans (by omega : v.gaps ≤ Run.volume n)
      (z.fit.trans (Nat.le_self_pow (by decide) _))
  refine Costs.cover (listRows U n) test ?_ ?_
  · intro v _
    refine Costs.conditional ?_
    intro hv
    let check (M : ℕ) (ω : Ω) := R.floor i ≤ M ∧ M < R.limit i →
      Comparisons (R.plan i) v M (fullRead P (idx n-C)) (X ω)
    have hc (M : ℕ) (_ : M < n^2+1) : Costs μ E (bill D (F.c+3) n)
        (jointPrice n (listRows U n).card) (check M) := by
      refine Costs.conditional ?_
      rintro ⟨hl,hm⟩
      exact (h.compare_prices z a hi hv hl hm).unit h.subset hp hv (hh v hv) (a.max_start hi hm)
    exact (Costs.bounded (n^2+1) check hc).imply
      (fun _ _ he M hl hm => he M (Nat.lt_succ_of_le (a.max_start hi hm)) ⟨hl,hm⟩)
  intro ω hω v hn hv M _ hm
  refine Comparisons.vacant _ _ ?_
  intro j hj hx
  have hc : 0 < v.gaps := (Nat.mul_pos (by decide) hp).trans_le hv.2.1
  exact hn (listRows.mem (h.subset ω hω) (hj.trans (a.max_start hi hm)) hx hc (hh v hv))

theorem full_checks (hk : 0 < K)
    (hg : ∀ ω ∈ E, ∀ i ∈ R.bands, R.GridTests i K V (fullRead P (idx n-C)) (X ω)) :
    Costs μ E (bill D (F.c+3) n) (n^(6*(F.c+3)+32))
      (fun ω => ∀ i, ∀ hi : i ∈ R.bands,
        (R.plan i).FullTests (a.valid.scope hi) (X ω) (fullRead P (idx n-C))) := by
  have hb : 0 < R.b := lt_of_lt_of_le (lt_of_lt_of_le (by decide) z.len) a.rate
  have hc := Costs.all R.bands
    (fun i ω => BandComparisons R i (X ω) (fullRead P (idx n-C)))
    (fun _ hi => h.band_checks z a hi)
  exact (hc.raise (band_price a z.large h.box.size)).imply
    (fun ω hω he i hi => (he i hi).full a.valid hi hk hb (hg ω hω i hi))

end
end Erdos1183.World.Trial
