import Erdos1183.CleanShortCore
import Erdos1183.CleanShortMargin
import Erdos1183.TerminalLocalStep

/-! Simultaneous single-row checks at the two local clocks. The
union over absolute row placements is taken only over the fixed
physical menu, with a zero price outside that menu. -/

namespace Erdos1183.World.Trial
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Terminal.Neighbourhood
open scoped Classical
noncomputable section

variable {B C D N n i M : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {v : RunRow} {R : Recipe}

variable (h : Trial A P S U N C n μ E X)
    (z : RowRoom A D C P.H P.B n) (a : LocalQuery A n R)
include h z a

theorem short_row (hi : i ∈ R.bands) (hv : (R.plan i).Main v) (hm : M < R.limit i) :
    Costs μ E (bill D (F.c+3) n) (n^4) (fun ω =>
      Nonempty (ShortSingle P.book (X ω) M P.top (back (idx n-2)) (idx n-2) A.k A.C
        v (R.plan i) (a.valid.scope hi))) := by
  have hy := a.max_start hi hm
  have hw := a.room hv
  have hl := z.len
  have hb : Bits v.gaps (rowBits n) := z.codes.sub (by have := a.vmax hv;omega)
  have hh := z.square_price h (z.allowed a hi hv.1) (a.span hi hv.1) hw hy
  have hd : 5*increment A n ≤ 2*(v.gaps+1) := by rw [increment.eq];omega
  apply Costs.raise _ (short_once z.large hy)
  exact (z.local_tariff h a hi hv hm).short_one
    (R := R.plan i) (σ := a.valid.scope hi)
    (show max M (R.floor i) ≤ 2*max M (R.floor i) by omega)
    (le_trans (by decide) z.cal.price) a.charge le_rfl hd (a.start_step hv.1 hm)
    (by omega) (a.short_broad hv) (h.short_frame a).frame (z.box h) hb rfl rfl hh

theorem short_band (hi : i ∈ R.bands) :
    Costs μ E (bill D (F.c+3) n) ((listRows U n).card*((n^2+1)*n^4)) (fun ω =>
      ShortTests P.book (X ω) P.top (back (idx n-2)) (idx n-2) A.k A.C
        (R.plan i) (a.valid.scope hi)) := by
  apply (z.box h).short_all (R := R.plan i) (σ := a.valid.scope hi) a.charge h.subset (fun _ hm => a.max_start hi hm) _
    (fun _ hv _ hm => h.short_row z a hi hv hm)
  intro v hv
  have hw := a.room hv
  have hv' := a.vmax hv
  have hl := z.len
  exact ⟨by omega,(le_trans (by omega : v.gaps ≤ Run.volume n) z.fit).trans
    (Nat.le_self_pow (by decide) _)⟩

theorem short_checks :
    Costs μ E (bill D (F.c+3) n) (n^(2*(F.c+3)+14)) (fun ω =>
      ∀ i, ∀ hi : i ∈ R.bands, ShortTests P.book (X ω) P.top (back (idx n-2)) (idx n-2)
        A.k A.C (R.plan i) (a.valid.scope hi)) := by
  have hh := Costs.all R.bands (fun i ω => ∀ hi : i ∈ R.bands,
    ShortTests P.book (X ω) P.top (back (idx n-2)) (idx n-2)
      A.k A.C (R.plan i) (a.valid.scope hi))
    (fun i hi => (h.short_band z a hi).imply fun _ _ hh _ => hh)
  exact (hh.raise (h.short_total z a)).imply fun _ _ hs i hi => hs i hi hi

end
end Erdos1183.World.Trial
