import Erdos1183.CleanRemoteLift
import Erdos1183.TerminalRowRoom

/-! Terminal-price adapters for the distant square check and
the two-row test in ShortClaims. -/

namespace Erdos1183.World.Trial
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {B C D N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {v u : RunRow}

theorem remote_square (h : Trial A P S U N C n μ E X)
    (z : RowRoom A D C P.H P.B n)
    (hs : n < v.step) (hv : lg n/F.stop ≤ 2*v.gaps) (hu : v.gaps ≤ lg n) :
    Costs μ E (bill D (F.c+3) n) 1 (fun ω =>
      ∃ D : ShortFibre P.book (X ω) (n-1) P.top (back (idx n-2)) (idx n-2) A.k v,
        D.centers = boxCenters P.book (idx n-2) A.k (idx n+2) (n-1) v (X ω)) :=
  h.square_of_remote (z.fair h) z.early (z.digit h) z.len z.large
    (z.box h) z.square z.cap hs hv hu

theorem remote_paired (h : Trial A P S U N C n μ E X)
    (z : RowRoom A D C P.H P.B n)
    (hv : lg n/F.stop ≤ 2*v.gaps) (hu : v.gaps ≤ lg n/4) (hw : u.gaps ≤ lg n) :
    Costs μ E (bill D (F.c+3) n) (2*(n+1)) (fun ω =>
      Remote.Paired (X ω) (n-1) (fun x : ℕ => P.book.plus P.top (back (idx n-2)) (idx n-2) x)
        (fun x : ℕ => P.book.W P.top (exacted (epoch P.B (idx n-C))) x)
        v u A.C h.t.stop.plan.loss
        ((Remote.zone P.kit P.top (exacted (epoch P.B (idx n-C))) B (n-1)).slots (n-1+1))) :=
  h.paired_of_remote z.cal z.large (z.tariff h hu) (fun hs => z.bits hs) hv
    (hu.trans (Nat.div_le_self _ _)) hw

end
end Erdos1183.World.Trial
