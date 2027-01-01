import Erdos1183.CleanPlusPlan
import Erdos1183.CleanPlusExposure
import Erdos1183.TreeSurcharge

/-! The ordinary layout works on each legal interval, while
the many-start test is paid by the first sign ledger entry. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

theorem supplied (z : P.State S C (t+1)) (hf : Solvent P.B)
    (hs : range (N+1) ⊆ S) (ht : border (idx (N+1)) ≤ P.top)
    (hr : ∀ n ≥ L, PlusRoom v P.B A n) (hv : P.book = v.book) :
    F.Supplied (fun n => 2^A.lower n) N L z.law
      (fun q => (z.read q).output P (P.day t)) := by
  intro n hn x hx b
  have hh := (hr n hn).geometry ht (show n ≤ N+1 by omega) P.shift x
  rw [← hv] at hh
  have hu : P.B+1 < P.day (t+1) := P.day_mono (Nat.succ_pos t)
  refine Or.inr ⟨P.book,P.top,back (P.B+1),P.B+1,_,P.shift,hh,?_⟩
  exact sign_exposure z hf (Nat.lt_succ_self _) hu hs hx b

theorem layouts (ht : border (idx (N+1)) ≤ m)
    (hr : ∀ n ≥ L, PlusRoom v τ A n) (hn : L ≤ n) (hh : n ≤ N+1) :
    ∃ i, F.LayoutFits v.book m i (2^A.lower n) n :=
  ⟨idx n+1,(hr n hn).layout ht hh⟩

end
end Erdos1183.World.Scan
