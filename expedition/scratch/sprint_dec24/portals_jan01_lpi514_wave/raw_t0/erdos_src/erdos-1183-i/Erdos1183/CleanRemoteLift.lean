import Erdos1183.CleanRemoteRank
import Erdos1183.TerminalBoxBounds

/-! Convert the common tariff and square reserve to the exact
remote checks used in the short-claims interface. -/

namespace Erdos1183.World.Trial
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {B C D N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {v u : RunRow}

theorem square_of_remote (h : Trial A P S U N C n μ E X)
    (hf : FairRange P.kit U P.top (idx n-C) (Run.volume n))
    (he : P.B < idx n-C) (hn : P.book.D (idx n-C) ≤ n)
    (hl : 2^70 ≤ lead A n) (hn' : 32 ≤ n)
    (hb : BoxBounds P.book P.top (idx n-C) (idx n-2) A.k (idx n+2) (rowBits n) (n^2))
    (ha : sqBits n*(2*A.k+1)+bill D (F.c+3) n+1 ≤ A.k*A.k*(lead A n/4))
    (hc : A.k*A.k*(lead A n/4) ≤ rowLimit n)
    (hs : n < v.step) (hv : lg n/F.stop ≤ 2*v.gaps) (hu : v.gaps ≤ lg n) :
    Costs μ E (bill D (F.c+3) n) 1 (fun ω =>
      ∃ D : ShortFibre P.book (X ω) (n-1) P.top (back (idx n-2)) (idx n-2) A.k v,
        D.centers = boxCenters P.book (idx n-2) A.k (idx n+2) (n-1) v (X ω)) := by
  have hm : n-1 ≤ n^2 := (Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)
  exact hb.square h.samples hm hc (sqBits.bound (by omega) hm) ha h.subset
    (h.remote_fair hf he hn hl hs hv hu)

private theorem change_pair_instance {β γ : Type*}
    {p p' : DecidableEq β} {q q' : DecidableEq γ} {G : ℕ → β} {W : ℕ → γ}
    {M r c : ℕ} {T : Incoming.Slots} {Y : Finset ℕ}
    (h : @Remote.Paired β γ p q Y M G W v u c r T) :
    @Remote.Paired β γ p' q' Y M G W v u c r T := by
  rwa [Subsingleton.elim p' p,Subsingleton.elim q' q]

theorem paired_of_remote (h : Trial A P S U N C n μ E X)
    (hk : Calibrated A D C) (hn : 32 ≤ n)
    (ht : Tariff μ E X U (Anchor.fair P (idx n-C)) (fullRead P (idx n-C)) v (n-1)
      (epoch P.B (idx n-C)) (rowLimit n) (bill D (F.c+3) n) (2^wAt n)
      (rowTrial n) n.sqrt (rowPool n) (increment A n))
    (hb : ∀ {a : ℕ}, a ≤ lg n → Bits a (rowBits n))
    (hv : lg n/F.stop ≤ 2*v.gaps) (hu : v.gaps ≤ lg n) (hw : u.gaps ≤ lg n) :
    Costs μ E (bill D (F.c+3) n) (2*(n+1)) (fun ω =>
      Remote.Paired (X ω) (n-1) (fun x : ℕ => P.book.plus P.top (back (idx n-2)) (idx n-2) x)
        (fun x : ℕ => P.book.W P.top (exacted (epoch P.B (idx n-C))) x)
        v u A.C h.t.stop.plan.loss
        ((Remote.zone P.kit P.top (exacted (epoch P.B (idx n-C))) B (n-1)).slots (n-1+1))) := by
  have hh := remote_length A hv
  have hd : 10*increment A n ≤ 3*(v.gaps+1) := by rw [increment.eq];omega
  have hr : 2^h.t.stop.plan.loss ≤ (2^wAt n)^20 := by
    have h₁ : h.t.stop.plan.loss ≤ wAt n := h.t.stop.h.loss h.t.stop.z.budget
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h₁).trans (Nat.le_self_pow (by decide) _)
  have ho : Bits (jointOffsets v v u).card (rowPool n) :=
    (jointOffsets_bits (hb hu) (hb hu) (hb hw)).mono (by
      unfold rowPool rowBits Layout.poolCost
      omega)
  have hm : idx n-C ≤ idx n-2 := by have := hk.reach;omega
  have hc : 2 ≤ A.C := le_trans (by decide) hk.price
  have hz := ht.remote_refined (Nat.sqrt_le_self _) hd hr ho hc h.t.stop.z
    hu hw P.kit P.top (remote_refines P hm)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  exact hz.imply fun _ _ hh => change_pair_instance hh

end
end Erdos1183.World.Trial
