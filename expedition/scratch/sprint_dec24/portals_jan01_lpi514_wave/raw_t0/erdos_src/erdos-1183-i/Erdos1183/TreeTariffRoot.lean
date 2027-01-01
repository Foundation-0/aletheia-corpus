import Erdos1183.WorldTrial
import Erdos1183.TerminalLists
import Erdos1183.TerminalTierDefect

/-! A pair of successful named remote rows can be selected from
a finite menu. We need no bound on the physical remote steps. -/

namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Tree.Incoming
open scoped Classical BigOperators
noncomputable section

variable {H B τ C D L N n j r q i : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U Y : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {v u : RunRow}

namespace Far

def Coarse (P : World) (n : ℕ) := fun x : ℕ => Anchor.fair P (idx n-2) x

def marks (P : World) (B C n : ℕ) :=
  Remote.zone P.kit P.top (exacted (epoch P.B (idx n-C))) B (n-1)

def Eligible (F : Profile B) (n : ℕ) (v : RunRow) :=
  n < v.step ∧ lg n/F.stop ≤ 2*v.gaps ∧ v.gaps ≤ lg n/4

def Single (A : Setup F) (P : World) (C n r : ℕ) (Y : Finset ℕ) (v : RunRow) :=
  ∃ Z : ShortFibre P.book Y (n-1) P.top (back (idx n-2)) (idx n-2) A.k v,
    Remote.Ordinary Y (n-1) (Coarse P n) v A.C r Z.centers (2^wAt n) ∧
    ∀ i, P.book.Band i v.step → ∀ hi : i ∈ P.book.hidden P.top (exacted (epoch P.B (idx n-C))),
      Within (Coarse P n) v (success Y (n-1) [v]) (Remote.losses i) ∧
      Remote.Prescribed Y (n-1) (Coarse P n) v A.C Z.centers (2^wAt n)
        (Remote.phase ((marks P B C n).channel ⟨i,hi⟩) (scaleY i) (n-1+1) v)

def Pair (A : Setup F) (P : World) (C n r : ℕ) (Y : Finset ℕ) (v u : RunRow) :=
  Remote.Paired Y (n-1) (Coarse P n) (fun x : ℕ => fullRead P (idx n-C) x)
    v u A.C r ((marks P B C n).slots (n-1+1))


def menu (F : Profile B) (U : Finset ℕ) (n : ℕ) :=
  (listRows U n).filter (Eligible F n)

theorem menu_mem (hx : Y ⊆ U) (hs : 0 < lg n/F.stop)
    (hr : 2*r ≤ lg n/F.stop)
    (hj : lg n/F.stop ≤ j) (hk : j*F.c ≤ lg n) (hv : Remote.candidates Y (n-1) j r v) :
    v ∈ menu F U n := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hv
  have h₅ := (Nat.mul_le_mul_left j (show 4 ≤ F.c by have := F.chain;omega)).trans hk
  have he : lg n ≤ n^2 := (Nat.log_le_self 2 n).trans (Nat.le_self_pow (by decide) n)
  exact mem_filter.mpr ⟨listRows.mem hx (Nat.zero_le _) h₄ (by omega) (by omega),
    by omega,by omega,by omega⟩

theorem menu_bound (F : Profile B) (hn : 2 ≤ n) (hc : U.card ≤ n^(F.c+3)) :
    (menu F U n).card*n^8 + ((menu F U n).card*(menu F U n).card)*n^8 ≤ allowance F n := by
  let T := ((F.c+3)+(F.c+3))+(3+3)
  have hm : (menu F U n).card ≤ n^T :=
    (card_le_card (filter_subset ..)).trans (listRows.polynomial hn hc)
  have hh := Nat.add_le_add (Nat.mul_le_mul_right (n^8) hm)
    (Nat.mul_le_mul_right (n^8) (Nat.mul_le_mul hm hm))
  refine hh.trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  have ht : n^(T+8) ≤ n^(T+T+8) := Nat.pow_le_pow_right (by omega) (by omega)
  refine (Nat.add_le_add_right ht _).trans ?_
  rw [← _root_.two_mul]
  refine (Nat.mul_le_mul_right _ hn).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by unfold T;omega)


theorem collect (hn : 2 ≤ n) (hc : U.card ≤ n^(F.c+3)) (hx : ∀ ω ∈ E, X ω ⊆ U)
    (hs : 0 < lg n/F.stop) (hr : 2*r ≤ lg n/F.stop)
    (h₁ : ∀ v, Eligible F n v → Costs μ E q (n^8) (fun ω => Single A P C n r (X ω) v))
    (h₂ : ∀ v u, Eligible F n v → Eligible F n u →
      Costs μ E q (n^8) (fun ω => Pair A P C n r (X ω) v u)) :
    Costs μ E q (allowance F n) (fun ω => ∀ j, lg n/F.stop ≤ j → j*F.c ≤ lg n →
      Remote.ShortClaims P.kit (X ω) (n-1) B P.top (exacted (epoch P.B (idx n-C)))
        (back (idx n-2)) (idx n-2) A.k (2^wAt n) j r A.C) := by
  let V := menu F U n
  have he {v : RunRow} (hv : v ∈ V) : Eligible F n v := (mem_filter.mp hv).2
  have hp := Costs.all V (fun v ω => Single A P C n r (X ω) v)
    (fun v hv => h₁ v (he hv))
  have hu := Costs.all (V ×ˢ V) (fun p ω => Pair A P C n r (X ω) p.1 p.2)
    (fun p hp => h₂ _ _ (he (mem_product.mp hp).1) (he (mem_product.mp hp).2))
  refine ((hp.both hu).raise (by rw [card_product];exact menu_bound F hn hc)).imply ?_
  rintro ω hω ⟨ha,hb⟩ j hj hk
  have hm {v : RunRow} := menu_mem (v := v) (hx ω hω) hs hr hj hk
  exact ⟨fun v hv => ha v (hm hv),
    fun v u hv hu _ => hb (v,u) (mem_product.mpr ⟨hm hv,hm hu⟩)⟩

end Far
end
end Erdos1183.World

