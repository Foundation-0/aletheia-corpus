import Erdos1183.TreeAddressLegal
import Erdos1183.TreeCollarSafe
import Erdos1183.TerminalAnchorSupport

/-! The guarded rightward length and all the larger step-tier
extensions lie in the same ordinary finite physical word. -/

namespace Erdos1183.Tree.Collar
open Finset Growth Growth.Design Growth.Time Word Near.Schedule
open Compare.Clock Terminal.Run Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {P : World} {S : Finset ℕ} {B L N C i : ℕ} {F : Profile B} {r : Address}

theorem length (hn : 2 ≤ N+1) (hi : i ≤ idx (N+1)) :
    Time.pad i * min N (P.book.D (i+1)) ≤ (N+1)^4 := by
  have hg : 0 < lg (N+1) := le_lg (by simpa using hn : 2^1 ≤ N+1)
  have hu : 2^i ≤ N+1 :=
    (Nat.pow_le_pow_right (by decide) hi).trans ((lg_lo hg).trans (Nat.log_le_self 2 _))
  calc
    _ ≤ 4*(N+1)*(N+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
      ((min_le_left _ _).trans (Nat.le_succ _))
    _ ≤ (N+1)^2*(N+1)*(N+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 4 ≤ (N+1)^2 from Nat.pow_le_pow_left hn 2))
    _ = (N+1)^4 := by ring

theorem world (h : Address.Legal F N L r) (hL : 2 ≤ L) (hp : P.shift = 0)
    (hs : range (N+(N+1)^4+1) ⊆ S) (hc : Safe P.book C N r) :
    Anchor.Collar P S r.region r.n (idx r.n-C) ∧
    Anchor.TierCollar P S r.region N (idx r.n-C) := by
  have hN := hL.trans (h.enough.trans h.size)
  have h₀ (x : ℕ) : P.atPos x = (x:ℤ) := by simp [World.atPos,Phase.place,World.phase,hp]
  have hb (x : ℕ) (hx : x ∈ r.region) (k : ℕ) (hk : k ≤ (N+1)^4) : x+k ∈ S := by
    have := mem_range.mp (h.support hx)
    exact hs (mem_range.mpr (by omega))
  constructor
  · intro x hx k hk
    refine ⟨hb _ hx _ (hk.trans (Nat.pow_le_pow_left h.size _)),?_⟩
    rw [h₀,h₀]
    exact hc _ hx _ le_rfl ((Nat.sub_le _ _).trans (lg_mono (lg_mono h.size))) _
      (hk.trans (Nat.le_add_right _ _))
  intro x hx i hi hu k hk
  refine ⟨hb _ hx _ (hk.trans (length hN hu)),?_⟩
  rw [h₀,h₀]
  exact hc _ hx i hi hu _ (hk.trans ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    (Nat.le_add_left _ _)))

end
end Erdos1183.Tree.Collar
