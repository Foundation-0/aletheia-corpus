import Erdos1183.TerminalTransfer
import Erdos1183.TerminalPruneJoint

/-! Common prices for sampled rows. The lower price floor B may be
smaller than the number of starts, in particular for phase filters. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X Z : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {Y : ℕ → ι → Finset ℕ}
variable {v : RunRow} {A V : Finset ℕ} {D : Finset ℤ} {R : Finset ι}
variable {M q g w s r b p t c h k J L F T B U d : ℕ}

structure Tariff (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (A : Finset ℕ)
    (G : ℤ → β) (W : ℤ → γ) (v : RunRow) (M J L q F T B U d : ℕ) : Prop where
  samples : Samples μ E X A G W J L
  inside : ∀ ω ∈ E, X ω ⊆ A
  positive : 0 < q
  fund : 256 ≤ F
  floor : 0 < B
  pool : Bits (offsets v).card U
  room : q*(v.gaps+1+d) ≤ L
  extra : ∃ t, gainFits J d t ∧ 16*2^T*F^20 ≤ 2^t
  prune : ∀ D : Finset ℤ, Bits D.card U → ∃ r, Pruned μ E X G D v M q (M+1) r ∧
    2*(q*r)*(2^(v.gaps+1)*F^20) ≤ B

namespace Tariff
variable (H : Tariff μ E X A G W v M J L q F T B U d)
include H

theorem sub {E' : Set Ω} (he : E' ⊆ E) :
    Tariff μ E' X A G W v M J L q F T B U d := by
  refine ⟨H.samples.sub he,fun ω h => H.inside ω (he h),H.positive,H.fund,H.floor,
    H.pool,H.room,H.extra,?_⟩
  intro D hd
  obtain ⟨r,hr,hb⟩ := H.prune D hd
  exact ⟨r,Costs.sub hr he,hb⟩

theorem single (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (hg : ∀ ω ∈ E, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hp : 0 < p) (hp' : p ≤ 2^(v.gaps+1)*F^20)
    (hv : 8*V.card*p ≤ b*2^g) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*p ≤ b) := by
  obtain ⟨r,hr,hc⟩ := H.prune _ H.pool
  exact H.samples.single ((Nat.mul_le_mul_left _ (by omega : g ≤ v.gaps+1+d)).trans H.room)
    H.positive hr H.inside hg hz hp (H.floor.trans_le hb)
    ((Nat.mul_le_mul_left _ hp').trans (hc.trans hb)) hv

theorem ordinary (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (hg : ∀ ω ∈ E, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hv : V.card ≤ 2*b) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*2^g ≤ 16*b) := by
  have hF : 0 < F := lt_of_lt_of_le (by decide) H.fund
  refine H.single hl (by omega) hg hz (by positivity)
    ((Nat.pow_le_pow_right (by decide) hl).trans (Nat.le_mul_of_pos_right _ (by positivity))) ?_
  exact Nat.mul_le_mul_right _ (by omega)

theorem small (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (hg : ∀ ω ∈ E, ∀ j ∈ Z ω, g ≤ keyCount G (v.sites j))
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hv : F^24*V.card ≤ 2*b) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*(2^g*F^20) ≤ b) := by
  have hF : 0 < F := lt_of_lt_of_le (by decide) H.fund
  refine H.single hl hb hg hz (by positivity)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)) ?_
  have h₀ : 16 ≤ F^4 := (le_trans (by decide : 16 ≤ 256) H.fund).trans
    (Nat.le_self_pow (by decide) _)
  rw [show 8*V.card*(2^g*F^20) = (8*F^20*V.card)*2^g by ring]
  refine Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2))
  calc
    _ = 16*F^20*V.card := by ring
    _ ≤ F^4*F^20*V.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₀)
    _ = F^24*V.card := by rw [← pow_add]
    _ ≤ _ := hv

theorem gain (hl : g ≤ v.gaps+1) (hb : B ≤ b)
    (hd : Bits D.card U) (hr : Bits R.card T)
    (he : ∀ ω ∈ E, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g (g+d) D Y X ω j u)
    (hz : ∀ ω ∈ E, Z ω ⊆ success (X ω) M [v] ∧ Z ω ⊆ V)
    (hv : V.card ≤ 2*b) :
    Costs μ E q (M+2) (fun ω => (Z ω).card*(2^g*F^20) ≤ b) := by
  have hF : 0 < F := lt_of_lt_of_le (by decide) H.fund
  obtain ⟨r,hpr,hc⟩ := H.prune _ hd
  obtain ⟨t,ht,ht'⟩ := H.extra
  refine H.samples.count (by omega) ((Nat.mul_le_mul_left _
    (show g+d ≤ v.gaps+1+d by omega)).trans H.room)
    (ht.mono (by omega)) H.positive hpr he hz (by positivity) (H.floor.trans_le hb)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hl))).trans (hc.trans hb)) ?_
  calc
    _ ≤ 8*(2*b)*2^T*(2^g*F^20) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hr.le)
    _ = b*(2^g*(16*2^T*F^20)) := by ring
    _ ≤ b*(2^g*2^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht')
    _ = _ := by rw [pow_add]

end Tariff
end
end Erdos1183.Terminal.Run
