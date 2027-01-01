import Erdos1183.TreeTariffRoot
import Erdos1183.TreeTariffOne

/-! A fixed remote step belongs to at most one band, so the phase
test is charged once, even when the ambient height is arbitrary. -/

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

theorem band_unique {R : Layout} {s : ℤ} (hi : R.Band i s) (hj : R.Band j s) : i = j := by
  have hh {a b : ℕ} (ha : R.Band a s) (hb : R.Band b s) (hlt : a < b) : False := by
    have hm : R.D (a+1) ≤ R.D b := Nat.le_of_dvd (R.pos b) (R.divides hlt)
    exact (not_lt_of_ge ((Int.ofNat_le.mpr hm).trans hb.low)) ha.high
  exact le_antisymm (le_of_not_gt (hh hj hi)) (le_of_not_gt (hh hi hj))

theorem fee (hn : 32 ≤ n) (hv : v.gaps ≤ n) :
    1+((v.gaps+2)*(2*(n-1+2))+(v.gaps+2)*(2*(n-1+2))) ≤ n^8 := by
  have he : (v.gaps+2)*(2*(n-1+2)) ≤ 8*n^2 := by
    exact (Nat.mul_le_mul (show v.gaps+2 ≤ 2*n by omega)
      (show 2*(n-1+2) ≤ 4*n by omega)).trans_eq (by ring)
  have hp : 0 < n^2 := pow_pos (by omega) _
  have hh := Nat.mul_le_mul_right (n^2) (show 17 ≤ n by omega)
  rw [← pow_succ'] at hh
  exact le_trans (by omega : _ ≤ n^(2+1)) (Nat.pow_le_pow_right (by omega) (by decide))

theorem single (hn : 32 ≤ n) (hv : v.gaps ≤ n)
    (hz : Ω → Finset ℕ)
    (h₀ : Costs μ E q 1 (fun ω =>
      ∃ Z : ShortFibre P.book (X ω) (n-1) P.top (back (idx n-2)) (idx n-2) A.k v,
        Z.centers = hz ω))
    (h₁ : Costs μ E q ((v.gaps+2)*(2*(n-1+2))) (fun ω =>
      Remote.Ordinary (X ω) (n-1) (Coarse P n) v A.C r (hz ω) (2^wAt n)))
    (h₂ : ∀ Φ, Costs μ E q ((v.gaps+2)*(2*(n-1+2))) (fun ω =>
      Remote.Prescribed (X ω) (n-1) (Coarse P n) v A.C (hz ω) (2^wAt n) Φ))
    (h₃ : ∀ ω ∈ E, ∀ i, P.book.Band i v.step →
      Within (Coarse P n) v (success (X ω) (n-1) [v]) (Remote.losses i)) :
    Costs μ E q (n^8) (fun ω => Single A P C n r (X ω) v) := by
  let J := exacted (epoch P.B (idx n-C))
  let K := P.book.hidden P.top J
  let Φ := fun i (hi : i ∈ K) =>
    Remote.phase ((marks P B C n).channel ⟨i,hi⟩) (scaleY i) (n-1+1) v
  have h₄ : Costs μ E q ((v.gaps+2)*(2*(n-1+2)))
      (fun ω => ∀ i, P.book.Band i v.step → ∀ hi : i ∈ K,
        Remote.Prescribed (X ω) (n-1) (Coarse P n) v A.C (hz ω) (2^wAt n) (Φ i hi)) := by
    by_cases h : ∃ i ∈ K, P.book.Band i v.step
    · obtain ⟨i,hi,hb⟩ := h
      apply (h₂ (Φ i hi)).imply
      intro ω _ hp j hj hm
      obtain rfl := band_unique hj hb
      exact hp
    exact no_cost fun _ _ i hi hm => (h ⟨i,hm,hi⟩).elim
  apply ((h₀.both (h₁.both h₄)).raise (fee hn hv)).imply
  rintro ω hω ⟨⟨Z,hZ⟩,ha,hb⟩
  refine ⟨Z,?_,fun i hi hm => ⟨h₃ ω hω i hi,?_⟩⟩
  · rw [hZ]
    exact ha
  rw [hZ]
  exact hb i hi hm

end Far
end
end Erdos1183.World
