import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.PrimeSums
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.SplitPrimes
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.ZetaPole

/-!
# André–Chudnovsky–Katz over `ℚ`, stage E: weak Chebotarev (L-E1)

`ack_natDegree_le_one_of_splits_off_thin`: an integer polynomial which is irreducible over `ℚ`
and splits modulo every prime outside a set `B` with `Σ_{p ∈ B} 1 / p < ∞` has degree at most
one. Assembled from `ack_exists_primes_of_splits` and `ack_finrank_le_one_of_split_off_thin`
with `K = ℚ[X] / (h)`.
-/

open Polynomial NumberField

namespace Ising3D

/-- **L-E1 (weak Chebotarev).** If `h ∈ ℤ[X]` is irreducible over `ℚ` and `h mod p` splits over
`ZMod p` for every prime `p` outside a set `B` with `Σ_{p ∈ B} 1 / p < ∞`, then `deg h ≤ 1`. -/
theorem ack_natDegree_le_one_of_splits_off_thin (h : ℤ[X])
    (hirr : Irreducible (h.map (Int.castRingHom ℚ))) (B : Set ℕ)
    (hB : Summable (fun p : Nat.Primes ↦ B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)))
    (hs : ∀ p : Nat.Primes, (p : ℕ) ∉ B → (h.map (Int.castRingHom (ZMod p))).Splits) :
    h.natDegree ≤ 1 := by
  have : Fact (Irreducible (h.map (Int.castRingHom ℚ))) := ⟨hirr⟩
  have hθ : aeval (AdjoinRoot.root (h.map (Int.castRingHom ℚ))) h = 0 := by
    have h1 := AdjoinRoot.eval₂_root (h.map (Int.castRingHom ℚ))
    rw [eval₂_map] at h1
    rw [aeval_def]
    convert h1 using 2
    exact RingHom.ext_int _ _
  have hdeg : Module.finrank ℚ (AdjoinRoot (h.map (Int.castRingHom ℚ))) = h.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
  obtain ⟨Δ, hΔ, hΔs⟩ := ack_exists_primes_of_splits h hirr
    (AdjoinRoot (h.map (Int.castRingHom ℚ))) _ hθ hdeg
  rw [← hdeg]
  refine ack_finrank_le_one_of_split_off_thin _ (B ∪ {q : ℕ | (q : ℤ) ∣ Δ})
    (ack_summable_indicator_union_dvd B Δ hΔ hB) fun p hp ↦ ?_
  rw [hdeg]
  exact hΔs p p.prop (fun hd ↦ hp (Set.mem_union_right _ hd))
    (hs p fun hb ↦ hp (Set.mem_union_left _ hb))

end Ising3D
