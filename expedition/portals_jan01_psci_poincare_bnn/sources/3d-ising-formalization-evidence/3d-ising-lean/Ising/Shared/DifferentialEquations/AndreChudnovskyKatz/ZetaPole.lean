import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.EulerLower
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.PrimeProd

/-!
# André–Chudnovsky–Katz over `ℚ`, stage E: too many split primes force degree one

`ack_finrank_le_one_of_split_off_thin`: if, for every prime `p` outside a set `B` with
`Σ_{p ∈ B} 1 / p < ∞`, the ring of integers of the number field `K` has `[K : ℚ]` distinct prime
ideals of norm `p`, then `[K : ℚ] ≤ 1`. Assembled from the Euler lower bound
`ack_prod_one_add_le_dedekindZeta`, the prime-product estimate `ack_exists_prod_one_add_ge` and
Mathlib's residue of the Dedekind zeta function.
-/

open Polynomial NumberField Filter Topology

namespace Ising3D

/-- The partial Euler products over the primes outside `B`, raised to the degree, are bounded
by `ζ_K(s)`. -/
theorem ack_prod_pow_le_dedekindZeta (K : Type*) [Field K] [NumberField K] (B : Set ℕ)
    (hs : ∀ p : Nat.Primes, (p : ℕ) ∉ B → ∃ S : Finset (Ideal (𝓞 K)),
      S.card = Module.finrank ℚ K ∧ ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p)
    (s : ℝ) (h1 : 1 < s) (X : ℕ) :
    (∏ p ∈ Nat.primesBelow X, (Bᶜ).mulIndicator (fun q : ℕ ↦ 1 + (q : ℝ) ^ (-s)) p) ^
        Module.finrank ℚ K ≤ (dedekindZeta K (s : ℂ)).re := by
  classical
  -- the chosen primes above `p`
  have hF : ∀ p : ℕ, ∃ F : Finset (Ideal (𝓞 K)), (∀ I ∈ F, I.IsPrime ∧ Ideal.absNorm I = p) ∧
      (p.Prime → p ∉ B → F.card = Module.finrank ℚ K) ∧ (p ∈ B → F = ∅) := by
    intro p
    by_cases hp : p.Prime ∧ p ∉ B
    · obtain ⟨S, hS1, hS2⟩ := hs ⟨p, hp.1⟩ hp.2
      exact ⟨S, hS2, fun _ _ ↦ hS1, fun hb ↦ absurd hb hp.2⟩
    · refine ⟨∅, fun I hI ↦ absurd hI (Finset.notMem_empty I), fun h1 h2 ↦ absurd ⟨h1, h2⟩ hp,
        fun _ ↦ rfl⟩
  choose F hF1 hF2 hF3 using hF
  have hdisj : ((Nat.primesBelow X : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro I hIp hIq
    exact hpq (by exact_mod_cast ((hF1 p I hIp).2.symm.trans (hF1 q I hIq).2))
  have hE2 := ack_prod_one_add_le_dedekindZeta K ((Nat.primesBelow X).biUnion F) (fun I hI ↦ by
    obtain ⟨p, hp, hIp⟩ := Finset.mem_biUnion.mp hI
    refine ⟨(hF1 p I hIp).1, fun hbot ↦ ?_⟩
    have h0 := (hF1 p I hIp).2
    rw [hbot, Ideal.absNorm_bot] at h0
    exact (Nat.prime_of_mem_primesBelow hp).ne_zero h0.symm) s h1
  refine le_trans (le_of_eq ?_) hE2
  rw [Finset.prod_biUnion hdisj, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primesBelow hp
  by_cases hb : p ∈ B
  · rw [Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hb), one_pow, hF3 p hb,
      Finset.prod_empty]
  · rw [Set.mulIndicator_of_mem (Set.mem_compl hb), ← hF2 p hpp hb, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun I hI ↦ by rw [(hF1 p I hI).2]

/-- **L-E1, analytic half.** Let `K` be a number field of degree `d` and `B` a set of primes
with `Σ_{p ∈ B} 1 / p < ∞`. If for every prime `p ∉ B` there are `d` distinct prime ideals of
`𝓞 K` of absolute norm `p`, then `d ≤ 1`.

Proof: by `ack_prod_pow_le_dedekindZeta` and `ack_exists_prod_one_add_ge`,
`(c / (s - 1)) ^ d ≤ ζ_K(s)` for `1 < s < 1 + ε`; if `d ≥ 2` then
`(s - 1) ζ_K(s) ≥ c ^ d / (s - 1)` is unbounded as `s → 1⁺`, contradicting
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. -/
theorem ack_finrank_le_one_of_split_off_thin (K : Type*) [Field K] [NumberField K] (B : Set ℕ)
    (hB : Summable (fun p : Nat.Primes ↦ B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)))
    (hs : ∀ p : Nat.Primes, (p : ℕ) ∉ B → ∃ S : Finset (Ideal (𝓞 K)),
      S.card = Module.finrank ℚ K ∧ ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p) :
    Module.finrank ℚ K ≤ 1 := by
  by_contra hd
  push Not at hd
  obtain ⟨c, hc, ε, hε, hprod⟩ := ack_exists_prod_one_add_ge B hB
  -- lower bound for `ζ_K` near `1`
  have hlow : ∀ s : ℝ, 1 < s → s < 1 + ε →
      (c / (s - 1)) ^ Module.finrank ℚ K ≤ (dedekindZeta K (s : ℂ)).re := by
    intro s h1 h2
    obtain ⟨X, hX⟩ := hprod s h1 h2
    exact (pow_le_pow_left₀ (div_pos hc (by linarith)).le hX _).trans
      (ack_prod_pow_le_dedekindZeta K B hs s h1 X)
  -- the residue theorem, in real form
  have ht : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have h0 := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine h0.congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  -- eventually `(s - 1) ζ_K(s) < residue + 1`, but it is `≥ c ^ d / (s - 1)`
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, (s - 1) * (dedekindZeta K (s : ℂ)).re <
      dedekindZeta_residue K + 1 :=
    ht.eventually (gt_mem_nhds (lt_add_one _))
  set d := Module.finrank ℚ K with hd'
  have hcd : 0 < c ^ d := pow_pos hc d
  have hres : 0 < dedekindZeta_residue K + 1 := by
    have := dedekindZeta_residue_pos K
    linarith
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 1, s < 1 + min ε (min 1 (c ^ d / (dedekindZeta_residue K + 1))) :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_add_of_pos_right 1 (lt_min hε (lt_min one_pos (div_pos hcd hres)))))
  obtain ⟨s, ⟨h3, h4⟩, h1⟩ := (hev.and hsmall).and self_mem_nhdsWithin |>.exists
  have h1' : 1 < s := h1
  have hs1 : 0 < s - 1 := by linarith
  have hm1 := min_le_left ε (min 1 (c ^ d / (dedekindZeta_residue K + 1)))
  have hm2 := min_le_right ε (min 1 (c ^ d / (dedekindZeta_residue K + 1)))
  have hm3 := min_le_left 1 (c ^ d / (dedekindZeta_residue K + 1))
  have hm4 := min_le_right 1 (c ^ d / (dedekindZeta_residue K + 1))
  have hsε : s < 1 + ε := by linarith
  have hs2 : s - 1 < 1 := by linarith
  have hs3 : s - 1 < c ^ d / (dedekindZeta_residue K + 1) := by linarith
  have hL := hlow s h1' hsε
  -- `(s - 1) * (c / (s - 1)) ^ d ≥ c ^ d / (s - 1)` since `d ≥ 2` and `s - 1 < 1`
  have hpow : (s - 1) ^ d ≤ (s - 1) ^ 2 := pow_le_pow_of_le_one hs1.le hs2.le hd
  have hkey : c ^ d / (s - 1) ≤ (s - 1) * (c / (s - 1)) ^ d := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hs1 (pow_pos hs1 d)]
    nlinarith [hcd, hpow, hs1]
  have h5 : c ^ d / (s - 1) < dedekindZeta_residue K + 1 :=
    lt_of_le_of_lt (hkey.trans (mul_le_mul_of_nonneg_left hL hs1.le)) h3
  rw [div_lt_iff₀ hs1] at h5
  rw [lt_div_iff₀ hres] at hs3
  linarith

end Ising3D
