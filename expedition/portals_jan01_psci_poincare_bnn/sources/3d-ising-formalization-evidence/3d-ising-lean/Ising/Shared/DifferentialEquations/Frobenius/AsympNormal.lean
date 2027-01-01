import Ising.Shared.DifferentialEquations.Frobenius.ExpClass

/-!
# Normal form of an expansion (stage H1.1–H1.2 of the asymptotic comparison)

Every member of the expansion class `FrobRatExp` is, near `0⁺`, a sum
`Σ_{(μ,k) ∈ L} s^μ log^k s · G_{μ,k}(s)` over *distinct* pairs `(μ, k)` with `G_{μ,k}` analytic
at `0` and `G_{μ,k}(0) ≠ 0`.  This is where cancellation is disposed of: terms whose exponents
differ by integers and which share the power of the logarithm are merged into one analytic
coefficient before its order of vanishing is read off.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- For `s > 0` and an integer `M ≤ ⌊λ⌋`, the power `s^λ` splits as
`s^(fract λ + M) · s^(⌊λ⌋ - M)`, the second factor being a natural power. -/
theorem frob_normal_rpow_split {s : ℝ} (hs : 0 < s) (lam : ℚ) (M : ℤ) (hM : M ≤ ⌊lam⌋) :
    s ^ (lam : ℝ) = s ^ ((Int.fract lam + M : ℚ) : ℝ) * s ^ (⌊lam⌋ - M).toNat := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1
  have h1 : ((⌊lam⌋ - M).toNat : ℝ) = (⌊lam⌋ : ℝ) - (M : ℝ) := by
    rw [← Int.cast_sub, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (sub_nonneg.mpr hM)]
  have h2 : (lam : ℝ) = (Int.fract lam : ℝ) + (⌊lam⌋ : ℝ) := by
    exact_mod_cast (Int.fract_add_floor lam).symm
  rw [h1]
  push_cast
  linarith

/-- **H1.1 (regrouping).** For `s > 0` and an integer `M` below all the `⌊λ⌋`, the sum
`Σ s^λ log^k s · h_{λ,k}(s)` is regrouped by the classes `(fract λ, k)`: the terms of a class
`κ` are merged into `s^(κ.1 + M) log^κ.2 s` times the single coefficient
`Σ s^(⌊λ⌋ - M) h_{λ,k}(s)`, which involves natural powers of `s` only. -/
theorem frob_normal_regroup (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ) (M : ℤ)
    (hM : ∀ i ∈ I, M ≤ ⌊i.1⌋) {s : ℝ} (hs : 0 < s) :
    frobExpSum I h s =
      ∑ κ ∈ I.image (fun i : ℚ × ℕ ↦ (Int.fract i.1, i.2)),
        s ^ ((κ.1 + M : ℚ) : ℝ) * Real.log s ^ κ.2 *
          ∑ i ∈ I with (Int.fract i.1, i.2) = κ, s ^ (⌊i.1⌋ - M).toNat * h i s := by
  unfold frobExpSum
  symm
  refine Finset.sum_image' _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hjI, hjk⟩ := Finset.mem_filter.mp hj
  simp only [Prod.mk.injEq] at hjk
  rw [frob_normal_rpow_split hs j.1 M (hM j hjI), hjk.1, hjk.2]
  ring

/-- **H1.2 (extraction of the orders).** A sum `Σ_{κ ∈ K} s^(κ.1 + M) log^κ.2 s · H_κ(s)` whose
exponents `κ.1` are fractional parts (`fract κ.1 = κ.1`), with a common integer shift `M` and
coefficients analytic at `0`, agrees near `0⁺` with a sum `frobExpSum L G` whose coefficients
are analytic at `0` and do not vanish at `0`: the classes whose coefficient vanishes identically
near `0` are dropped, and `s^ν` (`ν` the order of vanishing) is factored out of the others; the
new indices `(κ.1 + M + ν, κ.2)` are distinct because their fractional parts or their powers of
the logarithm are. -/
theorem frob_normal_extract (K : Finset (ℚ × ℕ)) (hK : ∀ κ ∈ K, Int.fract κ.1 = κ.1) (M : ℤ)
    (H : ℚ × ℕ → ℝ → ℝ) (hH : ∀ κ ∈ K, AnalyticAt ℝ (H κ) 0) :
    ∃ (L : Finset (ℚ × ℕ)) (G : ℚ × ℕ → ℝ → ℝ),
      (∀ p ∈ L, AnalyticAt ℝ (G p) 0 ∧ G p 0 ≠ 0) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∑ κ ∈ K, s ^ ((κ.1 + M : ℚ) : ℝ) * Real.log s ^ κ.2 * H κ s = frobExpSum L G s := by
  classical
  have hex : ∀ κ ∈ K, (¬ ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0) →
      ∃ (n : ℕ) (g : ℝ → ℝ), AnalyticAt ℝ g 0 ∧ g 0 ≠ 0 ∧
        ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = z ^ n * g z := by
    intro κ hκ hne
    obtain ⟨n, g, hg, hg0, hgz⟩ := (hH κ hκ).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
    exact ⟨n, g, hg, hg0, by simpa using hgz⟩
  choose! ν g hg hg0 hgz using hex
  set K' : Finset (ℚ × ℕ) := K.filter fun κ ↦ ¬ ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0 with hK'
  have hK'mem : ∀ κ ∈ K', κ ∈ K ∧ ¬ ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0 := fun κ hκ ↦
    Finset.mem_filter.mp hκ
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ × ℕ → ℚ × ℕ, ∀ κ, φ κ = (κ.1 + M + ν κ, κ.2) := ⟨_, fun _ ↦ rfl⟩
  have hinj : Set.InjOn φ (K' : Set (ℚ × ℕ)) := by
    intro a ha b hb hab
    rw [hφ, hφ, Prod.mk.injEq] at hab
    have h1 : Int.fract (a.1 + M + ν a) = Int.fract (b.1 + M + ν b) := by rw [hab.1]
    rw [Int.fract_add_natCast, Int.fract_add_intCast, Int.fract_add_natCast,
      Int.fract_add_intCast, hK a (hK'mem a ha).1, hK b (hK'mem b hb).1] at h1
    exact Prod.ext h1 hab.2
  have hG : ∀ κ ∈ K', g (Function.invFunOn φ (K' : Set (ℚ × ℕ)) (φ κ)) = g κ := fun κ hκ ↦ by
    rw [hinj.leftInvOn_invFunOn hκ]
  refine ⟨K'.image φ, fun p ↦ g (Function.invFunOn φ (K' : Set (ℚ × ℕ)) p), fun p hp ↦ ?_, ?_⟩
  · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hp
    beta_reduce
    rw [hG κ hκ]
    exact ⟨hg κ (hK'mem κ hκ).1 (hK'mem κ hκ).2, hg0 κ (hK'mem κ hκ).1 (hK'mem κ hκ).2⟩
  · have hz : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ κ ∈ K, (∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0) → H κ s = 0 := by
      refine (Filter.eventually_all_finset K).mpr fun κ _ ↦ ?_
      by_cases h0 : ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0
      · filter_upwards [h0] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h ↦ absurd h h0
    have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ κ ∈ K, (¬ ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0) →
        H κ s = s ^ ν κ * g κ s := by
      refine (Filter.eventually_all_finset K).mpr fun κ hκ ↦ ?_
      by_cases h0 : ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0
      · exact Filter.Eventually.of_forall fun s h ↦ absurd h0 h
      · filter_upwards [hgz κ hκ h0] with s hs _ using hs
    filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hn, self_mem_nhdsWithin]
      with s hsz hsn hpos
    have hs0 : (0 : ℝ) < s := hpos
    unfold frobExpSum
    rw [Finset.sum_image hinj, hK', Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    by_cases h0 : ∀ᶠ z in 𝓝 (0 : ℝ), H κ z = 0
    · simp [h0, hsz κ hκ h0]
    · simp only [h0, not_false_eq_true, ↓reduceIte]
      have hκ' : κ ∈ K' := Finset.mem_filter.mpr ⟨hκ, h0⟩
      rw [hG κ hκ', hsn κ hκ h0, hφ]
      push_cast
      rw [Real.rpow_add hs0 (_ + _), Real.rpow_natCast]
      ring

/-- **H1.1–H1.2 (normal form).** A function in the expansion class agrees near `0⁺` with a sum
`frobExpSum L G` whose coefficients are analytic at `0` and do not vanish at `0`.
(Route: regroup the terms by `(Int.fract λ, k)`, factor the smallest integer part out, drop
the classes whose merged coefficient vanishes identically, and factor `s^ν` with `ν` the
analytic order out of the others; the new pairs `(μ, k)` are distinct because their exponents
have distinct fractional parts or distinct `k`.) -/
theorem frobRatExp_normal_form {f : ℝ → ℝ} (hf : FrobRatExp f) :
    ∃ (L : Finset (ℚ × ℕ)) (G : ℚ × ℕ → ℝ → ℝ),
      (∀ p ∈ L, AnalyticAt ℝ (G p) 0 ∧ G p 0 ≠ 0) ∧ f =ᶠ[𝓝[>] (0 : ℝ)] frobExpSum L G := by
  obtain ⟨I, h, hh, hI⟩ := hf
  obtain ⟨M, hM⟩ := (I.image fun i : ℚ × ℕ ↦ ⌊i.1⌋).exists_ge
  have hM' : ∀ i ∈ I, M ≤ ⌊i.1⌋ := fun i hi ↦ hM _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨L, G, hG, hev⟩ := frob_normal_extract
    (I.image fun i : ℚ × ℕ ↦ (Int.fract i.1, i.2))
    (fun κ hκ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hκ
      exact Int.fract_fract _) M
    (fun κ s ↦ ∑ i ∈ I with (Int.fract i.1, i.2) = κ, s ^ (⌊i.1⌋ - M).toNat * h i s)
    (fun κ _ ↦ Finset.analyticAt_fun_sum _ fun i hi ↦
      (analyticAt_id.pow _).mul (hh i (Finset.mem_filter.mp hi).1))
  refine ⟨L, G, hG, ?_⟩
  filter_upwards [hI, hev, self_mem_nhdsWithin] with s h1 h2 hpos
  rw [h1, frob_normal_regroup I h M hM' hpos, ← h2]

end Ising3D
