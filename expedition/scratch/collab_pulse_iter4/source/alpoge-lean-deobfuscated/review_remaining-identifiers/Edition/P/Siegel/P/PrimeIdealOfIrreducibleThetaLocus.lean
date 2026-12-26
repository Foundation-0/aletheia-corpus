/- Reading edition
Shows the vanishing ideal of the theta-coordinate image of an irreducible subvariety is
prime, recovers the subvariety from its zero locus, and thereby proves the prime ideal
realization statement.
-/

import Mathlib
import P.Siegel.A.AlgebraicLocusUniformizationBranch
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex

variable {g M : ℕ}

private theorem eval_smul_of_homogeneous34 {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hDegSum]
  ring

private theorem vanishingIdeal_image_isPrime (hSum8 : hLambdaBounds) (hSpec12 : ThetaPolynomialCorrespondence) {c₀ : LayeredIndex g M}
    {T : Finset (LayeredIndex g M)} (hcard : T.card = 4 ^ g) {W : Set (CoordinateFamily g)}
    (hW : Subvariety2 (thetaForms M) W) (hNonzero : ∃ v ∈ SampleDomain M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (thetaCoordinates3 M c₀ T '' {v ∈ SampleDomain M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, hSGen⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, hNonvanishing4⟩ := hNonzero
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, hNonvanishing4⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (hSpec12 g M c₀ T hcard).1 f
    obtain ⟨F', hF', hFamilySpec6⟩ := (hSpec12 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ thetaForms M, Closed2 (thetaForms M) {τ ∈ siegelProof g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ siegelProof g | F τ = 0} ∪ {τ ∈ siegelProof g | F' τ = 0} := by
      intro τ hτ
      have hTauMem : τ ∈ siegelProof g := by rw [hSGen] at hτ; exact hτ.1
      have hsym : sym (upperTriangularCoords τ) = τ := ((hSum8 g).1 τ hTauMem)
      have hChartMem : upperTriangularCoords τ ∈ heightSubmodule g := by show sym (upperTriangularCoords τ) ∈ siegelProof g; rw [hsym]; exact hTauMem
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨hInSet3, hfne⟩ := (hFf _ hChartMem).1 (by rw [hsym]; exact hcon.1 hTauMem)
      obtain ⟨-, hSymmetryConsequence⟩ := (hFamilySpec6 _ hChartMem).1 (by rw [hsym]; exact hcon.2 hTauMem)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨upperTriangularCoords τ, ⟨hInSet3, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne hSymmetryConsequence
    have hmem : ∀ (G : CoordinateFamily g → ℂ) (p : MvPolynomial (Option (LayeredIndex g M)) ℂ),
        (∀ v ∈ heightSubmodule g, (G (sym v) ≠ 0 ↔ v ∈ SampleDomain M c₀ T ∧ MvPolynomial.eval (thetaCoordinates3 M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ siegelProof g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (thetaCoordinates3 M c₀ T '' {v ∈ SampleDomain M c₀ T | sym v ∈ W}) := by
      intro G p hGMem hPMem
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨hInSet3, hInZeroLocus⟩, rfl⟩
      by_contra hNeZero
      exact (hGMem v hInSet3.1).2 ⟨hInSet3, hNeZero⟩ (hPMem hInZeroLocus).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' hFamilySpec6 h)

private theorem mem_zeroLocus_iff_mem (hSpec12 : ThetaPolynomialCorrespondence) {c₀ : LayeredIndex g M} {T : Finset (LayeredIndex g M)}
    (hcard : T.card = 4 ^ g) {W : Set (CoordinateFamily g)} (hW : Subvariety2 (thetaForms M) W) {v : Point3 g}
    (hWitness : v ∈ SampleDomain M c₀ T) :
    thetaCoordinates3 M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
            (MvPolynomial.vanishingIdeal ℂ (thetaCoordinates3 M c₀ T '' {u ∈ SampleDomain M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun hInZeroLocus => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨hWitness, hInZeroLocus⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, hSGen⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (LayeredIndex g M)) ℂ,
      (∀ u ∈ SampleDomain M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (thetaCoordinates3 M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (thetaCoordinates3 M c₀ T '' {u ∈ SampleDomain M c₀ T | sym u ∈ W}) := by
    intro F hFMem12 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, hUScale⟩, rfl⟩
    rw [hSGen] at hUScale
    exact (hf u hu).1 (hUScale.2 F hFMem12)
  rw [hSGen]
  refine ⟨hWitness.1, fun F hFMem12 => ?_⟩
  obtain ⟨f, hf⟩ := (hSpec12 g M c₀ T hcard).2 F (hS hFMem12)
  exact (hf v hWitness).2 (hx f (hfP F hFMem12 f hf))

private theorem mem_image_of_vanishing {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hSum8 : hLambdaBounds)
    (hB : Base g M c 𝒯) {c₀ : LayeredIndex g M} {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯)
    (x : Option (LayeredIndex g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (LayeredIndex g M)) ℂ,
      (∀ v ∈ SampleDomain M c₀ T, MvPolynomial.eval (thetaCoordinates3 M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ thetaCoordinates3 M c₀ T '' SampleDomain M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v hWitness => by
      simp [thetaCoordinates3, valueRatio, hWitness.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v hWitness => by
      obtain ⟨-, hn, hχ⟩ := hWitness
      unfold ratIndicator at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, thetaCoordinates3, Option.elim_none,
        Option.elim_some, valueRatio, ratIndicator]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have hProdNeZero : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have hHomogVanish : ∀ (k : ℕ) (Q : MvPolynomial (LayeredIndex g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ siegelProof g, MvPolynomial.eval (thetaConstantAtLevel M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ hQVanish
    have := hx (MvPolynomial.rename some Q) fun v hWitness => by
      rw [MvPolynomial.eval_rename]
      have hCoordEq : thetaCoordinates3 M c₀ T v ∘ some = (thetaConstantAtLevel M (sym v) c₀)⁻¹ • thetaConstantAtLevel M (sym v) := by
        funext i
        simp [thetaCoordinates3, valueRatio, div_eq_inv_mul]
      rw [hCoordEq, eval_smul_of_homogeneous34 hQ, hQVanish _ hWitness.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, hImageEq⟩ := hB.image (fun i => x (some i)) ⟨T, hT, hProdNeZero⟩ hHomogVanish
  have hsym : sym (upperTriangularCoords τ) = τ := (hSum8 g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * thetaConstantAtLevel M τ i := fun i => congrFun hImageEq i
  have hn : thetaConstantAtLevel M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * ratIndicator M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, ratIndicator]
  refine ⟨upperTriangularCoords τ, ⟨by show sym (upperTriangularCoords τ) ∈ siegelProof g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply hProdNeZero
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [thetaCoordinates3, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [thetaCoordinates3, Option.elim_some, valueRatio, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem prime_ideal_realization : PrimeIdealRealizationFromInputs := by
  intro hSum8 hSpec12 g M 𝒯 hL c₀ T hT W hW hNonzero
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (thetaCoordinates3 M c₀ T '' {v ∈ SampleDomain M c₀ T | sym v ∈ W}),
    vanishingIdeal_image_isPrime hSum8 hSpec12 hcard hW hNonzero, fun x hx => ?_,
    fun v hWitness => mem_zeroLocus_iff_mem hSpec12 hcard hW hWitness⟩
  refine mem_image_of_vanishing hSum8 hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, hWitness, rfl⟩
  exact hp v hWitness.1

end Siegel2.AnalyticUniformization
