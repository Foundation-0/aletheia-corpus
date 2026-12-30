import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex

variable {g M : ℕ}

private theorem eval_smul_of_isHomogeneous {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

private theorem isPrime_vanishingIdeal_theta_image (j2 : J2) (f5 : F5) {c₀ : LevelCharacteristic g M}
    {T : Finset (LevelCharacteristic g M)} (hcard : T.card = 4 ^ g) {W : Set (Pt g)}
    (hW : Subvariety (thForms M) W) (hne : ∃ v ∈ ThetaModelDomain M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (thetaAffineCoord M c₀ T '' {v ∈ ThetaModelDomain M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, hWS⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, hWv₀⟩ := hne
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, hWv₀⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (f5 g M c₀ T hcard).1 f
    obtain ⟨F', hF', hFf'⟩ := (f5 g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ thForms M, Closed (thForms M) {τ ∈ siegel g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ siegel g | F τ = 0} ∪ {τ ∈ siegel g | F' τ = 0} := by
      intro τ hτ
      have hτs : τ ∈ siegel g := by rw [hWS] at hτ; exact hτ.1
      have hsym : sym (upperTriangleCoords τ) = τ := ((j2 g).1 τ hτs)
      have hHS : upperTriangleCoords τ ∈ HS g := by show sym (upperTriangleCoords τ) ∈ siegel g; rw [hsym]; exact hτs
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨hOm, hfne⟩ := (hFf _ hHS).1 (by rw [hsym]; exact hcon.1 hτs)
      obtain ⟨-, hf'ne⟩ := (hFf' _ hHS).1 (by rw [hsym]; exact hcon.2 hτs)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨upperTriangleCoords τ, ⟨hOm, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne hf'ne
    have hmem : ∀ (G : Pt g → ℂ) (p : MvPolynomial (Option (LevelCharacteristic g M)) ℂ),
        (∀ v ∈ HS g, (G (sym v) ≠ 0 ↔ v ∈ ThetaModelDomain M c₀ T ∧ MvPolynomial.eval (thetaAffineCoord M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ siegel g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (thetaAffineCoord M c₀ T '' {v ∈ ThetaModelDomain M c₀ T | sym v ∈ W}) := by
      intro G p hGp hWG
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨hOm, hvW⟩, rfl⟩
      by_contra hne0
      exact (hGp v hOm.1).2 ⟨hOm, hne0⟩ (hWG hvW).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' hFf' h)

private theorem theta_mem_zeroLocus_iff (f5 : F5) {c₀ : LevelCharacteristic g M} {T : Finset (LevelCharacteristic g M)}
    (hcard : T.card = 4 ^ g) {W : Set (Pt g)} (hW : Subvariety (thForms M) W) {v : SymmetricCoordinateSpace g}
    (hv : v ∈ ThetaModelDomain M c₀ T) :
    thetaAffineCoord M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
                     (MvPolynomial.vanishingIdeal ℂ (thetaAffineCoord M c₀ T '' {u ∈ ThetaModelDomain M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun hvW => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨hv, hvW⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, hWS⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ,
      (∀ u ∈ ThetaModelDomain M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (thetaAffineCoord M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (thetaAffineCoord M c₀ T '' {u ∈ ThetaModelDomain M c₀ T | sym u ∈ W}) := by
    intro F hFS f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, huW⟩, rfl⟩
    rw [hWS] at huW
    exact (hf u hu).1 (huW.2 F hFS)
  rw [hWS]
  refine ⟨hv.1, fun F hFS => ?_⟩
  obtain ⟨f, hf⟩ := (f5 g M c₀ T hcard).2 F (hS hFS)
  exact (hf v hv).2 (hx f (hfP F hFS f hf))

private theorem mem_theta_image_of_forall_eval {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (j2 : J2)
    (hB : Base g M c 𝒯) {c₀ : LevelCharacteristic g M} {T : Finset (LevelCharacteristic g M)} (hT : T ∈ 𝒯)
    (x : Option (LevelCharacteristic g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (LevelCharacteristic g M)) ℂ,
      (∀ v ∈ ThetaModelDomain M c₀ T, MvPolynomial.eval (thetaAffineCoord M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ thetaAffineCoord M c₀ T '' ThetaModelDomain M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v hv => by
      simp [thetaAffineCoord, ratio, hv.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v hv => by
      obtain ⟨-, hn, hχ⟩ := hv
      unfold chi at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, thetaAffineCoord, Option.elim_none,
        Option.elim_some, ratio, chi]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have hprod : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have hvan : ∀ (k : ℕ) (Q : MvPolynomial (LevelCharacteristic g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ siegel g, MvPolynomial.eval (thetaNull₂ M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ hzero
    have := hx (MvPolynomial.rename some Q) fun v hv => by
      rw [MvPolynomial.eval_rename]
      have hratio : thetaAffineCoord M c₀ T v ∘ some = (thetaNull₂ M (sym v) c₀)⁻¹ • thetaNull₂ M (sym v) := by
        funext i
        simp [thetaAffineCoord, ratio, div_eq_inv_mul]
      rw [hratio, eval_smul_of_isHomogeneous hQ, hzero _ hv.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, hys⟩ := hB.image (fun i => x (some i)) ⟨T, hT, hprod⟩ hvan
  have hsym : sym (upperTriangleCoords τ) = τ := (j2 g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * thetaNull₂ M τ i := fun i => congrFun hys i
  have hn : thetaNull₂ M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * chi M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, chi]
  refine ⟨upperTriangleCoords τ, ⟨by show sym (upperTriangleCoords τ) ∈ siegel g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply hprod
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [thetaAffineCoord, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [thetaAffineCoord, Option.elim_some, ratio, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem thetaImagePrimeIdealImplication_holds : ThetaImagePrimeIdealImplication := by
  intro j2 f5 g M 𝒯 hL c₀ T hT W hW hne
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (thetaAffineCoord M c₀ T '' {v ∈ ThetaModelDomain M c₀ T | sym v ∈ W}),
    isPrime_vanishingIdeal_theta_image j2 f5 hcard hW hne, fun x hx => ?_,
    fun v hv => theta_mem_zeroLocus_iff f5 hcard hW hv⟩
  refine mem_theta_image_of_forall_eval j2 hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hp v hv.1

end SiegelZilberPink.AxSchanuelOnArc
