module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private def FullVanishingAt (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
    (∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      HasTraceExpansion g L (ρ * k) (fun τ => aeval (twistValue σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → aeval (thetaFrameValue M τ) G = 0

private abbrev TwistIndex (g M : ℕ) : Type :=
  {p : (Characteristic g M ≃ Characteristic g M) × (Characteristic g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem twistValue_refl_one {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    twistValue (Equiv.refl (Characteristic g M)) (fun _ => 1) τ = thetaFrameValue M τ := by
  funext x
  cases x <;> simp [twistValue, thetaFrameValue]

private theorem hasTraceExpansion_mono {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : HasTraceExpansion g L t F) :
    HasTraceExpansion g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem rename_inl_isWeightedHomogeneous {g M k : ℕ}
    {G : MvPolynomial (Characteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : Characteristic g M → Characteristic g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (thetaFrameWeight g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [thetaFrameWeight]

private theorem nullVanishingAt_of_full {g M L : ℕ} {ρ : ℝ} (h : FullVanishingAt g M L ρ) :
    NullSiegelVanishingAt g M L ρ := by
  intro k G hk hG hexp τ hτ
  have e : ∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (fun τ => aeval (twistValue σ ζ τ)
        (rename (Sum.inl : Characteristic g M → Characteristic g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * thetaConstant M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have hv := h k _ hk (rename_inl_isWeightedHomogeneous hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact hexp σ ζ hζ) τ hτ
  rw [aeval_rename] at hv
  exact hv

private theorem fullVanishingAt_zero {M L : ℕ} : FullVanishingAt 0 M L 1 := by
  intro k G hk _ hexp τ hτ
  obtain ⟨a, ha, hsum⟩ := hexp (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [siegelExponentTrace, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : SiegelIndex 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : SiegelIndex 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have hv : aeval (twistValue (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [twistValue_refl_one] at hv

private theorem twistIndex_finite {g M : ℕ} (hM : 0 < M) : Finite (TwistIndex g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : TwistIndex g M → (Characteristic g M ≃ Characteristic g M) ×
      (Characteristic g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ hEq
  simp only [e, Prod.mk.injEq] at hEq
  obtain ⟨h1, h2⟩ := hEq
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem size_transform (hAct : SymplecticActionSiegel) (hI : ImagDetTransform) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {h : ℂ}
    (hh : h ^ 2 = (symplecticDenominator γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((symplecticAction γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (symplecticDenominator γ τ).det ≠ 0 :=
    (hAct g γ hγ τ hτ).1.ne_zero
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  have hnd : ‖(symplecticDenominator γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have hpow : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), hpow]
  field_simp

private theorem fullVanishingAt_succ (hTM : TwistModular) (hTC : TwistContinuous)
    (hAct : SymplecticActionSiegel) (hI : ImagDetTransform) (hR : SiegelReduction)
    (hMax : SiegelMaxAttained)
    (hProjectiveLineFourPlaces : SiegelLineMaximum) (hCusp : SiegelCuspDecayStep) {g M L : ℕ} (hM2 : 2 ∣ M)
    (hM0 : 0 < M) (hL0 : 0 < L) {ρ' : ℝ} (hnull : NullSiegelVanishingAt g M L ρ') :
    ∃ ρ, FullVanishingAt (g + 1) M L ρ := by
  obtain ⟨ρs, hs⟩ := hCusp g M L hM2 hM0 hL0 ρ' hnull
  obtain ⟨c, hc, hred⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := hProjectiveLineFourPlaces (g + 1) L c hL0 hc
  refine ⟨max ρs ρ₀, fun k G hk hG hexp τ hτ => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexps : ∀ (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M)
      (ζ : Characteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      HasTraceExpansion (g + 1) L (ρs * k) (fun τ => aeval (twistValue σ ζ τ) G) :=
    fun σ ζ hζ => hasTraceExpansion_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hk0) (hexp σ ζ hζ)
  have := twistIndex_finite (g := g + 1) hM0
  let j₀ : TwistIndex (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (TwistIndex (g + 1) M) := ⟨j₀⟩
  let F : TwistIndex (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (twistValue i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, hτ₀, hred₀, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (TwistIndex (g + 1) M) F hc
    (by positivity) hred (fun i => hTC _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := hTM (g + 1) M hM2 hM0 γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact size_transform hAct hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG hexps ε hε
      exact ⟨R, fun i τ hτ hredτ hRτ => hR' i.1.1 i.1.2 i.2 τ hτ hredτ hRτ⟩)
  have hzero : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (hasTraceExpansion_mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0) (hexp i.1.1 i.1.2 i.2)) hτ₀ hred₀
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [hzero, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have hv := norm_eq_zero.mp hn
  simpa [F, j₀, twistValue_refl_one] using hv

theorem siegelVanishingOfSplit_holds : SiegelVanishingOfSplit := by
  intro hTM hTC hAct hI hR hMax hProjectiveLineFourPlaces hCusp g M hM2 hM0 L hL0
  have key : ∀ g : ℕ, ∃ ρ, FullVanishingAt g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, fullVanishingAt_zero⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact fullVanishingAt_succ hTM hTC hAct hI hR hMax hProjectiveLineFourPlaces hCusp hM2 hM0 hL0
        (nullVanishingAt_of_full h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG hexp => hρ k G hk hG hexp⟩

end AbcNumberFields.ThetaHeights
