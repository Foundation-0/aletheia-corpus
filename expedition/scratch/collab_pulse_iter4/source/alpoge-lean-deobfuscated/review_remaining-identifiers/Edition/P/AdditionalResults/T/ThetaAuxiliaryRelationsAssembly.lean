/- Reading edition
Combines translation rules, interpolation decay, Galois descent, the level group and
covering bounds to produce nontrivial linear relations among shifted theta functions
vanishing at dyadic points along a lattice direction.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma expTwoPiI_intCast (z : ℤ) : hIdem4 z = 1 := by
  rw [hIdem4, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma expTwoPiI_pow (t : ℝ) (q : ℕ) : hIdem4 t ^ q = hIdem4 (q * t) := by
  rw [hIdem4, hIdem4, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_expTwoPiI2 (t : ℝ) : ‖hIdem4 t‖ = 1 := by
  rw [hIdem4, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma quadraticForm_smul (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    normSq2 E J (c • x) = c ^ 2 * normSq2 E J x := by
  simp only [normSq2, logDeriv2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma shifted_theta_eq_root_mul (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ twistedTranslate E (survives N a) θ (survives N b) = ζ * θ (survives N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, survives N c = (1 / (N : ℝ)) • augmentedCoords c := by
    intro c; funext i; simp only [survives, augmentedCoords, Pi.smul_apply, smul_eq_mul]; ring
  have hint : augmentedCoords a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ augmentedCoords b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [augmentedCoords, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : logDeriv2 E (survives N a) (survives N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [logDeriv2, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2), ?_, ?_⟩
  · rw [expTwoPiI_pow, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, expTwoPiI_intCast]
  · rw [twistedTranslate, add_comm (survives N b)]
    congr 2
    funext i
    simp only [survives, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma norm_shifted_theta_le {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : IntegralBoundedRelation k θ η) (y x : ι → ℝ) : ‖twistedTranslate E y θ x‖ ≤ Real.exp η := by
  rw [twistedTranslate, norm_mul, norm_expTwoPiI2, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma isIntegral_shifted_theta {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : IntegralBoundedRelation k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (twistedTranslate E (survives N a) θ (survives N b)) := by
  obtain ⟨ζ, hζ, he⟩ := shifted_theta_eq_root_mul E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma norm_galois_shifted_theta_le {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : IntegralBoundedRelation k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (twistedTranslate E (survives N a) θ (survives N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := shifted_theta_eq_root_mul E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrank_le_mul_card_of_fixing (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (hkLeK : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict hkLeK
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv hkLeK).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict hkLeK x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma norm_combination_interpolation_le (hA1 : FirstAuxIndex) (hGradient : hHost) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (hFamily29 : thetaChar E J θ) (hD : IntegralBoundedRelation k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < normSq2 E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * twistedTranslate E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * twistedTranslate E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * normSq2 E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, hA1Mid, hsum⟩ := hA1 ι E J
  have hf : IsHolomorphicAtIdentity E J fun x => ∑ i, ξ i * twistedTranslate E (Y i) θ x :=
    hsum r ξ (fun i => twistedTranslate E (Y i) θ) fun i => hA1Mid (Y i) θ hFamily29.holomorphic
  have hβ : ∀ x, ‖∑ i, ξ i * twistedTranslate E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * twistedTranslate E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * twistedTranslate E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_shifted_theta_le hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * twistedTranslate E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * normSq2 E J w)) :=
        hGradient ι E J (fun x => ∑ i, ξ i * twistedTranslate E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma decomp_add (N : ℕ) (a b : ι → ℤ) : reduce2 N (a + b) = reduce2 N a + reduce2 N b := by
  funext i; simp [reduce2]

omit [Fintype ι] [DecidableEq ι] in
private lemma reduce_zsmul (N : ℕ) (z : ℤ) (a : ι → ℤ) : reduce2 N (z • a) = z • reduce2 N a := by
  funext i; simp [reduce2]

omit [Fintype ι] [DecidableEq ι] in
private lemma reduce_nsmul (N c : ℕ) (a : ι → ℤ) : reduce2 N (c • a) = c • reduce2 N a := by
  funext i; simp [reduce2]

omit [Fintype ι] [DecidableEq ι] in
private lemma decomp_val_eq (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    reduce2 N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [reduce2]

theorem algebraic_integer_galois_of_inputs : FirstAuxIndex → hHost → VanishingCombinationExists → PointMorphisms → LevelFourPeriodicVectorsFixed → recursive_bound_spec → IdentityPrincipleOnCover → hTwoLeC := by
  intro hA1 hGradient hBBound hOneLe hMulVec hBase hDPos ι _ _ E J θ k _ η L N' M ω y hFamily29 hD hN' hL hω hOmega3 hGalois hM
    hy hineq n
  obtain ⟨hMulVecFst, hshift, hMulVecRest⟩ := hMulVec ι E J θ hFamily29
  obtain ⟨N, hNDef⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNDef]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, hmDef⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have hNEven : Even N := ⟨2 ^ n * M * N', by rw [hNDef]; ring⟩
  have hNCast : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [hNDef]; push_cast; ring
  have hmCast : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [hmDef]; push_cast; ring
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hNPrimePos3 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun pairAB : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    constrainedValue E θ N pairAB.1 pairAB.2) ∪ {hIdem4 (1 / (2 * N ^ 2))} with hV
  have hVFinite : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have hVIntegral : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (isIntegral_shifted_theta (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [expTwoPiI_pow, h1, expTwoPiI_intCast]
      exact isIntegral_one
  obtain ⟨K, hKSpec11, hKProp, hkLeK, hVK, hKSpec⟩ := hOneLe k V hVFinite hVIntegral
  have := hKSpec11
  have := hKProp
  have hThetaMemK : ∀ a b, constrainedValue E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have hInvSqMem : hIdem4 (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, hFamilySpec8, h𝒢⟩ := hBase ι E J θ k K η N m L hThetaMemK hFamily29 hD hN hNEven hkLeK hInvSqMem hKSpec hGalois
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let exists_level_reduction_cover : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => reduce2 N (m • a)
      map_zero' := by funext i; simp [reduce2]
      map_add' := fun a b => by rw [smul_add, decomp_add] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map exists_level_reduction_cover
  let w : ι → ZMod (2 * N ^ 2) := reduce2 N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨constrainedValue E θ N a b, hThetaMemK a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (reduce2 N a) (reduce2 N c) : ℂ) = twistedTranslate E (survives N a) θ (survives N c) :=
    fun a c => hMulVecFst N hN a c
  choose b hb using fun i => hMulVecRest L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => reduce2 N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (reduce2 N c) : ℂ) = twistedTranslate E (y i) θ (survives N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [survives, Pi.smul_apply, nsmul_eq_mul]
    rw [hNCast]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • augmentedCoords ω
  have hPosW : 0 < normSq2 E J ω' := by
    rw [quadraticForm_smul]
    refine mul_pos (by positivity) (hFamily29.right_base_of_compatible_forms.pos _ fun h => hOmega3 ?_)
    funext l; simpa [augmentedCoords] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * normSq2 E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show reduce2 N (m • ω) = 2 ^ n • reduce2 N ((2 * N') • ω)
    rw [reduce_nsmul, reduce_nsmul, smul_smul, hmDef]
    congr 1; ring
  have hFinrankLe : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrank_le_mul_card_of_fixing k K hkLeK _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := hFamilySpec8 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := isIntegral_shifted_theta (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := hKSpec σ
    rw [← hσ']
    exact norm_galois_shifted_theta_le hD hN σ' _ _
  have hGammaAct : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have hFamily : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + reduce2 N c) : ℂ) =
        ∑ i, ξ i * twistedTranslate E (survives N fun l => ((a i l).val : ℤ)) θ (survives N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, decomp_add, decomp_val_eq, decomp_val_eq]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * twistedTranslate E (survives N fun l => ((a i l).val : ℤ)) θ
        (survives N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (reduce2 N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [survives, augmentedCoords, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [hNCast, hmCast]; field_simp
    have hbound := norm_combination_interpolation_le hA1 hGradient hFamily29 hD (fun i => survives N fun l => ((a i l).val : ℤ)) ξ
      (survives N fun l => ((q l).val : ℤ)) ω' hPosW h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + reduce2 N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • reduce2 N ((2 * N') • ω) = _
      rw [reduce_zsmul, reduce_nsmul, ← natCast_zsmul, ← mul_smul]
    have hShiftEq : survives N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        survives N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [survives, augmentedCoords, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [hNCast]; field_simp; ring
    rw [hq, key, hShiftEq]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, hPCardLe, hP₀⟩ := (hDPos ι).1 L M hM
    refine ⟨P₀.image exists_level_reduction_cover, Finset.card_image_le.trans hPCardLe, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (survives N (m • p)) b' hb'
    refine ⟨exists_level_reduction_cover p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (reduce2 N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (reduce2 N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [survives, augmentedCoords, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [hNCast, hmCast]; field_simp
  have hCoeffBound : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < normSq2 E J (augmentedCoords ω) := by
      have h := hPosW
      rw [quadraticForm_smul] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * normSq2 E J (augmentedCoords ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * normSq2 E J ((1 / M : ℝ) • augmentedCoords ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, quadraticForm_smul]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, hXiSpec, hξ⟩ := hBBound K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((hDPos ι).2 N hN) hFinrankLe
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj hGammaAct hFamily hP hCoeffBound
  refine ⟨ξ, hXiSpec, fun j a ha => ?_⟩
  have h := hξ (exists_level_reduction_cover (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : exists_level_reduction_cover (M • a) + (j * M) • w = reduce2 N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show reduce2 N (m • M • a) + (j * M) • reduce2 N ((2 * N') • ω) = _
    rw [decomp_add]
    congr 1
    rw [reduce_zsmul, reduce_nsmul, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [survives, augmentedCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [hNCast, hmCast]; field_simp; ring

end ThetaMatrixArithmetic
