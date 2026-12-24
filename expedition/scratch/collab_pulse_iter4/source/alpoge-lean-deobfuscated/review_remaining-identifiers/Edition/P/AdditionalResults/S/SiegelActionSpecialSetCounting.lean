/- Reading edition
Studies the arithmetic action of the symplectic group on Siegel space, proving action
laws, stability of admissible data, finiteness of translates and saturation of special
sets, then assembles a counting bound for special points.
-/

import P.AdditionalResults.H.HomogeneousEquationsAndPointCounting
import P.AdditionalResults.S.SpecialPointDegreeTransfer

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.Polynomial5
open Siegel2 Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmetic_action_mul_and_mem (hL2 : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) ∧ act2 δ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := by
    ext i j
    simp [intToRat, Matrix.mul_apply]
  obtain ⟨hTauSpec, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hTauSpec⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem action_one6 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  have hMapOne : intToRat (1 : SubFamily g).1 = 1 := by
    ext i j
    simp [intToRat, Matrix.one_apply]
  rw [(hL2 g).1, hMapOne, ((hL2 g).2.2.1 τ).1]

theorem arithmetic_action_inv_action (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ⁻¹.1 (act2 γ.1 τ) = τ := by
  rw [← (arithmetic_action_mul_and_mem hL2 _ _ hτ).1, inv_mul_cancel, action_one6 hL2]

theorem image_mul_stabilizer_eq (hL2 : GramDeterminantBounds) {M : ℕ} {V : Set (CoordinateFamily g)} (hV : Closed2 (thetaForms M) V)
    (hinv : orbitSet (diagonal_equalizer_stable g M) V = V) (γ h : SubFamily g) (hh : h ∈ diagonal_equalizer_stable g M) :
    act2 (γ * h).1 '' V = act2 γ.1 '' V := by
  have hVs : V ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ diagonal_equalizer_stable g M, ∀ τ ∈ V, act2 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨act2 h.1 τ, hmem h hh τ hτ, ((arithmetic_action_mul_and_mem hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨act2 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (arithmetic_action_mul_and_mem hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem exists_admissible_translate (hL2 : GramDeterminantBounds) (hHeightLower3 : LieDomainTransportByIsomorphism) (γ : SubFamily g) {p : CoordinateFamily g} (hp : p ∈ siegelProof g)
    {𝔥 : Lie g} {N : ℕ} (hA : IsAdmissibleExtension 𝔥 p) (hSdEq : hFinMod 𝔥 p = sd p) (hD : PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N) :
    ∃ hPrime7 : Lie g, IsAdmissibleExtension hPrime7 (act2 γ.1 p) ∧ hFinMod hPrime7 (act2 γ.1 p) = sd (act2 γ.1 p) ∧ PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hAlphaSpec, hAlphaAux⟩ := hHeightLower3 g _ hα
  obtain ⟨hPrime7, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hAlphaAux 𝔥 hPrime7 h'
  obtain ⟨-, -, hadm, -, hTauAux⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨hPrime7, hadm hA, by rw [hTauAux, hSdEq, (hAlphaSpec p hp).2.1], hden γ rfl N hD⟩

theorem sd_arithmetic_action (hL2 : GramDeterminantBounds) (hHeightLower3 : LieDomainTransportByIsomorphism) (γ : SubFamily g) {p : CoordinateFamily g} (hp : p ∈ siegelProof g) :
    sd (act2 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((hHeightLower3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem admissible_of_cell_projection_cancels (hStabCompat : SubvarietyBasicProperties) (hBlockLie : BlockLieProducts) (hTorsion9 : TorsionCriterion) {𝔥 : Lie g} {N : ℕ} {v : TensorMatrix g ℤ}
    {p q : CoordinateFamily g} (hA : IsAdmissibleExtension 𝔥 p) (hSdEq : hFinMod 𝔥 p = sd p) (hWitness : IsCellProjection 𝔥 N v) (hq : q ∈ siegelProof g)
    (hk : PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : IsAdmissibleExtension 𝔥 q ∧ hFinMod 𝔥 q = sd q := by
  obtain ⟨hTorsionCompat, hdom, hdn, hda, -⟩ := (hBlockLie g p).2.1 𝔥 hA
  have hnq : TorsionMatrixCompatibility 𝔥 q := (hTorsion9 g 𝔥 N v p hTorsionCompat hWitness q hq).1 hk
  have hQMemDomain : q ∈ domain2 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hQMemDomain, ?_⟩
  rw [((hStabCompat g 𝔥 p hTorsionCompat).2.1 q (hdom ▸ hQMemDomain)).2.2, hSdEq, hs]

theorem exists_bounded_cancelling_cell_projection (hBlockLie : BlockLieProducts) (hTorsion9 : TorsionCriterion) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, IsReduced3 c τ → TorsionMatrixCompatibility 𝔩 τ →
      PrimePowerOrbitLocalSpec (𝔩 : Set (MatrixFamily g ℚ)) N → ∃ v : TensorMatrix g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : MatrixFamily g ℤ, intToRat (map_mem2 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • intToRat A - intToRat (map_mem2 v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : CoordinateFamily g} (hτ : IsReduced3 c τ) {𝔥 : Lie g} {N : ℕ} (hNLeT4 : N ≤ T)
    (hA : IsAdmissibleExtension 𝔥 τ) (hD : PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N) :
    ∃ v : TensorMatrix g ℤ, IsCellProjection 𝔥 N v ∧ PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hTorsionCompat : TorsionMatrixCompatibility 𝔥 τ := ((hBlockLie g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hWitness⟩ := hC 𝔥 τ N hτ hTorsionCompat hD
  have hp : IsCellProjection 𝔥 N v := ⟨hD.1, hWitness⟩
  refine ⟨v, hp, (hTorsion9 g 𝔥 N v τ hTorsionCompat hp τ hA.1).2 hTorsionCompat, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast hNLeT4
  have hNCastNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem cast_matrix_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by
  simpa [intToRat] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem arithmetic_action_one3 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [(hL2 g).1, show intToRat ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 by simp [intToRat]]
  exact ((hL2 g).2.2.1 τ).1

theorem arithmeticAction_mem_of_terms (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).1

theorem arithmetic_action_mul3 (hL2 : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, cast_matrix_mul]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ (hDeg16 δ).1

theorem arithmetic_action_neg (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (-γ.1) τ = act2 γ.1 τ := by
  obtain ⟨hq, hDeg16, h1, hα⟩ := hL2 g
  have hm : (-1 : MatrixFamily g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : intToRat (-γ.1) = -1 * intToRat γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem saturate_level_subgroup_eq (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hl : GradingRep g M 𝒯)
    {Γ : Subgroup (SubFamily g)} (hΓ : Over Γ M) {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) :
    orbitSet Γ (orbitSet (diagonal_equalizer_stable g M) D) = orbitSet Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.hLiftCongr s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (arithmetic_action_mul3 hL2 γ s (hD hτ')).symm
    · let t : SubFamily g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [arithmetic_action_mul3 hL2 γ t (hD hτ')]
      exact congrArg (act2 γ.1) (arithmetic_action_neg hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (diagonal_equalizer_stable g M).one_mem, τ', hτ', (arithmetic_action_one3 hL2 τ').symm⟩, rfl⟩

theorem translates_finite (hL2 : GramDeterminantBounds) {M : ℕ} (hst : (diagonal_equalizer_stable g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (thetaForms M) W → orbitSet (diagonal_equalizer_stable g M) W = W) (Γ : Subgroup (SubFamily g))
    {W : Set (CoordinateFamily g)} (hW : Closed2 (thetaForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act2 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act2 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act2 s.1 (act2 (s⁻¹).1 τ) = τ
    rw [← arithmetic_action_mul3 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmetic_action_one3 hL2]
  have := hst
  refine (Set.finite_range fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => (fun τ => act2 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
  refine ⟨(γ : SubFamily g ⧸ diagonal_equalizer_stable g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmetic_action_mul3 hL2 γ s (hWs hτ)

theorem special_iff_exists_level_special (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} (hΓ : Over Γ M) (S' : Set (CoordinateFamily g)) :
    IsSpecialSet Γ S' ↔ ∃ S, IsSpecialSet (diagonal_equalizer_stable g M) S ∧ S' = F.hom_isSaturated (fun (γ : SubFamily g) τ => act2 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain2 𝔥 ⊆ siegelProof g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNonzero, rfl⟩
    exact ⟨orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥), ⟨𝔥, hNonzero, rfl⟩, (saturate_level_subgroup_eq hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, hNonzero, saturate_level_subgroup_eq hL2 hl hΓ (hdom 𝔥)⟩

theorem exists_theta_permutation_twist (hA2 : SecondAuxIndex) (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯} (hl : GradingRep g M 𝒯) (γ : SubFamily g) : ∃ (π : LayeredIndex g M → LayeredIndex g M) (ζ : LayeredIndex g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ siegelProof g, NonzeroScalarProportional (fun i => ζ i * thetaConstantAtLevel M τ (π i)) (thetaConstantAtLevel M (act2 γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : thetaConstantAtLevel M (act2 γ.1 τ) = s • fun i => ζ (π.symm i) * thetaConstantAtLevel M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (arithmeticAction_mem_of_terms hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem subgroup_index_le (hA2 : SecondAuxIndex) (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯} (hl : GradingRep g M 𝒯) :
    (diagonal_equalizer_stable g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using exists_theta_permutation_twist hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (LayeredIndex g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := LayeredIndex g M → LayeredIndex g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : SubFamily g ⧸ diagonal_equalizer_stable g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (arithmeticAction_mem_of_terms hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (arithmeticAction_mem_of_terms hL2 q.out⁻¹ hτ)
      rw [← arithmetic_action_mul3 hL2 _ _ hτ, mul_inv_cancel, arithmetic_action_one3 hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [arithmetic_action_mul3 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem eval_eq_zero_iff_of_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : NonzeroScalarProportional x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, PrimeFiltrationFamily.eval_smul_homogeneous3 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem thetaCutOut_image (hA2 : SecondAuxIndex) (hL2 : GramDeterminantBounds) {M δ : ℕ} {𝒯} (hl : GradingRep g M 𝒯) (γ : SubFamily g) {V : Set (CoordinateFamily g)}
    (hV : IsCutOutByThetaEquations Set.univ M δ V) : IsCutOutByThetaEquations Set.univ M δ (act2 γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := exists_theta_permutation_twist hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ siegelProof g, ∀ P ∈ 𝒢, eval (thetaConstantAtLevel M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (thetaConstantAtLevel M (act2 γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [eval_eq_zero_iff_of_homogeneous hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨arithmeticAction_mem_of_terms hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (arithmeticAction_mem_of_terms hL2 γ hτ.1) P hP, arithmetic_action_inv_action hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨arithmeticAction_mem_of_terms hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← arithmetic_action_mul3 hL2 _ _ hτ.1, mul_inv_cancel, arithmetic_action_one3 hL2]⟩

theorem exists_iterated_lift_of_card_gt (f : IsTrivialOn) {M : ℕ} {𝒯} {𝔉 : CoordinateFamily g → Prop} {c K B ε : ℝ} (hl : GradingRep g M 𝒯) (hLevel16 : AnalyticUniformizationAtLevel g M)
    (hFundamentalDomain : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, 𝔉 (act2 γ.1 τ)) (hCoordBound12 : ∀ τ, 𝔉 τ → IsReduced3 c τ) (hCS : projectionEntryBound g c K) (hK1 : 1 ≤ K)
    {V : Set (CoordinateFamily g)} (hV : Closed2 (thetaForms M) V)
    (hC : ∀ (γ : SubFamily g) (T : ℝ) (S : Finset (CoordinateFamily g)) (v : CoordinateFamily g → TensorMatrix g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ act2 γ.1 '' V ∧ 𝔉 p ∧ PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → CoordinateFamily g) (w : ℂ → TensorMatrix g ℂ),
        LocalModelGrowth τ ∧ IsHolomorphicAtIdentity (partitionEntropy w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ act2 γ.1 '' V ∧ PreservesPeriodFlag (w t) (τ t))
    (r T : ℕ) (S : Finset (CoordinateFamily g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) (pointSpecialClosure M p) = r ∧ ∃ N ≤ T, HasSpecialLevel M (pointSpecialClosure M p) N)
    (hDistinct7 : ∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (thetaConstantAtLevel M p) (thetaConstantAtLevel M q) → p = q)
    (hcard : ((diagonal_equalizer_stable g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.IsOptimalAt (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) V p := by
  classical
  have hL2 := f.hLTwo
  have hStabCompat := f.domain_spec
  have hBlockLie := f.hStabilizer
  have hHeightLower3 := f.hRouting2
  have hTorsion9 := f.torsion_criterion
  have hFirstProperty := f.reduction_spec
  have hTauProperty := f.count_bound4
  have hThirdProperty := f.transfer_spec
  obtain ⟨hstab, -, hfin, -, hclosed, hClosedAux, -, -⟩ := f.hSecondAux2 g M 𝒯 hl
  have hVs : V ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := SubFamily g ⧸ diagonal_equalizer_stable g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hOutBound := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (diagonal_equalizer_stable g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : SubFamily g, τ ∈ siegelProof g → 𝔉 (act2 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ siegelProof g
    · obtain ⟨γ, hγ⟩ := hFundamentalDomain τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose classRep hCycle using hγ
  let cls : CoordinateFamily g → Q := fun p => (classRep p : Q)
  have hout : ∀ p, act2 (Quotient.out (cls p)).1 '' V = act2 (classRep p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) (classRep p)
    change act2 (Quotient.out (QuotientGroup.mk (classRep p) : Q)).1 '' V = _
    rw [hh]
    exact image_mul_stabilizer_eq hL2 hV (hClosedAux V hV) _ _ h.2
  have hOneLeT : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTPowEq : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set classFiber := S.filter fun p => cls p = x with hSx
  have hClassFiberMem : ∀ p ∈ classFiber, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hSPointSpec : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, IsAdmissibleExtension 𝔥 (act2 (classRep p).1 p) ∧
      hFinMod 𝔥 (act2 (classRep p).1 p) = sd (act2 (classRep p).1 p) ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, hNLeT4, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hFirstProperty g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hSdEq, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨hPrime7, h'⟩ := exists_admissible_translate hL2 hHeightLower3 (classRep p) hps hA hSdEq hD
    exact ⟨hPrime7, N, hNLeT4, h'⟩
  have hWitness : ∀ τ : CoordinateFamily g, ∃ v : TensorMatrix g ℤ, (∃ p ∈ S, τ = act2 (classRep p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      IsAdmissibleExtension 𝔥 τ ∧ hFinMod 𝔥 τ = sd τ ∧ IsCellProjection 𝔥 N v ∧ PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = act2 (classRep p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, hNLeT4, hA, hSdEq, hD⟩ := hSPointSpec p hp
      obtain ⟨v, hv1, hVSpec, hVAux⟩ := exists_bounded_cancelling_cell_projection hBlockLie hTorsion9 hCS le_rfl hK0
        (hCoordBound12 _ (hCycle p (hVs (hS p hp).1))) hNLeT4 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hSdEq, hv1, hVSpec, hVAux⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose intLift hvf using hWitness
  set S' := classFiber.image fun p => act2 (classRep p).1 p with hS'
  have hinj : Set.InjOn (fun p => act2 (classRep p).1 p) classFiber := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hClassFiberMem p hp
    obtain ⟨hFiberMem5, hFiberSpec3⟩ := hClassFiberMem q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hFiberMem5).1
    have hInvMulMemSubgroup : ((classRep p)⁻¹ * classRep q) ∈ diagonal_equalizer_stable g M := QuotientGroup.eq.1 (hpx.trans hFiberSpec3.symm)
    have hpq' : p = act2 ((classRep p)⁻¹ * classRep q).1 q := by
      rw [(arithmetic_action_mul_and_mem hL2 _ _ hqs).1, ← show act2 (classRep p).1 p = act2 (classRep q).1 q from hpq,
        arithmetic_action_inv_action hL2 _ hps]
    have := (hstab _).1 hInvMulMemSubgroup q hqs
    rw [← hpq'] at this
    exact (hDistinct7 q hFiberMem5 p hpS this).symm
  have hImageCardEq : S'.card = classFiber.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, hCSpec, hTauSpec2, hTauZeroEq2, hw0, hrk, hResidue⟩ := hOutBound x (K * (T : ℝ) ^ 2) S' intLift
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hClassFiberMem p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hCycle p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hImageCardEq]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hTPowEq]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hFiberMem5, hFiberSpec3⟩ := hClassFiberMem q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hQPrimeMemS, -⟩ := hClassFiberMem q' hq'
  have hqs := hVs (hS q hFiberMem5).1
  obtain ⟨𝔥, N, hA, hSdEq, hNAux, -, -⟩ := hvf _ ⟨q', hQPrimeMemS, rfl⟩
  have hMappedMatrixSpec : PreservesPeriodFlag ((intLift (act2 (classRep q').1 q')).map (Int.cast : ℤ → ℂ)) (act2 (classRep q).1 q) := by
    have := (hResidue 0 (Metric.mem_ball_self one_pos)).2
    rwa [hTauZeroEq2, hw0] at this
  have hActionSdEq : sd (act2 (classRep q).1 q) = sd (act2 (classRep q').1 q') := by
    rw [sd_arithmetic_action hL2 hHeightLower3 _ hqs, sd_arithmetic_action hL2 hHeightLower3 _ (hVs (hS q' hQPrimeMemS).1), (hSPointSpec q hFiberMem5).1,
      (hSPointSpec q' hQPrimeMemS).1]
  obtain ⟨hA₁, hASecond⟩ := admissible_of_cell_projection_cancels hStabCompat hBlockLie hTorsion9 hA hSdEq hNAux
    (arithmetic_action_mul_and_mem hL2 1 (classRep q) hqs).2 hMappedMatrixSpec hActionSdEq
  have hA₀ : IsAdmissibleExtension 𝔥 (τ 0) := by rw [hTauZeroEq2]; exact hA₁
  have hTauZeroSdEq : hFinMod 𝔥 (τ 0) = sd (τ 0) := by rw [hTauZeroEq2]; exact hASecond
  have hTauConclusion := hTauProperty g M 𝒯 hl hLevel16 (act2 (Quotient.out x).1 '' V) 𝔥 N (intLift (act2 (classRep q').1 q')) τ w
    (hclosed _ V hV) hCSpec hTauSpec2 hrk hw0 hNAux hA₀ hTauZeroSdEq hResidue
  have hVx : act2 (Quotient.out x).1 '' V = act2 (classRep q).1 '' V := by rw [← hFiberSpec3]; exact hout q
  rw [hTauZeroEq2, hVx] at hTauConclusion
  exact ⟨q, hFiberMem5, hThirdProperty g M 𝒯 hl (classRep q) V q hVs hqs hTauConclusion⟩

theorem counting_bound_of_uniformization (f : IsTrivialOn) {M b δ n : ℕ} {𝒯} {𝔉 : CoordinateFamily g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : GradingRep g M 𝒯) (hLevel16 : AnalyticUniformizationAtLevel g M)
    (hFundamentalDomain : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, 𝔉 (act2 γ.1 τ)) (hCoordBound12 : ∀ τ, 𝔉 τ → IsReduced3 c τ) (hCS : projectionEntryBound g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : countingYieldsCurve g M 𝔉 C) :
    HasExceptionalPointCountBound (siegelProof g) (thetaConstantAtLevel M) (pointSpecialClosure M) (HasSpecialLevel M) δ n ((diagonal_equalizer_stable g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS hDistinct7 hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := exists_iterated_lift_of_card_gt f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl hLevel16 hFundamentalDomain hCoordBound12 hCS hb' (hV.closure_subset2 subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (thetaCutOut_image f.hSecondAux2 f.hLTwo hl γ hV)) r T S hT hS hDistinct7 h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((diagonal_equalizer_stable g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end GrowthBounds.Polynomial5
