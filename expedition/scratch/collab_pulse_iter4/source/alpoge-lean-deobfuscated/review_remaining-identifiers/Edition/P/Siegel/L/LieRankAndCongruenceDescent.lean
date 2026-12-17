/- Reading edition
Proves rank monotonicity and equality for nested rational Lie subalgebras, descent of
matrix congruences to divisor levels, and invertibility modulo N for Galois-compatible
integer matrix families, then assembles a Galois transport reduction.
-/

import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem eq_of_le_of_finrank_le2 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem finrank_mono2 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem locus_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : CoordinateFamily g) : lieLocus 𝔩 τ ⊆ lieLocus 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem exists_right_inverse_mod (c0 : ArithmeticComputability) {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) :
    ∀ N, 0 < N → ∃ v, CongruentMod N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem finrank_le_of_mapsIntegerSteps (c0 : ArithmeticComputability) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) {ρ : ℂ ≃+* ℂ} {a b : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u)
    {𝔩 liePrime : Lie g} (c : IsModularlyIntertwined u liePrime 𝔩) : Module.finrank ℚ liePrime ≤ Module.finrank ℚ 𝔩 :=
  (finiteness_branch_of_auxiliary_results g u m.action_entry_compatible (exists_right_inverse_mod c0 m) liePrime.toSubmodule 𝔩.toSubmodule c).1
theorem congr_of_dvd_level {ρ : ℂ ≃+* ℂ} {a b x y : CoordinateFamily g} {u v : ℕ → MatrixFamily g ℤ} (m : GaloisCompatibleData ρ a b u) (mv : GaloisCompatibleData ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : CongruentMod N' (v N') (u N')) : CongruentMod N (v N) (u N) :=
  matrix_congr_trans (mv.action_entry_compatible N N' h0 d) (matrix_congr_trans (matrix_congr_of_dvd d c) (matrix_congr_symm (m.action_entry_compatible N N' h0 d)))

theorem target_matches (h2 : GramDeterminantBounds) (hEnergy7 : SubvarietyBasicProperties) (hMinimalLie2 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism) (fieldInput2 : LocalFinitenessAndTranslateLifting) {𝔩 𝔪 : Lie g} {τ x : CoordinateFamily g}
    {Γ : Subgroup (SubFamily g)} (ht : IsMinimalLie 𝔩 τ) (hm : TorsionMatrixCompatibility 𝔪 x) (s : lieLocus 𝔩 τ ⊆ orbitSet Γ (lieLocus 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, HasBoundedDuplicationModel (intToRat γ.1) 𝔪 𝔩 ∧
      act2 γ.1 '' lieLocus 𝔪 x = lieLocus 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((fieldInput2 g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨hMoved, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = hMoved := eq_of_le_of_finrank_le2 (((hMinimalLie2 g 𝔩 τ).2 ht).2.2 hMoved _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((hEnergy7 g 𝔩 _ (n hm)).2.1 τ (h (hEnergy7 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem hLowerBound6 (h2 : GramDeterminantBounds) (hEnergy7 : SubvarietyBasicProperties) (hMinimalLie2 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism) (fieldInput2 : LocalFinitenessAndTranslateLifting) (alg : LieDomainAlgebraicityAndIrreducibility) (c0 : ArithmeticComputability) (c1 : PointMorphisms) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer)
    (slotLabels : DiagonalAbsoluteValueEstimates) (hPowerLower2 : growthStatement) (tr : F.HasPairedFlagTransfer) : ConjugateSubvarietyExistence := by
  intro g M σ τ τ' u 𝔩 slotDegree hInput30 mk ht
  obtain ⟨𝒯, l⟩ := slotDegree.2 M slotDegree.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := slotDegree.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (IsConjugateAtLevel σ.symm u' (2 * M ^ 2)) = IsConjugateAtLevel σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨hStep, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := hPowerLower2 g M σ.symm τ' τ u' 𝔩 τ slotDegree hInput30 mk' ht
  obtain ⟨liftWitness, x₂, y₂, secondSeq, t₂, -, m₂, k₂, s₂⟩ := hPowerLower2 g M σ τ τ' u hStep x₁ slotDegree hInput30 mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have hAlgL := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have hAlgX := (alg g M 𝒯 l).1 hStep x₁ t₁.1
  have s₀ : orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ) ⊆ F.relImage (flip (IsConjugateAtLevel σ u (2 * M ^ 2))) (orbitSet (diagonal_equalizer_stable g M) (lieLocus hStep x₁)) := by
    intro p hp
    rw [← (co.2 _ hAlgL.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := finrank_le_of_mapsIntegerSteps c0 finiteness_branch_of_auxiliary_results m₁ k₁
  have r₂ := finrank_le_of_mapsIntegerSteps c0 finiteness_branch_of_auxiliary_results m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := target_matches h2 hEnergy7 hMinimalLie2 h12 fieldInput2 ht t₂.1 (((subset_arithmetic_saturation h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← orbit_image_eq h2 hγ (lie_domain_subset_siegel liftWitness x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ hAlgX.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : hFinMod hStep x₁ = hFinMod 𝔩 τ := by
    rw [← hAlgL.2, ← hAlgX.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, exists_orbit_subset_with_same_saturation⟩ := slotLabels g M σ τ τ' u hStep x₁ (lieLocus 𝔩 τ) slotDegree mk t₁.1 (hEnergy7 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨blockFamily2, l'⟩ := slotDegree.2 M' a b; (alg g M' blockFamily2 l').2 𝔩 τ ht.1)
    fun p hp => s₀ (subset_arithmetic_saturation h2 _ _ hp)
  obtain ⟨liePrime, -, r', h'⟩ := move h2 h12 δ hStep
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ exists_orbit_subset_with_same_saturation
  obtain ⟨-, e₂, d₂⟩ := (hEnergy7 g liePrime _ (t t₁).1).2.1 τ' hδ
  exact ⟨liePrime, ((hMinimalLie2 g liePrime _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ exists_orbit_subset_with_same_saturation⟩

theorem hC8Le (h2 : GramDeterminantBounds) (hEnergy7 : SubvarietyBasicProperties) (hMinimalLie2 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism) (fieldInput2 : LocalFinitenessAndTranslateLifting) (c0 : ArithmeticComputability) (c2 : hTwoLeC) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) (hPowerLower2 : growthStatement) :
    ConjugateSubvarietyRigidity := by
  intro g M σ τ τ' u 𝔩 liePrime slotDegree hInput30 mk ht ht' rk exists_orbit_subset_with_same_saturation
  have p0 : 0 < 2 * M ^ 2 := by have := slotDegree.1; positivity
  have hX' := lie_domain_subset_siegel liePrime τ'
  constructor
  · obtain ⟨𝔪, x'', x, secondSeq, t₂, gen, m₂, k₂, s₂⟩ := hPowerLower2 g M σ τ τ' u liePrime τ' slotDegree hInput30 mk ht'
    obtain ⟨γ, -, hGammaSpec, e, -⟩ := target_matches h2 hEnergy7 hMinimalLie2 h12 fieldInput2 ht t₂.1 (Γ := diagonal_equalizer_stable g M)
      (fun p hp => let ⟨q, hq, r⟩ := exists_orbit_subset_with_same_saturation _ p0 p hp; s₂ ⟨q, subset_arithmetic_saturation h2 _ _ hq, r⟩)
      ((finrank_le_of_mapsIntegerSteps c0 finiteness_branch_of_auxiliary_results m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := exists_orbit_subset_with_same_saturation N hN (act2 γ.1 x'') (e ▸ ⟨x'', (hEnergy7 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x secondSeq m₂).2 γ q u₁ m₁
    have hC2 := (c2 g liePrime τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, symplectic_val_mul_inv, one_mul, mul_assoc, symplectic_val_mul_inv, mul_one]
    obtain ⟨B, hB, hBSpec⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((hGammaSpec _).2 (by
      rw [rat_matrix_inv, ← rat_matrix_mul, ← rat_matrix_mul, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (hC2 _).1 hB
      rwa [rat_matrix_inv, ← rat_matrix_mul, ← rat_matrix_mul] at this
    · have e1 := matrix_congr_iff_exists_smul.1 c₁
      have e2 := matrix_congr_iff_exists_smul.1 (cβ N hN)
      have hCongr := matrix_congr_iff_exists_smul.1 hBSpec
      have hGammaInv := congrArg (gatherAt N) (symplectic_val_mul_inv γ)
      have hBetaInv := congrArg (gatherAt N) (symplectic_inv_mul_val β)
      have hEAImage := congrArg (gatherAt N) eA
      rw [matrix_congr_iff_exists_smul]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize gatherAt N (γ⁻¹).1 * gatherAt N A * gatherAt N γ.1 = A' at *
      calc gatherAt N (u N) * gatherAt N A = gatherAt N (u N) * gatherAt N γ.1 * A' * gatherAt N (γ⁻¹).1 := by
            rw [← hEAImage]; simp only [mul_assoc]
        _ = gatherAt N β.1 * (gatherAt N (secondSeq N) * A') * gatherAt N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = gatherAt N β.1 * gatherAt N B * (gatherAt N (β⁻¹).1 * gatherAt N β.1) * gatherAt N (secondSeq N) * gatherAt N (γ⁻¹).1 := by
            rw [hCongr, hBetaInv]; simp only [mul_assoc, one_mul, mul_one]
        _ = gatherAt N β.1 * gatherAt N B * gatherAt N (β⁻¹).1 * (gatherAt N β.1 * gatherAt N (secondSeq N)) * gatherAt N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, hGammaInv, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := exists_orbit_subset_with_same_saturation 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := exists_uniform_witness_of_dvd_mono ((fieldInput2 g liePrime τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : SubFamily g, act2 (β⁻¹).1 '' lieLocus liePrime τ' = Y ∧ ∃ q ∈ lieLocus liePrime τ', ∃ v, GaloisCompatibleData σ τ₁ q v ∧
        (∀ K, 0 < K → CongruentMod K (v K) (β.1 * u₀ K)) ∧ CongruentMod n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, congr_of_dvd_level mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := exists_orbit_subset_with_same_saturation n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [arithmeticAction_one_apply h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, action_inv_action3 h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : SubFamily g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have hFourNPos : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', hBetaSpec, c', d'⟩ := h (4 * N) hFourNPos
    have key : ∀ K, 0 < K → K ∣ 4 * N → CongruentMod K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine matrix_congr_trans (c K hK) ?_
      have := congrMod_mul (matrix_congr_refl K (β * β'⁻¹).1) (matrix_congr_trans (matrix_congr_symm (c' K hK)) (congr_of_dvd_level mk hBetaSpec hFourNPos hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := exists_right_inverse_mod c0 mk 4 (by norm_num)
      have a := congrMod_mul (matrix_congr_trans (matrix_congr_symm d) (key 4 (by norm_num) (Dvd.intro N rfl))) (matrix_congr_refl 4 w)
      have b := congrMod_mul (matrix_congr_refl 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact matrix_congr_trans (matrix_congr_symm b) (matrix_congr_trans (matrix_congr_symm a) hw)
    · have := image_eq_of_inv_image h2 hX' e
      rw [inv_inv] at this
      rw [image_action_mul h2 _ _ hX', e', this]

theorem conj : GaloisTransportReduction := by
  intro lv hInput30 h4 hEnergy7 hMinimalLie2 hEleven hPowLe hSixteenLe c0 finiteness_branch_of_auxiliary_results hLowerBound6 hC8Le hConst g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := hInput30 g
  have slotDegree : AdmissibleLevel g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have hDivM : IrreducibleLieLiftAtLevel g (M₀ * M₁) := l₁ _ slotDegree.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ siegelProof g, IsAdmissibleExtension (partner τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have hExistsLie : ∀ σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → ∃ ambientLie2 liePart2 𝔥 : Lie g, TorsionMatrixCompatibility ambientLie2 τ ∧ lieLocus ambientLie2 τ = lieLocus (partner τ) τ ∧
      IsMinimalLie liePart2 τ' ∧ IsModularlyIntertwined u ambientLie2 liePart2 ∧ IsAdmissibleExtension 𝔥 τ' ∧ lieLocus liePart2 τ' ⊆ lieLocus 𝔥 τ' ∧ hFinMod 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, hn2, -⟩ := (hEleven g τ).2.1 _ (adm τ mk.src)
    obtain ⟨ambientLie2, -, t, e, -⟩ := (hMinimalLie2 g _ τ).1 n
    obtain ⟨liePart2, t', r, d, exists_orbit_subset_with_same_saturation⟩ := hLowerBound6 g _ σ τ τ' u ambientLie2 slotDegree hDivM mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, hPowLe g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := exists_orbit_subset_with_same_saturation 1 one_pos x (by rw [e, ← hn2]; exact hx)
    obtain ⟨n', e', d'⟩ := (hEnergy7 g liePart2 τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (hEleven g x').2.2.1 liePart2 n'
    obtain ⟨liePart, hWires, -, hFourth, -⟩ := (hEleven g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (hEnergy7 g liePart2 τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (hEnergy7 g 𝔥 x' liePart).2.1 τ' (hWires ▸ mem)
    have z := (hSixteenLe g).2 x' (hConst g σ x x' v mv cm)
    have le : hFinMod ambientLie2 τ ≤ sd τ := (((hEnergy7 g ambientLie2 τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨ambientLie2, liePart2, 𝔥, t.1, e, t', (hC8Le g _ σ τ τ' u ambientLie2 liePart2 slotDegree hDivM mk t t' r exists_orbit_subset_with_same_saturation).1, (hFourth τ').1 mem,
      by rw [e₂, ← hWires]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := hExistsLie σ τ τ' u mk
    ((hEleven g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have hSdEq : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨hSdEq, fun 𝔩 t => ?_⟩
  obtain ⟨liePrime, t', r, d, exists_orbit_subset_with_same_saturation⟩ := hLowerBound6 g _ σ τ τ' u 𝔩 slotDegree hDivM mk t
  obtain ⟨k, last⟩ := hC8Le g _ σ τ τ' u 𝔩 liePrime slotDegree hDivM mk t t' r exists_orbit_subset_with_same_saturation
  refine ⟨liePrime, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨ambientLie2, liePart2, 𝔥, n₀, e₀, t₀, k₀, a, s, hWires⟩ := hExistsLie σ τ τ' u mk
  have n' := ((hEleven g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : lieLocus (partner τ') τ' = lieLocus 𝔥 τ' :=
    (((hEnergy7 g _ τ' n').2.2.2.1 𝔥 ((hEleven g τ').2.1 𝔥 a).1).2
      (locus_mono (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (hWires.trans hSdEq.ge)
  have l1 : liePart2 ≤ partner τ' := ((hMinimalLie2 g liePart2 τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have hLeAmbient : 𝔩 ≤ ambientLie2 := ((hMinimalLie2 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ locus_mono hl τ)
  have k₁ : IsModularlyIntertwined u 𝔩 (liePrime ⊓ liePart2 : Lie g) :=
    (finiteness_branch_of_auxiliary_results g u mk.action_entry_compatible (exists_right_inverse_mod c0 mk) 𝔩.toSubmodule liePrime.toSubmodule k).2.1 liePart2.toSubmodule
      fun N hN A hA => k₀ N hN A (hLeAmbient hA)
  have := eq_of_le_of_finrank_le2 (inf_le_left : liePrime ⊓ liePart2 ≤ liePrime) (r.le.trans (finrank_le_of_mapsIntegerSteps c0 finiteness_branch_of_auxiliary_results mk k₁))
  exact this ▸ inf_le_right.trans l1

end CongruenceAndGaloisLifting
end Siegel2
