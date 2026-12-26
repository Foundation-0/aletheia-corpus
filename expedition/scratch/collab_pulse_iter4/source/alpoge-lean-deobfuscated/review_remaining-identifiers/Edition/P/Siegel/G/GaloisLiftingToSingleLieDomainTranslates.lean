/- Reading edition
Combines local finiteness, theta algebraicity and conjugacy transfer to lift irreducible
sets into single Lie domain translates and obtain compatible Lie subalgebras.
-/

import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem slotLabels (h2 : GramDeterminantBounds) (h12 : LieDomainTransportByIsomorphism) (hLocalFinite : LocalFinitenessAndTranslateLifting) (a2 : SecondAuxIndex) (h4 : GaloisCompositionAndLevelFourAction) (t0 : ThetaTranslationAndLevelMonotonicity) (alg : LieDomainAlgebraicityAndIrreducibility) (c1 : PointMorphisms)
    (tr : F.HasPairedFlagTransfer) : DiagonalAbsoluteValueEstimates := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, slotDegree⟩ mk hn hx' exists_torsion_mul_eval_ne_zero hB
  have hX := lie_domain_subset_siegel 𝔩 τ₀
  have hBs : B ⊆ siegelProof g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := slotDegree M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have hTransfer2 := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have hAlgAux := (hTransfer2.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have hExistsTranslate : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ diagonal_equalizer_stable g M, Y = act2 γ.1 '' lieLocus 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, IsConjugateAtLevel ρ u n τ' τ := by
    intro n hnPos
    have hM' : 0 < M * n := Nat.mul_pos hM hnPos
    obtain ⟨hLevelCondition, l'⟩ := slotDegree (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have hTransfer := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : SubFamily g, Closed2 (thetaForms (M * n)) (orbitSet (diagonal_equalizer_stable g (M * n)) (act2 γ.1 '' lieLocus 𝔩 τ₀)) := fun γ => by
      obtain ⟨liePrime, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ hLevelCondition l').1 liePrime _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ diagonal_equalizer_stable g M, Z = orbitSet (diagonal_equalizer_stable g (M * n)) (act2 γ.1 '' lieLocus 𝔩 τ₀)}.Finite :=
      (finite_translate_orbits h2 _ (a2 g _ hLevelCondition l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := subset_member_of_finite_closed_cover hBs ⟨x', hx'⟩ (exists_torsion_mul_eval_ne_zero _ hM' (Dvd.intro n rfl))
      (fin.image (F.relImage (flip (IsConjugateAtLevel ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (hTransfer.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : IsConjugateAtLevel ρ u (2 * M ^ 2) τ' τ₂ := conj_level_of_dvd mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (hAlgAux τ₂ τ' r₃).2 ((hAlgAux τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, subset_arithmetic_saturation h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((hTransfer.2 _ (cl γ)).2.1 x x' (conjugate_at_level_of_transport mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [image_action_mul h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, secondSeq, m₂, c₂⟩ := hsub hτ'
      rw [← orbit_image_eq h2 hδ (image_subset_invariant h2 γ hX), ← image_action_mul h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := exists_congr_one_same_action h2 δ₂⁻¹ (theta_group_congr_sign_two_mul_level l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := galois_transport_postcompose h4 m₂ ε (Or.inl (matrix_congr_of_dvd (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, action_inv_action3 h2 _ (image_subset_invariant h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = secondSeq ∧ CongruentMod n (secondSeq n) (u n) :=
        ⟨_, rfl, matrix_congr_trans (m₂.action_entry_compatible n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (matrix_congr_trans (matrix_congr_of_dvd ⟨2 * M ^ 2 * n, by ring⟩ c₂) (matrix_congr_symm (mk.action_entry_compatible n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := congrMod_mul (matrix_congr_of_dvd (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ diagonal_equalizer_stable g M, Y = act2 γ.1 '' lieLocus 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((hLocalFinite g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := exists_uniform_witness_of_dvd_mono fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, IsConjugateAtLevel ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, conj_level_of_dvd mk a b e⟩) hExistsTranslate
  exact ⟨γ, hγ, hx, h⟩

theorem hPowerLower2 (h2 : GramDeterminantBounds) (hEnergy6 : SubvarietyBasicProperties) (hMinimalDomain : MinimalLieDomainProperties) (hDensity5 : GeneralPositionDensity) (a2 : SecondAuxIndex) (h4 : GaloisCompositionAndLevelFourAction) (alg : LieDomainAlgebraicityAndIrreducibility) (c1 : PointMorphisms)
    (slotLabels : DiagonalAbsoluteValueEstimates) (widthFactor : ValuativeCertificate) (tr : F.HasPairedFlagTransfer) : growthStatement := by
  intro g M ρ y' y u₀ 𝔩 τ₀ slotDegree hPoint mk ht
  have hX := lie_domain_subset_siegel 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := slotDegree.2 M slotDegree.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := slotDegree.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have hAlg := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨hTransferCondition, hTransferAux, -, hTransferBound, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ hAlg.1
  obtain ⟨B, h, liePrime, hBCondition, hh, ⟨w, hw, hw0⟩, hBAux, exists_torsion_mul_eval_ne_zero, hBSpec, mono⟩ := hPoint _ (hTransferBound hAlg)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have hfzNeZero : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : act2 γ.1 z ∈ orbitSet (diagonal_equalizer_stable g M) {τ ∈ siegelProof g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (closed_zero_locus_of_mem hf)] at this
    exact this.2))
  have hfContinuousOn : ContinuousOn f (siegelProof g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).holomorphic.continuousOn
  obtain ⟨O, hO, hPreimageEq⟩ := continuousOn_iff'.1 hfContinuousOn {0}ᶜ isOpen_compl_singleton
  have hfNeZeroIffMem : ∀ τ ∈ siegelProof g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (hPreimageEq.subset ⟨a, hτ⟩).1, fun a => (hPreimageEq.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', hOpenPrime, -, ⟨x, hx⟩, gen⟩ := hDensity5 g 𝔩 τ₀ O ht.1 hO ⟨z, (hfNeZeroIffMem z (hX hz)).1 hfzNeZero, hz⟩
  have hg : GeneralPosition2 (lieLocus 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := hBAux x'' ((hTransferAux x x'' r'').1 (subset_arithmetic_saturation h2 _ _ hx.2))
    fun h0 => (hfNeZeroIffMem x (hX hx.2)).2 (hOpenPrime hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ siegelProof g := hBCondition.trans (subset_of_closed7 hTransferCondition)
  have m := galois_transport_precompose h4 (hBs hx') ε (theta_group_congr_sign_four l hε) m₁
  obtain ⟨δ, -, hδ, hDeltaSpec⟩ := slotLabels g M ρ x' x _ 𝔩 τ₀ B slotDegree m ht.1 hx' (fun M' _ _ => exists_torsion_mul_eval_ne_zero M') fun τ' hτ' => by
    have : act2 ε.1 τ' ∈ orbitSet (diagonal_equalizer_stable g M) _ := ⟨ε, hε, τ', hBCondition hτ', rfl⟩
    rw [st _ hTransferCondition] at this
    obtain ⟨τ, hτ, secondSeq, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, galois_transport_precompose h4 (hBs hτ') ε (theta_group_congr_sign_four l hε) m₂,
      congrMod_mul (matrix_congr_trans c₂ (matrix_congr_symm c₁)) (matrix_congr_refl _ _)⟩
  have hDeltaImageEq : act2 δ.1 '' lieLocus 𝔩 τ₀ = lieLocus 𝔩 τ₀ := by
    obtain ⟨t, ht', hDeltaActionEq⟩ := hδ
    have := image_eq_of_inv_image h2 hX (hg.2 δ⁻¹ (by rw [← hDeltaActionEq, action_inv_action3 h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : lieLocus 𝔩 x = lieLocus 𝔩 τ₀ := ((hEnergy6 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨liePrime, x', x, _, (hBSpec x' hx').1, hg, m, ?_, ?_⟩
  · exact widthFactor g M 𝒯 ρ x' x _ 𝔩 liePrime B l m (((hMinimalDomain g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← hDeltaImageEq]; exact hDeltaSpec)
      (hBSpec x' hx').1 mono
  · refine ((hTransferBound hAlg).2.2 _ _ ((alg g M 𝒯 l).1 liePrime x' (hBSpec x' hx').1.1).1.1 (closed_zero_locus_of_mem hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨subset_of_closed7 hTransferCondition hτ, h0⟩
    · exact Or.inl (orbit_hull_mono _ (hBSpec x' hx').2 (hBAux τ hτ h0))

end CongruenceAndGaloisLifting
end Siegel2
