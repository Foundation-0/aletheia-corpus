import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

def coordSubspaceEquivFun (J : Finset (Fin 4)) : cS J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem finrank_cS (J : Finset (Fin 4)) : Module.finrank ℂ (cS J) = J.card := by
  rw [(coordSubspaceEquivFun J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem basis_through (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ cS J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ cS J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (cS J) := P.comap (cS J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let bP := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (bP.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← finrank_cS J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : cS J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (cS J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : cS J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (bP ⟨j, hj⟩).2
    exact hmem

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z

theorem map_proj_le {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ cS J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (cS J) V h w).2

theorem proj_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ cS J :=
  (Submodule.projectionOnto (cS J) V h w).2

theorem curveIdeal_le_ker_aeval_p0 (hZ1b : Z1b) {l : ℂ} (Λ : Lat l) :
    productCurveIdeal Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.p0) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact hZ1b l Λ _ (isOffLattices_half_period Λ) b hb

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

theorem zeroEstimateAssembly_holds : IsogenyEstimate.TranscendenceArgument.Z.ZeroEstimateAssembly := by
  intro hZ1a hZ1b hZ1v hZ3a hZ3b hZ4g hZ4i hMaxIdealPowLeTranslateIdealSupPow hZ5 hZ6 hinj hadd honto l Λ D T hT F hF hdeg hvan hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, hec⟩ :=
    hZ1a (fun r => DerivativeIdeal₃ Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.p0))
      (RingHom.ker_isPrime _)
      (fun r _ => Ir_le_Ir_of_le Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (curveIdeal_le_ker_aeval_p0 hZ1b Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (hvan κ (hκ.trans_lt hT)))
  have hIr : DerivativeIdeal₃ Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (Ir_le_Ir_of_le Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have hcurv : productCurveIdeal Λ ≤ p := le_sup_left.trans hIr
  have hFp : abscissaPolynomialInclusion F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have hne : (FiniteZeroSet Λ p).Nonempty :=
    ⟨fun i => Λ.varpi i / 2, isOffLattices_half_period Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine hZ6 l Λ D (Stab Λ p) (hZ1v l Λ p F hF hFp hne) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := hZ4g l Λ p hp J Γ
  obtain ⟨u, hσm, hu_ind, hu_S, hu_W⟩ := basis_through J _ (map_proj_le h Λ.GraphSubspace)
  have hΓS : ∀ γ ∈ Γ, γ ∈ cS J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact proj_mem h la
  refine hZ5 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (TranslatedNumeratorDerivatives Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl hσm hu_S hu_ind
    hΓS hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (hZ3a l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 hdeg) ?_
  intro γ hγ
  rw [hZ3b hadd l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u hdeg hu_S hΓS hgen γ hγ]
  exact ⟨fun f hf => hZ4i l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp hu_W hΓ γ hγ f hf,
    fun k => hMaxIdealPowLeTranslateIdealSupPow honto hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp hcurv hIr he hec
      hne rfl hu_S hu_ind hΓ hgen γ hγ k⟩

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.U

theorem offLattice_nonsingular (L : PeriodPair) (c z : ℂ) (h : weierstrassParametrisation L c (LatticeCubicCurve L c) z ≠ 0) :
    z ∉ L.lattice ∧ (LatticeCubicCurve L c).toAffine.Nonsingular (xL L c z) (yL L z) := by
  by_contra hc
  apply h
  simp only [weierstrassParametrisation, dif_neg hc]

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.ZeroEstimateAssembly₂ WeierstrassCurve.Affine

theorem uniformization_injective_of (h : U2a) : IsogenyEstimate.TranscendenceArgument.Z.WeierstrassPairInjective := h

theorem uniformization_surjective_of (h : U2d) : IsogenyEstimate.TranscendenceArgument.Z.WeierstrassPairSurjective := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem weierstrassPAddition_of_uniformization (h : U2) : IsogenyEstimate.TranscendenceArgument.Z.WeierstrassPAddition := by
  intro L a b ha hb hab hne
  obtain ⟨hplus, hker, -⟩ := h L 0
  have key := hplus a b
  have Ha := offLattice_nonsingular L 0 a (fun h0 => ha ((hker a).mp h0))
  have Hb := offLattice_nonsingular L 0 b (fun h0 => hb ((hker b).mp h0))
  have Hab := offLattice_nonsingular L 0 (a + b) (fun h0 => hab ((hker (a + b)).mp h0))
  have hx : xL L 0 a ≠ xL L 0 b := by simpa [xL] using hne
  simp only [weierstrassParametrisation, dif_pos Ha, dif_pos Hb, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have k1 := key.1
  rw [slope_of_X_ne hx] at k1
  simp only [addX, xL, yL, LatticeCubicCurve] at k1
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr hne
  simp only [zero_div, sub_zero, zero_mul, add_zero] at k1
  rw [k1]
  field_simp
  ring

end IsogenyEstimate.TranscendenceArgument
