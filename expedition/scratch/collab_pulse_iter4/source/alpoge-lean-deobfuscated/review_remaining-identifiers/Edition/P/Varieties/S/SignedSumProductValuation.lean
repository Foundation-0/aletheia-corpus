/- Reading edition
Proves valuation estimates for weighted signed sums of products under transcendence basis
data, combining a power cut-out inequality with scheme bounds to derive the signed sum
product statement.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.AdditionalResults.J.JacobianHeightValuationBounds

set_option autoImplicit false
noncomputable section
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set UniformBounds2 UniformBounds2.JacobianHeightBounds
open Coordinates4 (Qbar)

namespace ProjectiveVarieties2.K.SchemeValuationBounds

theorem pow_bound_of_scaled_bound {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (hwPos4 : 0 < w) (hwLeOne : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos hwPos4 m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hwLeOne l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem scaled_product_mem_valuationSubring (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (pow : UniformBounds2.GenericCompositumExists) (diag : ReductionIntegralityTransfer) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (hHomT : TranscendenceBasisWithDualDerivations t D₀) (hHomY : TranscendenceBasisWithDualDerivations y D) (interp : FinitenessOverClosure Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (hBasisU : IsTranscendenceBasis k u) (hBasisW : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : IsIndependentCompositum ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : MultiplicityFunction Ω R} (good : IsControlledGrowthFunction k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (map_log_jacobian_det D₀ u) * map_log_jacobian_det D w ^ (n + 1)) ^ m) ∈ O := by
  have := charZero_of_algebra k Ω
  obtain ⟨survDegree, hSurvive⟩ := exists_homogeneousCoefficients hDualDerivations hHomT.fg hBasisU
  obtain ⟨survDegreeAlt, hSurviveAlt⟩ := exists_homogeneousCoefficients hDualDerivations hHomY.fg hBasisW
  have hNeZero72 := (logJacobian_eq_mul hDualDerivations hHomT hSurvive).1
  have hNeZeroAlt := (logJacobian_eq_mul hDualDerivations hHomY hSurviveAlt).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R hHomY.fg interp L _ ι P
  have hFinite46 := FinitelyGeneratedExtension.trans hHomT.fg fL
  obtain ⟨E, hE⟩ := exists_homogeneousCoefficients hDualDerivations fL (tb κ y hHomY.tb)
  obtain ⟨combinedDegree, hCombinedSurvive⟩ := exists_homogeneousCoefficients hDualDerivations hFinite46 (isTranscendenceBasis_sum_elim hHomT.tb hE.tb)
  obtain ⟨D₁, f₁⟩ := exists_homogeneousCoefficients hDualDerivations hFinite46 (isTranscendenceBasis_sum_elim hBasisU (tb κ w hBasisW))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w survDegreeAlt hHomT.fg hBasisU hSurviveAlt interp O i₀ hd n L ι P
  have e := mul_prod_mem_pow (fun _ => AlgHom.id Ω R) a φ p β (map_log_jacobian_det D₀ u) (map_log_jacobian_det D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' hO => ?_
  obtain ⟨hLocal50, -, ⟨ϖ, un⟩, -, le, -⟩ := hAdaptedBasisProps k L hFinite46 _ O' _ _ hO.1
  obtain ⟨x, hx, q⟩ := good combinedDegree hCombinedSurvive O' hLocal50 ϖ un
  have hb := height_map_le_of_comap_eq (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← hO.2 0]
    simp) hβ
  have hBetaNe7 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((height_pos _ _).trans_le hb)
  have hx1 : O'.valuation (map_log_jacobian_det D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(logJacobian_eq_mul hDualDerivations hCombinedSurvive f₁).2 x, det_eq_block_det rel hHomT hE hCombinedSurvive, scale2 hHomY ι hE, map_mul, map_pow, map_mul] at q
  rw [mul_prod_mem_pow, div_mem_iff_valuation_le4 _ (mul_ne_zero (pow_ne_zero _ hBetaNe7) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hNeZero72)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 hNeZeroAlt)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact pow_bound_of_scaled_bound (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem comp_equiv4 {O : ValuationSubring R} {u : κ → R} {i : κ} (h : IsValuationAdaptedBasis k O u i) (e : τ ≃ κ) : IsValuationAdaptedBasis k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end ProjectiveVarieties2.K.SchemeValuationBounds

namespace ProjectiveVarieties2.K
open SchemeValuationBounds

theorem signed_sum_product_of_core : ImportedAssumptions → ExistsCompatibleWeighting → SpecializationIntegrality → ReductionIntegralityTransfer → ModelExistenceStatement := by
  intro o hOrbitTop dg hBoundedData Ω R _ _ _ _ _ _ d r q t z D y μ fg tb coordForm ge gammaOrbit hModel
  classical
  have := charZero_of_algebra Qbar Ω
  obtain ⟨ν, hNuSpec, n1, hNuRel⟩ := hOrbitTop Ω R d r q t z D y μ fg tb coordForm ge gammaOrbit hModel
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.jetConstruction Ω R _ _ t z D ν fg tb coordForm ge hNuSpec
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb coordForm ge gammaOrbit hModel l r' b ψ
  obtain ⟨D₀, f₀⟩ := exists_homogeneousCoefficients o.left_supplement_of_base fg tb
  have hFinite46 := FinitelyGeneratedExtension.trans fg coordForm.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, IsValuationAdaptedBasis Qbar O u i → ¬ Over Ω O →
      ∀ s, ForAllIndependentEmbeddings Qbar Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        IsControlledGrowthFunction Qbar ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          HasLogJacobianValuationBound D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), IsValuationAdaptedBasis Qbar O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, hVBasis⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((isTranscendenceBasis_sum_elim tb coordForm.tb).cardinalMk_eq hVBasis.1)
    obtain ⟨u, w, i₀, hd, hd₀, huRel, hBasisW⟩ := (o.derivationDichotomy Qbar Ω R hFinite46 _ _ t _ O _ tb (comp_equiv4 hVBasis e)).resolve_left no
    obtain ⟨β, -, hBetaNe7, eβ⟩ := exists_mem_valuation_eq_height b (O.comap (algebraMap Ω R))
    obtain ⟨survDegree, hSurvive⟩ := exists_homogeneousCoefficients o.left_supplement_of_base fg hd₀.1
    obtain ⟨survDegreeAlt, hSurviveAlt⟩ := exists_homogeneousCoefficients o.left_supplement_of_base coordForm.fg hBasisW
    have hNeZero72 := (map_ne_zero (algebraMap Ω R)).2 (logJacobian_eq_mul o.left_supplement_of_base f₀ hSurvive).1
    have hNeZeroAlt := (logJacobian_eq_mul o.left_supplement_of_base coordForm hSurviveAlt).1
    have hMapNe := (map_ne_zero (algebraMap Ω R)).2 hBetaNe7
    have p0 := (map_ne_zero (algebraMap Ω R)).2 huRel.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (map_log_jacobian_det D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.dvr_of_transcendence_center Qbar R hFinite46 _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := scaled_product_mem_valuationSubring o.left_supplement_of_base o.dvr_of_transcendence_center o.rel o.pow hBoundedData f₀ coordForm ge hd hd₀.1 hBasisW P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← div_mem_iff_valuation_le4 _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ hStepAux5 hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, hStepAux5 O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R coordForm.fg (Fin (s + 1))
  let _ : Algebra Qbar L := ((algebraMap Ω L).comp (algebraMap Qbar Ω)).toAlgebra
  have : IsScalarTower Qbar Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have hPeriodBound := o.hDerivSetup Ω R coordForm.fg _ z D coordForm μ
    obtain ⟨U, hU⟩ := (hPeriodBound (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), AdaptedHeightBound D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, AdaptedHeightBound D μ m (fun _ => 1) (ψ j) := fun j O hLocal50 => n1 O hLocal50 ▸ hψ j O hLocal50
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((hPeriodBound _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, hFL, -⟩ := o.pow.2 Ω R coordForm.fg ge L _ ι P
  obtain ⟨combinedDegree, hCombinedSurvive⟩ := exists_homogeneousCoefficients o.left_supplement_of_base (FinitelyGeneratedExtension.trans fg fL) (isTranscendenceBasis_sum_elim tb (hFL _ z coordForm.tb))
  have mem := hb' m s L ι P a combinedDegree hCombinedSurvive (fun O' hLocal50 h1 h2 => by
    have := hLocal50.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : IsValuationUniformizer O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good combinedDegree hCombinedSurvive O' hLocal50 ϖ un
    rw [hNuRel _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (ht_le_of_forall_valuation_le le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.dvr_of_transcendence_center Qbar R hFinite46 _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have hNeZeroAlt : map_log_jacobian_det D z = 1 := by
    rw [map_log_jacobian_det, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (coordForm.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [hNeZeroAlt] using mem⟩

end ProjectiveVarieties2.K
