/- Reading edition
Collects supporting facts for derivation filtrations, namely uniformizers in discrete
valuation rings, finitely generated subfield models, transfer of transcendence bases, an
index inequality and a weight modification.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.G.GeneralTypeDescentAndProducts
import P.AdditionalResults.T.TowerTransitivityReduction
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds
import P.UniformPoints.D.DeterminantControlledRatioFields
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DerivationFiltration.C
open IntermediateField Set UniformBounds2
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K]

theorem exists_uniform_multiplier_of_lifts {O : ValuationSubring K} (d : IsDiscreteValuationRing O) (π : O) : Irreducible π ↔ IsValuationUniformizer O π.1 := by
  have e : ∀ a : O, a ∈ Ideal.span {π} ↔ O.valuation a ≤ O.valuation π := fun a =>
    Ideal.mem_span_singleton'.trans ((exists_congr fun c => Subtype.ext_iff).trans (O.valuation_le_iff _ _).symm)
  refine ⟨fun h => ?_, fun h => (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 (Ideal.ext fun a =>
    (O.valuation_lt_one_iff a).trans (Iff.trans ⟨h.2.2 a, fun l => l.trans_lt h.2.1⟩ (e a).symm))⟩
  have m := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h
  exact ⟨fun z => h.ne_zero (Subtype.ext z), (O.valuation_lt_one_iff π).1 (m.ge ((e π).2 le_rfl)),
    fun a l => (e ⟨a, (O.valuation_le_one_iff a).1 l.le⟩).1 (m.le ((O.valuation_lt_one_iff _).2 l))⟩

theorem filteredWindow {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (g : K) : UniformPoints2.CertificateWiring.isDetControlled D μ m g ↔ AdaptedHeightBound D μ m (fun _ => 1) g := by
  refine ⟨fun h O o π u => ?_, fun h O d o π i => ?_⟩
  · obtain ⟨v, q⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 u.2.1.le⟩ ((exists_uniform_multiplier_of_lifts o.1 _).2 u)
    exact ⟨fun i => v i, fun i => (v i).2, q.trans_eq (one_mul _).symm⟩
  · obtain ⟨v, a, q⟩ := h O ⟨d, o⟩ π ((exists_uniform_multiplier_of_lifts d π).1 i)
    exact ⟨fun i => ⟨v i, a i⟩, q.trans_eq (one_mul _)⟩

theorem transportModel (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : FinitelyGeneratedExtension Ω R) (interp : FinitenessOverClosure Ω R) {A : Set R} (hAFinite : A.Finite) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), (∀ a ∈ A, a ∈ R₀) ∧ GridBoundary Ω R₀.val ∧ FinitelyGeneratedExtension q Ω₀ ∧ FinitelyGeneratedExtension Ω₀ R₀ ∧ FinitenessOverClosure Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, hFsSpec, aG, top, tr⟩ := TowerTransitivityReduction.exists_finite_descent_trdeg_eq f hAFinite
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union hFsSpec), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, fun a m => subset_adjoin _ _ (aG m), ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)),
    tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩, ?_, TowerTransitivityReduction.fg_top_adjoin_finite hFsSpec, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (interp a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := GeneralTypeDescentAndProducts.map_mem_of_mem_adjoin4 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem isTranscendenceBasis_iff_comp [Finite σ] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (fr : GridBoundary F j) (z : σ → K) :
    IsTranscendenceBasis k z ↔ IsTranscendenceBasis F (j ∘ z) :=
  ⟨fun t => (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j t fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j t fr.1), fun t =>
    (AlgebraicIndependent.of_comp j (t.1.restrictScalars (algebraMap k F).injective)).isTranscendenceBasis_of_trdeg_le_of_finite (fr.2.symm.trans t.cardinalMk_eq_trdeg.symm).le⟩

theorem triv (interp : FinitenessOverClosure k K) {U : Submodule k K} (al : Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) K)
    (h : U = ⊥ ∨ U.FG ∧ ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (E : IntermediateField k K) : E = ⊤ := by
  have i : ∀ g ∈ U, g ∈ (⊥ : IntermediateField k K) := fun g m => by
    by_cases z : U = ⊥
    · rw [show g = 0 from (Submodule.mem_bot k).1 (z.le m)]
      exact zero_mem _
    · exact interp g (isIntegral_of_smul_mem_submodule U z (h.resolve_left z).1 g ((h.resolve_left z).2 g m)).isAlgebraic
  rw [show adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊥ from le_bot_iff.1 (adjoin_le_iff.2 (by
    rintro _ ⟨g, m, g', m', rfl⟩
    exact div_mem (i g m) (i g' m')))] at al
  exact top_unique fun a _ => bot_le (a := E) (interp a ((Algebra.IsAlgebraic.trans k (⊥ : IntermediateField k K) K).isAlgebraic a))

theorem mul_sq_le_of_two_pow_two_pow_le (n B m l : ℕ) (e : B = 2 ^ 2 ^ (n + 10)) (h : l ≤ B) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : (n + 2) * (l + 1) ^ 2 ≤ m := by
  have a : n + 10 < B := e ▸ Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have b : 2 ^ 2 ^ (n + 12) = B ^ 2 ^ 2 := by rw [e, ← pow_mul, ← pow_add]
  rw [b] at hm
  clear e b
  refine le_trans ?_ hm
  calc (n + 2) * (l + 1) ^ 2 ≤ B * (2 * B) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    _ = 4 * B ^ 3 := by ring
    _ ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ 2 ^ 2 := by ring

theorem perm_apply_eq_of_fixes_torsion [CharZero k] [Fintype σ] [DecidableEq σ] (control_assignment_properties_proof : ControlAssignmentProperties) (level2 : uniformGeneralTypeBound) {z y : σ → K} {D : σ → Derivation k K K} (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) {μ : ValuationSubring K → ℕ} {T : Finset K}
    (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) {l : ℕ} (hlPos8 : 0 < l) (ty : IsTranscendenceBasis k y) {g : K} (hStepAux5 : g ≠ 0) (h : ∀ a ∈ insert 1 (range y), AdaptedHeightBound D μ l (fun _ => 1) (g * a)) :
    ∃ w > 0, ∃ G ≠ 0, ∀ a ∈ insert 1 (range y), AdaptedHeightBound D (fun O => if μ O = 0 then w else μ O) w (fun _ => 1) (G * a) := by
  have g1 : AdaptedHeightBound D μ l (fun O => (ht y O)⁻¹) g := fun O o π u => by
    obtain ⟨β, m, hBetaSpec, e⟩ := exists_mem_valuation_eq_height (b := y) (O := O)
    have := (h β m O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [map_inv₀, e, mul_one])
    rwa [mul_comm g β, mul_assoc, inv_mul_cancel_left₀ hBetaSpec] at this
  have hPowMulSpec : ∀ a ∈ insert 1 (range y), ∀ e : ℕ, AdaptedHeightBound D μ ((e + 1) * l) (fun O => (ht y O)⁻¹ ^ e) (g * a * g ^ e) := fun a m e => by
    induction e with
    | zero => simpa only [zero_add, one_mul, pow_zero, mul_one] using h a m
    | succ e ih =>
      rw [add_mul (e + 1), one_mul]
      simp only [pow_succ, ← mul_assoc]
      exact ((control_assignment_properties_proof k K hCoeffs4.fg σ z D hCoeffs4 μ _ _).2.2 _ ih).1 l _ g g1
  obtain ⟨d, d0, e, hd⟩ := level2 k K σ T y Subtype.val fun i => ty.isAlgebraic_field.isAlgebraic _
  obtain ⟨w, hMulEqSucc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos e.succ_pos hlPos8).ne'
  refine ⟨w + 1, w.succ_pos, d * g * g ^ e, mul_ne_zero (mul_ne_zero d0 hStepAux5) (pow_ne_zero _ hStepAux5), fun a m O o π u => ?_⟩
  have q := (hPowMulSpec a m e O o π u).smul (g' := d) (γ' := (ht (Subtype.val : T → K) O)⁻¹) (by
    beta_reduce
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos y O) e), le_inv_mul_iff₀' (height_pos _ O)]
    exact hd O o.2)
  rw [show (e + 1) * l = w + 1 from hMulEqSucc, ← mul_assoc, show d * (g * a * g ^ e) = d * g * g ^ e * a by ring] at q
  beta_reduce
  split_ifs with z0
  · obtain ⟨t, htMem, htNotMem⟩ : ∃ t ∈ T, t ∉ O := by
      by_contra! c
      exact zero_ne_one (z0.symm.trans (hT O c))
    have t1 : 1 < O.valuation t := not_le.1 fun c => htNotMem ((O.valuation_le_one_iff t).1 c)
    have t2 := u.2.2 t⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ t1)
    rw [map_inv₀] at t2
    have r := q.smul (g' := π⁻¹) (γ' := 1) (by
      rw [map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 u.1)), mul_one]
      exact (inv_anti₀ (one_pos.trans t1) (valuation_le_inv_height (Subtype.val : T → K) O ⟨t, htMem⟩)).trans t2)
    rw [z0, ceilDiv_zero, Nat.sub_zero, pow_succ' π, mul_left_comm, inv_mul_cancel_left₀ u.1] at r
    rwa [show (w + 1) ⌈/⌉ (w + 1) = 1 from (congrArg (· ⌈/⌉ (w + 1)) (mul_one (w + 1)).symm).trans (smul_ceilDiv w.succ_pos 1), Nat.add_sub_cancel]
  · exact q.mono ((inv_le_one₀ (height_pos _ O)).2 (one_le_height7 _ O))

end UniformPoints2.DerivationFiltration.C
