/- Reading edition
Builds the subgroup of pairs whose actions and automorphy factors agree with the Siegel
action, proves cocycle and finite-index lemmas, and shows that indicator-weighted powers
of locally automorphic functions become forms.
-/

import P.SpecialSubvarieties.Z.ZeroLociOfAutomorphicForms
import P.SpecialSubvarieties.R.RestrictedFormAlgebraOperations
import P.SpecialSubvarieties.S.SiegelPoincareSeriesModularForms
import P.SpecialSubvarieties.C.ConeClosurePointsWithNonzeroTheta
import P.SpecialSubvarieties.T.ThetaModularProductBounds
set_option autoImplicit false
namespace Siegel4.FiniteIndexZilberPink
open Matrix Complex Set Siegel4.Uniformity2 Siegel4.uniformThetaSelfBound Siegel4.GaloisEquivThetaRatios Siegel4.commonModelFieldGenerator Siegel4.HasPermutationExpansion
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie LayeredIndex domain2 siegelProof act2 den diagonal_equalizer_stable thetaConstantAtLevel ratIndicator lieLocus TorsionMatrixCompatibility GradingRep IsBoundedThetaForm AlgebraicLocusFromLocalCharts cone2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (SubFamily g)} {f : CoordinateFamily g → ℂ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem det_den_mul (δ γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    (den (δ * γ).1 τ).det = (den δ.1 (act2 γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((Siegel2.gram_bounds g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem hDenNeZero2 (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : (den γ.1 τ).det ≠ 0 := (((Siegel2.gram_bounds g).2.1 γ).2 τ h).1
theorem cocycle_mul3 (d : ActionCompatibilityData 𝔥 a j w) (δ γ : G) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem factor_one_sq (d : ActionCompatibilityData 𝔥 a j w) {τ : CoordinateFamily g} (h : τ ∈ domain2 𝔥) : j 1 τ ^ 2 = (den (1 : SubFamily g).1 τ).det ^ (2 * w) := by
  have e1 := cocycle_mul3 d 1 1 h
  have e2 := det_den_mul 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, arithmeticAction_one_apply] at e2
  rw [(mul_eq_right₀ (factor_ne_zero d 1 h)).1 e1.symm, (mul_eq_right₀ (hDenNeZero2 1 h.1)).1 e2.symm, one_pow, one_pow]
def compatiblePairs (d : ActionCompatibilityData 𝔥 a j w) : Subgroup (G × SubFamily g) where
  carrier := {p | ∀ σ ∈ domain2 𝔥, a p.1 σ = act2 p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨b1, b2⟩ := hp _ (a_mem_Icc d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, act_mul4 d _ _ t, cocycle_mul3 d _ _ t, arithmeticAction_mul_apply _ _ t.1, det_den_mul _ _ t.1, mul_pow, mul_pow,
      b1, b2, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans arithmeticAction_one_apply.symm, factor_one_sq d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := a_mem_Icc d p.1⁻¹ t
    obtain ⟨b1, b2⟩ := hp _ m
    have e : a p.1⁻¹ σ = act2 (p.2⁻¹).1 σ := by rw [← commonModelFieldGenerator.inv_action_action p.2 m.1, ← b1, act_act_inv2 d _ t]
    have e1 := factor_one_sq d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, cocycle_mul3 d _ _ t, det_den_mul _ _ t.1, mul_pow, mul_pow, b2, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (hDenNeZero2 _ m.1)) e1⟩
theorem relIndex_map_ne_zero {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem embed5 {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : ActionCompatibilityData 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (SubFamily g)) : Prop where
  left_combined_of_linear_input : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ diagonal_equalizer_stable g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ compatiblePairs d
  hCofinal : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ compatiblePairs d
  cof : ∀ W ⊆ domain2 𝔥, W.Nonempty → AdmissibleSubgroup M W (Δ ⊓ restrictedStabilizer W)
theorem exists_pair_of_finiteIndex (S : HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯) (bounds_pull : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.chartData2 M Λ₀ Δ := by
  let p := (MonoidHom.fst G (SubFamily g)).comp (compatiblePairs S.chartData2).subtype
  let q := (MonoidHom.snd G (SubFamily g)).comp (compatiblePairs S.chartData2).subtype
  have s := embed5 q _ (Siegel2.theta_level_group_properties g M 𝒯 S.grading_rep).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((diagonal_equalizer_stable g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (relIndex_map_ne_zero p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((diagonal_equalizer_stable g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((diagonal_equalizer_stable g M).comap q).map p).normalCore_le
  have := embed5 p _ f2
  have hMapInfLe : (((Λ ⊓ ((diagonal_equalizer_stable g M).comap q).map p).normalCore.comap p ⊓ (diagonal_equalizer_stable g M).comap q).map q) ≤ diagonal_equalizer_stable g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, hMapInfLe, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans hMapInfLe, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (relIndex_map_ne_zero q _ inferInstance) fun z => (admissible_inf_stabilizer S.grading_rep W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem actionHyp_of_hyps (H : ThetaModularProducts.PointCountHypotheses) : ImDetTransformLaw g := fun γ _ h => (ThetaModularProducts.action_mem_and_transforms H.ac γ h).2.2
theorem exists_weight_power_relation (H : ThetaModularProducts.PointCountHypotheses) (l : GradingRep g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ diagonal_equalizer_stable g M, ∀ τ ∈ siegelProof g, ∀ s : ℂ,
    thetaConstantAtLevel M (act2 δ.1 τ) = s • thetaConstantAtLevel M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : ThetaModularProducts.PointCountHypotheses) (l : GradingRep g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ siegelProof g, 1 ≤ B * ‖thetaConstantAtLevel M τ‖ ^ 2 * siegelNormalizer τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, hBCondition, hB⟩ := ThetaModularProducts.siegel_domain_bounds (g := g) H.metricBounds hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.hReduced18 g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have b1 := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have b2 : siegelNormalizer (act2 γ.1 τ) * ‖(den γ.1 τ).det‖ = siegelNormalizer τ := (nsmul_eq_zero_of_mem_kernel (actionHyp_of_hyps H) ⊤).nonLiftedCutFibre ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨first_index_card_le_two_pow_T, hNormPowBound2⟩ := normalizer_pos r.1
  have hDetMulBound := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq hNormPowBound2.symm) hBCondition.le)
  have hOneLeMulHeight : 1 ≤ (1 + B) * siegelNormalizer (act2 γ.1 τ) := by
    by_contra z
    have := mul_pos hBCondition first_index_card_le_two_pow_T
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at b1
  rw [← b2, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul hOneLeMulHeight b1 (by positivity) (by positivity)).trans_eq (by ring))
theorem exists_pow_localAutomorphic (H : ThetaModularProducts.PointCountHypotheses) (l : GradingRep g M 𝒯) (le : Δ ≤ diagonal_equalizer_stable g M) (h : IsSiegelModularForm Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ IsRestrictedBoundedForm (siegelProof g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := exists_weight_power_relation H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).holomorphic, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (normalizer_pos t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem modularForm_mono {W W' : Set (CoordinateFamily g)} {Δ' : Subgroup (SubFamily g)} (h : IsRestrictedBoundedForm W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    IsRestrictedBoundedForm W' Δ' M k f :=
  ⟨h.holomorphic.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem indicator_mul_pow_mem_forms (H : ThetaModularProducts.PointCountHypotheses) (S : HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯) (P : Pair S.chartData2 M Λ Δ) (h : IsRestrictedBoundedForm (siegelProof g) Δ M k f)
    {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (ratIndicator M T τ * f τ) ^ n) ∈ forms2 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := exists_weight_power_relation H S.grading_rep
  obtain ⟨st, -, -, -, -, -, -, hFinalCondition⟩ := H.a2 g M 𝒯 S.grading_rep
  have ch : IsBoundedThetaForm M (4 ^ g) (ratIndicator M T) := by
    convert hFinalCondition _ _ (ThetaModularProducts.isHomogeneous_prod_vars S.grading_rep hT) using 1
    funext τ
    simp [ratIndicator]
  have v := modularForm_mul2 (restricted_of_isBoundedThetaForm subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := ThetaModularProducts.intermediate_bounds_of_final_bound H S (isForm_const 1)
  obtain ⟨K, hK⟩ := ThetaModularProducts.exp_decay_mul_poly_bounded δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have hSPos := S.chartData2.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.holomorphic.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = act2 d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have hPowEqJPow : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (commonModelFieldGenerator.arithmeticAction_mem_of_terms d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, hPowEqJPow]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := det_im_pos t
    have b1 := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have b2 := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have first_index_card_le_two_pow_T : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have hNormPowBound2 : ‖ratIndicator M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (ratIndicator M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right b1 (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul first_index_card_le_two_pow_T b2 (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) hNormPowBound2 _)
    generalize ‖ratIndicator M T τ * f τ‖ = z
    ring

theorem saturate_isSubvariety (hF : AlgebraicLocusFromLocalCharts) (H : ThetaModularProducts.PointCountHypotheses) (S : HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯) (P : Pair S.chartData2 M Λ Δ) {𝔩 : Lie g} {τ₀ : CoordinateFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ₀) (hW : lieLocus 𝔩 τ₀ ⊆ domain2 𝔥) : Subvariety2 (domain2 𝔥) (forms2 𝔥 a j w Λ) (hom_isSaturated a Λ (lieLocus 𝔩 τ₀)) := by
  have d := S.chartData2
  have t₀ : τ₀ ∈ lieLocus 𝔩 τ₀ := (Siegel2.locus_structure_properties g 𝔩 τ₀ hN).1
  have hWitnessProperty := subset_saturate (domain_isAction d Λ) hW
  refine ⟨closed_iff_separating.2 ⟨saturate_subset (domain_isAction d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, hWitnessProperty t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.grading_rep
    obtain ⟨T, hT, hq'⟩ := bs.ratIndicator q hq.1
    obtain ⟨k, f, f1, f2, hFinite35⟩ := sector_and_auxiliary_inputs (actionHyp_of_hyps H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, act2 δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (a_mem_Icc d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := exists_pow_localAutomorphic H S.grading_rep P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := mem_cone_of_prod_ne_zero hF S.grading_rep hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => modularForm_mono u (fun _ v => v.1) inf_le_left) (Sum.elim (thetaConstantAtLevel M q) fun _ => f q ^ e) (fun R hR => by
        set B : LayeredIndex g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : LayeredIndex g M ⊕ Unit → CoordinateFamily g → ℂ := Sum.elim (fun i τ => thetaConstantAtLevel M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, IsRestrictedBoundedForm (siegelProof g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [restricted_of_isBoundedThetaForm subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.grading_rep).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have hPolyVanishes : ∀ τ ∈ lieLocus 𝔩 τ₀, weightedEvaluation2 B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (weightedEvaluation_eval2 B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : weightedEvaluation2 B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := indicator_mul_pow_mem_forms H S P (modularForm_coeff2 hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [hPolyVanishes τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have hEvalAtOne := weightedEvaluation_eval2 B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (thetaConstantAtLevel M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at hEvalAtOne
        exact hEvalAtOne.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have hFSigmaNeZero : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, hDeltaMem, hDeltaActionEq⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, hGammaActionEq⟩ := S.sep δ hDeltaMem σ m (hDeltaActionEq ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, hDeltaActionEq, ← (hGammaActionEq σ m).1, ← act_mul4 d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, hBetaMem, hBetaLift⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (hDenNeZero2 β hσ.1)) hFSigmaNeZero ((f1.inv β hBetaMem σ hσ.1).symm.trans
      (hFinite35 _ ⟨⟨γ, e1.trans (hBetaLift σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.hCofinal δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [act_mul4 d _ _ m, ((hBetaLift σ m).1.trans e'.symm).trans (v2 q hq).1.symm, act_inv_act2 d _ hq]⟩
  · have k : ∀ Y, Closed2 (domain2 𝔥) (forms2 𝔥 a j w Λ) Y → ¬ hom_isSaturated a Λ (lieLocus 𝔩 τ₀) ⊆ Y → ∃ f, IsHolomorphicAtIdentity (domain2 𝔥) f ∧
        (∃ x ∈ lieLocus 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, hFinite35⟩ := (closed_iff_separating.1 y).2 x (hW t) fun c => n (mapsTo_of_closed d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, hFinite35⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, hFinite35⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', hNewFCondition, ⟨x', t', hNewXWitness⟩, hNewFConclusion⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := Siegel2.exists_holomorphic_locus_chart g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.commutant_bound_of_pow_sub.ge t
    obtain ⟨p', hp', rfl⟩ := c.commutant_bound_of_pow_sub.ge t'
    exact ((Siegel2.transcendence_derivations _ D _ c.op c.conv (differentiableOn_comp_chart c (u := f) (f1.mono fun _ v => hW v))).2 _
      (differentiableOn_comp_chart c (u := f') (hNewFCondition.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (hWitnessProperty (c.commutant_bound_of_pow_sub.le ⟨x, v, rfl⟩))).imp (hFinite35 _) (hNewFConclusion _))).elim (fun v => f2 (v p hp)) fun v => hNewXWitness (v p' hp')

end Siegel4.FiniteIndexZilberPink
