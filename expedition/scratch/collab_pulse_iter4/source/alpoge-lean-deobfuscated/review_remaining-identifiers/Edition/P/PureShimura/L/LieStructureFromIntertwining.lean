/- Reading edition
Shows that structure matrices intertwined with the adjoint action through a
right-invertible matrix satisfy the Lie bracket axioms, alongside conditional row
selection and generation statements.
-/

import P.PureShimura.K.KernelProjectionAndRowVanishing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex GradedPairingData)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (mem_periodPoints_of_mem_domain)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N : ℕ} {c : FiniteCoords μ n} {y : Vec2 D.n ℝ}
local notation "complexScalarMap" => algebraMap ℂ (DifferentialFieldModel.M μ)

theorem exists_rows_rank_eq (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (r : c.weightedSimplex y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ stripRegion D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.AnnihilatesRows y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, hSubsetS, hSSubsetLengthTwo, hLinearIndepOnS, hSpanEq⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite hSpanEq
  have := Fintype.ofFinite s
  have hPointwiseProp := fun x => (((aevalTower_aeval_scaled D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((hPointwiseProp x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (hLinearIndepOnS ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (hPointwiseProp x).2 ((k x).1 h) _ _ (hSubsetS p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) hSpanEq).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp hSpanEq q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, hSSubsetLengthTwo m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem lie_of_ad_intertwining {F : Type} [Field F] {s : Fin N → SquareMatrix N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = continuous_ad s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, apply_single3]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [ad_mul_vec_antisymm, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, ad_bracket_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (continuous_ad _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : PureShimura2.N.BoundedFrobeniusPrime) (idealUnit : PureShimura2.N.domainAutomorphismProperties) (va : DiscreteValueAndLogHeightBounds) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (hZero5 : RationalImageAndCanonicalHeightBound) : PrimeToPTorsionGeneration :=
    fun T D o m K μ ψ n a c x L hInput hc hRowCondition hPointCondition hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := hRowCondition x hPointCondition
  have hy := r.1
  have hBaseProp := (aevalTower_aeval_scaled D K μ n c).1
  have hLocalProp := fun y r => ((aevalTower_aeval_scaled D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := exists_rows_rank_eq aevalTower_aeval_scaled r rk k
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank rk
  obtain ⟨𝓔, hEMatrixDef⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.weightedSimplex y → entrywiseSpecializes μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => hEMatrixDef ▸ ⟨row_mem2 r _ _ j, rfl⟩
  have hResidualColumns : ∀ j, stripRegion D ((1 - X * E₀ : SquareMatrix D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : SquareMatrix D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have hRowFixed : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => hBaseProp _ (hResidualColumns j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := hEMatrixDef ▸ Matrix.ext fun i => congrFun (hRowFixed _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := exists_right_inverse_of_full_rank v1
    have := e0.mul hy ((entrywiseSpecializes.const hy X).mul hy (entrywiseSpecializes.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (entrywiseSpecializes.const hy X)).inv2 hy d
  have hConstMul := (entrywiseSpecializes.const hy X).mul hy gi
  have hMulInvEqOne := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have hMulInvEqOne2 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), hRowFixed]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at hConstMul hMulInvEqOne y2
  generalize X * (V * X)⁻¹ = Y₀ at hConstMul hMulInvEqOne2
  have un : ∀ {p q : Vec2 s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, hMulInvEqOne, vecMul_one] using congrArg (· ᵥ* Y) h
  have hCancelEMatrix : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have hRowRepresentation : ∀ u e, ∃ ρ : Vec2 s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, hiSpec⟩, h⟩ := exists_linear_relation2 hInput hL (c.row u e ᵥ* Y) fun j =>
      ⟨(consistentBlockSum.ofReal_dotProduct hy (fun k => ⟨row_mem2 r u e k, rfl⟩) fun k => hConstMul k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := row_invariant_of_fixed_coords (c := c) (isUnit_det_group_matrix γ) q fun b => (hc b).1 ▸ automorphism_fixes_image hInput va p q (exists_value_frame_coord a hPointCondition b).choose_spec
        have hMappedEMatrixEq : 𝓔.map π * (ratMatrixToComplex (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := hEMatrixDef ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ hMappedEMatrixEq.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := hZero5 T D o m K μ ψ n a c x L hInput hc hRowCondition hPointCondition hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (hEMatrixDef ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, inv_mem5 hInput hL va _ hiSpec⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => hiSpec (z ▸ (consistentBlockSum.topPath hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, hEMatrixDef, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using hRowRepresentation
  obtain ⟨S, hS⟩ := exists_specializing_frame (μ := μ) hy
  have nb := regular_eventually_nhds r
  have hFixedPointProp : ∀ y, c.weightedSimplex y → ∀ x, D.bracket2 y *ᵥ x = x → c.AnnihilatesRows y 1 x := fun y r x e =>
    (hLocalProp y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have hLongCoeffZero : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have hChartProp := EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit hy
    have hShortRowDotZero : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((EntrywiseAnalyticAt.P.E D (o.pr x))⁻¹ * D.bracket2 (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => eq_of_eventually_same_value hy (nb.mono fun y r => ⟨_, consistentBlockSum.ofReal_dotProduct r.1 (fun k => ⟨row_mem2 r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (consistentBlockSum μ y 0) (hFixedPointProp y r _ (funext fun k => congrFun (congrFun (show D.bracket2 y *
          (EntrywiseAnalyticAt.P.E D y * ((EntrywiseAnalyticAt.P.E D (o.pr x))⁻¹ * D.bracket2 (o.pr x) * Y₀)) = EntrywiseAnalyticAt.P.E D y * ((EntrywiseAnalyticAt.P.E D (o.pr x))⁻¹ * D.bracket2 (o.pr x) * Y₀) by
            rw [← hChartProp.b, Matrix.mul_assoc (D.bracket2 D.y₀), ← Matrix.mul_assoc (EntrywiseAnalyticAt.P.E D y), ← Matrix.mul_assoc (D.bracket2 y),
              (EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit r.1).a]) k) i) u e l)).mpr (consistentBlockSum.topPath r.1)⟩)
    have hMatrixProductProp := e0.mul hy ((hS _ hy).mul hy (.const hy ((EntrywiseAnalyticAt.P.E D (o.pr x))⁻¹ * D.bracket2 (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hChartProp.u, ← Matrix.mul_assoc _⁻¹] at hMatrixProductProp
    generalize S * ((EntrywiseAnalyticAt.P.E D (o.pr x))⁻¹ * D.bracket2 (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at hShortRowDotZero hMatrixProductProp
    have q : entrywiseSpecializes μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : SquareMatrix s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact entrywiseSpecializes.one2 hy j i
      have := (hLocalProp _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ hMulInvEqOne2 :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (iterated_derivation_specializes r (w j) (b j) _).2.symm.trans ((congrArg _ ((row_dotProduct c _ _ _).symm.trans (hBaseProp _ this _ _))).trans (consistentBlockSum.topPath hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← hMulInvEqOne2]
      subst hV
      exact (congrArg (consistentBlockSum μ _ _) this).mpr (hMatrixProductProp j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.inv2 hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ hShortRowDotZero u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from hEMatrixDef ▸ hShortRowDotZero _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • permutationTags D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    eq_of_eventually_same_value hy (nb.mono fun y r => ⟨_, consistentBlockSum.ofReal_dotProduct r.1 (fun k => ⟨row_mem2 r u e k, rfl⟩) fun k =>
      consistentBlockSum.ofReal_dotProduct r.1 (hS y r.1 k) fun j => consistentBlockSum.const r.1 _, by
        have t := hFixedPointProp y r _ (EntrywiseAnalyticAt.P.chart2 ch idealUnit r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change consistentBlockSum μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ EntrywiseAnalyticAt.P.E D y *ᵥ (-I • permutationTags D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(hLocalProp y r _).1.2 (by simp [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq, show D.complexAdjoint y *ᵥ permutationTags y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm (permutationTags y) (permutationTags y)) k)]) [] e le_rfl]
          simpa using consistentBlockSum.topPath r.1
        | [i], _ =>
          rw [((aevalTower_aeval_scaled D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (consistentBlockSum.one2 r.1).neg2 r.1
          · simpa [t] using consistentBlockSum.topPath r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : Vec2 s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, hEMatrixDef]; rfl))
      · simp [hLongCoeffZero u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x hPointCondition i _ _ ((hL _).1 f.2).choose_spec)
  let derivations : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have hPhiDeriv : ∀ i f, φ (derivations i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have hDerivEMatrix : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) hEMatrixDef).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have monoElt : ∀ u e, ∃ t : SquareMatrix s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.monoElt (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, row_dotProduct, Matrix.sub_apply, mul_apply, transpose_apply, FiniteCoords.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (derivations i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [derivation_map_mul2, transpose_map, hDerivEMatrix] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (derivations i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => hPhiDeriv _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, row_dotProduct]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => monoElt (w i) (b i)
  let P : isChartPlace L s.N n := ⟨fun b => ⟨_, (hL _).2 (exists_value_frame_coord a hPointCondition b)⟩, derivations, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := intertwine_of_basis fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [hEMatrixDef]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, continuous_ad, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, hPhiDeriv i, hρ [] i, hDerivEMatrix i⟩, rank_eq_of_right_inverse hMulInvEqOne, lm⟩
  have hPhiJetsEq : ∀ u e, φ ∘ P.jets u e = φ ∘ ρ u e := fun u e => un ((realized_jet_row_eq re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.jets (w i) (b i) = Pi.single i 1 := fun i => un (by rw [realized_jet_row_eq re, single_one_vecMul, hEMatrixDef]; rfl)
  let P' : isChartPlace μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.Upper φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (hPhiDeriv i f).symm⟩⟩
  refine ⟨P, 𝓔, admissible_of_injective_and_span up inj ⟨fun i j => ⟨c.dt i j, frame_derivations_commute c i j⟩, lie_of_ad_intertwining hMulInvEqOne lm, ?_, fun i j => hCancelEMatrix ?_, fun i j => hCancelEMatrix ?_,
    fun i e => by rw [← jets_map_eq up, hPhiJetsEq]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (jets_map_eq up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, hMulInvEqOne, one_mulVec]
    obtain ⟨g1, g2, -⟩ := admissibility_along_disc c idealUnit aevalTower_aeval_scaled (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : continuous_ad P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, hMulInvEqOne, one_mulVec]; rfl
    refine ⟨hCancelEMatrix ?_, hCancelEMatrix (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, hEMatrixDef]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * continuous_ad P'.c (𝓔 *ᵥ Pi.single p 1) - continuous_ad P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = continuous_ad (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + continuous_ad P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => hCancelEMatrix (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [derivation_map_mul2, map_derivation_ad, isChartPlace.ad, continuous_ad, map_derivation_sum_smul, hDerivEMatrix] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], ad_zero,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (continuous_ad _ _), mulVec_mulVec, ← hDerivEMatrix, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * continuous_ad P'.c (𝓔 *ᵥ z) - continuous_ad P'.c (𝓔 *ᵥ z) * P'.Γ i =
        continuous_ad (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + continuous_ad P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [structureCombination_apply, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, hMulInvEqOne, one_mulVec, apply_single3, apply_single3, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => frame_derivations_commute c i j _
    simp only [hDerivEMatrix, derivation_map_mul2, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end PureShimura2.matrixSubring2.P
