/- Reading edition
Compares two realized frames attached to coordinate charts, showing they differ by a
transition matrix, that pullback homomorphisms are surjective, and assembles an
equivariant frame comparison statement from these pieces.
-/

import P.PureShimura.F.FrameRankAndDescentLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex GradedPairingData)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N : ℕ} {c c' : FiniteCoords μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : isChartPlace A N n} {P' : isChartPlace A' N n} {𝓔 ePrime : Matrix (Fin N) (Fin D.n) μ.M}

theorem real_pull {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : SquareMatrix D.n ℚ} (h : D.Hom D α) (u : IsUnit (ratMatrixToComplex α).det) {π} (p : μ.IsPullback2 α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (ratMatrixToComplex α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := exists_right_inverse_of_full_rank re.lie.1
  have l : ∀ x, (ratMatrixToComplex α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((ratMatrixToComplex α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (ratMatrixToComplex α).map (algebraMap ℂ μ.M) := by
    have := intertwining_map_ringHom h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (conjDerivation_apply2 _ _).symm, ?_, ?_⟩,
    rank_eq_of_right_inverse (X := (ratMatrixToComplex α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [pull_row_eq, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (derivation_map_mul2 (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((ratMatrixToComplex α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => conjDerivation_apply2 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := intertwining_map_ringHom re.lie.2 (π : μ.M →+* μ.M) ((ratMatrixToComplex α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem derivation_row_change_of_coords (j : Fin n) (r : Vec2 D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact derivation_expand_in_frame c c' j _
theorem row_nil_change (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem exists_transition_matrix (hOkPrime : P'.withinBounds) (re : Real c P (ψ.comp φ) 𝓔) (complexRe : Real c' P' (ψ.comp φ') ePrime)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : SquareMatrix N F, ePrime = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (Vec2 D.n μ.M) := ⟨⟨{r | ∃ e : Vec2 N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have hRangeSmul : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using frame_row_mem_of_closed hOkPrime complexRe U (fun a => hRangeSmul _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact row_nil_change (c := c) b ▸ U.sum_mem fun i _ => hRangeSmul _ ((complexRe.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (derivation_row_change_of_coords (c := c) j _)).mpr (U.sum_mem fun i _ => hRangeSmul _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (derivation_vecMul ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem exists_transition_compatible (idealUnit : PureShimura2.N.domainAutomorphismProperties) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (inj : Function.Injective ψ) (ok : P.withinBounds) (hOkPrime : P'.withinBounds) (re : Real c P (ψ.comp φ) 𝓔)
    (complexRe : Real c' P' (ψ.comp φ') ePrime) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.IsTransition φ P' φ' d e ∧ ePrime = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := exists_transition_matrix hOkPrime re complexRe (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', hESpec⟩ := exists_transition_matrix ok complexRe re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank re.lie.1
  obtain ⟨Y', hY'⟩ := exists_right_inverse_of_full_rank complexRe.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (complexRe.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := structureCombination_map ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := structureCombination_map ψ _
  have hMulVecComm : ∀ x, ePrime *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, comp_mulVec4]
  have hMapInj : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (hMapInj (eq_of_mul_right_inverse hY' ?_)), fun x => hMapInj (eq_of_mul_right_inverse hY ?_)⟩, inj.comp_left ?_, fun i => hMapInj (eq_of_mul_right_inverse hY ?_),
    hMapInj (eq_of_mul_right_inverse hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, derivation_expand_in_frame c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((complexRe.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← hESpec, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, complexRe.lie.2, hMulVecComm]
  · obtain ⟨a0, a1⟩ := frame_section_row_values ok re hY
    obtain ⟨hFactor, b1⟩ := frame_section_row_values hOkPrime complexRe hY'
    have := mulVec_eq_of_rows_agree hOkPrime complexRe ((admissibility_along_disc c' idealUnit aevalTower_aeval_scaled hFactor b1).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [hFactor, row_nil_change (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [row_nil_change (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [b1, show c'.row [i] b = _ from derivation_row_change_of_coords (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← derivation_expand_in_frame c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, complexRe.lie.2, ← mulVec_mulVec, mulVec_sub ePrime, mulVec_mulVec _ ePrime Y', hY', one_mulVec,
      show ePrime *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from hMulVecComm (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [comp_mulVec4, am', q]
    exact this
  · have a := derivation_map_mul2 ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.localPairing φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [isChartPlace.localPairing, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (complexRe.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact derivation_expand_in_frame c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (complexRe.co b).2.2.1.trans ((row_nil_change (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem surjective_of_translation_hom {T : AuxiliaryBounds} (va : DiscreteValueAndLogHeightBounds) {g : T.G} {π} (p : encodedChartWitness g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, ext_iota, ext_iota, ext_iota, ext_iota]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem hkm2 (idealUnit : PureShimura2.N.domainAutomorphismProperties) (va : DiscreteValueAndLogHeightBounds) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) : equivariantFrameComparison :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 ePrime g π π' _ ok hOkPrime _ _ s re complexRe p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := real_pull complexRe h (isUnit_det_group_matrix g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact exists_transition_compatible idealUnit aevalTower_aeval_scaled ψ.injective ok hOkPrime re this (fun i f => (s i f).1) fun i => (surjective_of_translation_hom va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (conjDerivation_apply2 _ _).symm⟩

theorem realLift_comp {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.Upper ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, hLeMul3, hMapEq53, _, hLast8⟩ := up
  ⟨fun b => ⟨(congrArg φ (hLast8 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((hLast8 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (hLeMul3 ▸ (re.co b).2.2.1 :), ((hLast8 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [isChartPlace.ad, hMapEq53]; rfl)⟩
theorem realization_map_fixed {φ : A →+* μ.M} (ok : P.withinBounds) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : SquareMatrix D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (frame_row_mem_of_closed ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : Vec2 D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem comp_map {s : GradedPairingData} {P : isChartPlace A s.N n} {ε : A →+* A'} {g} (h : IsCompatibleGauge P ε g) (σ : A' →+* F) : IsCompatibleGauge P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := intertwining_map_ringHom h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, isChartPlace.ad, structureCombination_map, grading_map] at this
    exact this⟩

theorem tau2 (a2 : Siegel2.F.GaloisTransitivity) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (va : DiscreteValueAndLogHeightBounds) (sum_smul_apply : PolynomialBoundOfLogDescent) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (nn : BoundedThetaSetupExists) (fr : LocalStructureStatement) : SemisimpleTorsionApproximation :=
    fun D s l H ν 𝒬 E₀ sh adjTracePair T o m K μ ψ a c x L P 𝓔 hIgnore hMulZero horizPoints hL ok re => by
  have r := hMulZero x horizPoints
  have hy := r.1
  obtain ⟨⟨hInvFirst, hInvSecond⟩, ⟨𝒟, hDSpec⟩, -⟩ := sh.inv
  replace hInvSecond := fun g => (hInvSecond ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hInvFirst.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := exists_right_inverse_of_full_rank adjTracePair.2.1.1
  obtain ⟨S, hS⟩ := sum_smul_apply _ _ L P ∅ ok
  have pt : ∀ y, c.weightedSimplex y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      consistentBlockSum μ y ((hbStep (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.IsSpecialPoint y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, hFrameInput3, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh adjTracePair K μ c B P₁ _ 𝓔 y ε hFrameInput3 (realLift_comp up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((hInvSecond k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (entrywiseSpecializes.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).inv2 r.1 d
    obtain ⟨W, hWidthBound, hGeodesicDist⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(hbStep (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', substPoly_mul, ((hInvSecond k).1 m).2 Q a, substPoly_map_id, ← hWidthBound, ← hGeodesicDist,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← map_substPoly, ← map_substPoly, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have hCountable : Countable AlgNumbers.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgNumbers) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure AlgNumbers ℂ := mem_algebraicClosure_iff.2 ((a2 _ hCountable).2.1 ((hbStep (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (hbStep (Int.castRingHom ℂ) (ratMatrixToComplex δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := comp_map gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (hIgnore.cm x cm _ _ ((hIgnore.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := hDSpec (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.standard_statement.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (hbStep (Int.castRingHom ℂ) g Q) j)⟩
        rw [map_substPoly, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, substPoly_mul _ k, ((hInvSecond k).1 m).2 Q a, substPoly_map_id])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := image_mem_local_ring hIgnore hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((regular_eventually_nhds r).and (eventually_mem_local_ring hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have hMulInvEqOne := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine mulVec_eq_of_rows_agree ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((aevalTower_aeval_scaled D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((adjTracePair.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb hMulInvEqOne w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = hbStep (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← substPoly_map_id, h Q a, ← substPoly_mul, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, hIndex⟩, h⟩ := exists_linear_relation2 hIgnore hL (fun _ : Unit => (hbStep (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (hbStep (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => automorphism_fixes_image hIgnore va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, b1, hBetaSpec⟩ := hIgnore.level2 γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (ratMatrixToComplex (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := realization_map_fixed ok re fx
        (row_invariant_of_fixed_coords (isUnit_det_group_matrix γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * EntrywiseAnalyticAt.domainActionMatrix D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, hBetaSpec, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh adjTracePair β b1 Q q)
      rw [map_substPoly, map_substPoly, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [map_substPoly, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← hMulInvEqOne, ← Matrix.mul_assoc, substPoly_mul, n,
        ← substPoly_mul, Matrix.mul_assoc, hMulInvEqOne, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (hbStep (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (of_local_separation frameworkInput (by
      filter_upwards [nb, eventually_mem_local_ring hy fun i => lm (g i), eventually_mem_local_ring hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (consistentBlockSum.neg2 m ⟨p' i, rfl⟩)
      refine ⟨continuousWithinAt_of K.toThetaCoordinateChange m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (hIgnore.cm x cm g _ ((hIgnore.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((consistentBlockSum.sum2 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (consistentBlockSum.topPath m).2))
  exact ⟨f i () * ⟨_, inv_mem5 hIgnore hL va _ hIndex⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => hIndex (by rw [z]; exact (consistentBlockSum.topPath hy).2)])⟩

end PureShimura2.matrixSubring2.P
