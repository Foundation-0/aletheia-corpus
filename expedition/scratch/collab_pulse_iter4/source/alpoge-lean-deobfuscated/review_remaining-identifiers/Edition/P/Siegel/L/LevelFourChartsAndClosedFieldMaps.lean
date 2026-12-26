/- Reading edition
Characterizes the level four congruence subgroup, relates equal theta coordinates to group
translates, proves eventual coefficient bounds for integer polynomials and closedness of
chart field maps.
-/

import P.Siegel.A.AlgebraicCoverAnalyticLifting
import P.Siegel.M.ModelCoordinateIntegralityBounds
import P.Siegel.S.SiegelPeriodComparisonStatements

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.I
open Filter Topology Matrix MvPolynomial
open Siegel2.AnalyticUniformization Siegel2.FrobeniusProjectiveFiltration
variable {g M : ℕ}

def hTwoLeShift (g M : ℕ) : Subgroup (SubFamily g) := diagonal_equalizer_stable g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  MatrixFamily g ℤ →+* MatrixFamily g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem mem_levelFourSubgroup_iff {γ : SubFamily g} : γ ∈ hTwoLeShift g M ↔ γ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem exists_conj_of_coords_eq (routing_lower_bound : GramDeterminantBounds) (a2 : Siegel2.SecondAuxIndex) (hSum8 : AnalyticUniformization.hLambdaBounds) {𝒯} (lv : GradingRep g M 𝒯) {c₀ : LayeredIndex g M} {T v v'} (h : v ∈ SampleDomain M c₀ T)
    (h' : v' ∈ SampleDomain M c₀ T) (e : thetaCoordinates3 M c₀ T v = thetaCoordinates3 M c₀ T v') : ∃ γ ∈ hTwoLeShift g M, v' = act5 γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ siegelProof g, act2 (-γ.1) τ = act2 γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := routing_lower_bound g
    rw [a, a, show intToRat (-γ.1) = -1 * intToRat γ.1 by ext; simp [intToRat], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((hSum8 g).2.1 v').1.symm.trans (congrArg upperTriangularCoords e))
  obtain c | c := b.hLiftCongr γ hγ
  · exact ⟨γ, mem_levelFourSubgroup_iff.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, mem_levelFourSubgroup_iff.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg upperTriangularCoords (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem chart_mem_and_coords (hSum8 : AnalyticUniformization.hLambdaBounds) {c₀ : LayeredIndex g M} {T : Finset (LayeredIndex g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ siegelProof g)
    (h0 : thetaConstantAtLevel M τ c₀ ≠ 0) {x} (e : valueRatio M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    upperTriangularCoords τ ∈ SampleDomain M c₀ T ∧ thetaCoordinates3 M c₀ T (upperTriangularCoords τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (hSum8 g).1 τ h
  subst e
  refine ⟨⟨show sym (upperTriangularCoords τ) ∈ siegelProof g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [thetaCoordinates3, s, valueRatio, ratIndicator, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem eventually_coeff_bound_pow_two {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, HasPermutationExpansion f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, HasPermutationExpansion f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, HasPermutationExpansion.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (HasPermutationExpansion.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem rename6 {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : HasPermutationExpansion f D B) (k : σ → τ) :
    HasPermutationExpansion (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : FrobeniusProjectiveFiltration.hMulBound6) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : HasPermutationExpansion f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : IsHeightBounded3 Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : integralClosureSubring T →+* ℂ}

def specializationData4 (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : integralClosureSubring T →+* ℂ, x.1 = netParams (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem isClosed_chartFieldMaps (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (h : ImportedModel S X Z T ξ ev N) : IsClosed (specializationData4 T ξ) := by
  choose G _ hG using h.poly
  have a1 := coord_mem_integralClosure h
  let j : MvPolynomial (Fin m) ℚ →+* integralClosureSubring T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (integralClosureSubring T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using rat_mem_rational_hull T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have hEvalX : ∀ (φ : integralClosureSubring T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (val_coe φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : integralClosureSubring T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, val_aeval6 φ a1, funext h]
  have hPolyEval : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => hPolyEval (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (hPolyEval f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg netParams (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (hEvalX φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := guardedPhi _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (mem_all_valuation_iff_integral ((integralClosureSubring T).subtype.comp j)).2 fun O hO => mem_rational_hull_iff.1 a.2 O
        (fun i => hG i ▸ aeval_mem O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (integralClosureSubring T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (hEvalX φ i)
    exact ⟨φ, h1.trans (congrArg netParams (hT φ _ this).symm), this⟩

theorem right_independent_of_basis_change [IsAlgClosed L] (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (op : boundedRationalInteriorBall) (h : ImportedModel S X Z T ξ ev N) {Q : DefiningMatrices (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : integralClosureSubring T →+* ℂ) k, polyEvalAt (Q.P k) (netParams fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : AlgebraicBranchCover Q ({x | x.2 i = S i} ∩ specializationData4 T ξ) := by
  classical
  have a1 := coord_mem_integralClosure h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (isClosed_chartFieldMaps guardedPhi h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [netParams])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, hStep16⟩
    exact ⟨_, p2, by_contra fun h => hStep16 (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← valuation_pow2 ψ (a1 i), hi, val_one2])⟩), ψ, funext fun o => by simp [netParams, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_eval_coord_le h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, netParams] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : BoundedIndexData g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ integralClosureSubring T) : ∃ R, IsCharacteristicCover R ∧ ∀ φ : integralClosureSubring T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : integralClosureSubring T →+* ℂ) i (u : LayeredIndex g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [val_mul52 φ (a1 _) (prod_mem fun _ _ => a1 _), val_prod φ _ fun _ _ => a1 _, val_one2] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [val_mul52 φ (a1 _) (a1 _), val_one2] at e2
    rw [val_mul52 φ (pow_mem (a1 _) _) (a1 _), valuation_pow2 φ (a1 _), valuation_pow2 φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem eval_reindexed_poly (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (netParams t) (complexify2 (shiftedRenamedPoly J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [complexify2, eval_map, shiftedRenamedPoly, eval₂_rename, show netParams t ∘ finSuccEquiv n = t from funext fun i => by simp [netParams]]
  rfl

end

def tripleNormLimit {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : LayeredIndex g M) (R : Finset (LayeredIndex g M))
    (u : LayeredIndex g M → e) : Set (ParameterFiberPair g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ SampleDomain M c₀ R ∧
    thetaCoordinates3 M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem exists_pow_eval_lower_bound (routing_lower_bound : GramDeterminantBounds) (a2 : Siegel2.SecondAuxIndex) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (c0 : AnalyticUniformization.ArithmeticComputability) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (d1 : BlockDiagonalSymplecticEmbedding) (d2 : SiegelProductProjections)
    (pr : BoundedModelPairsExist) {𝒯} (lv : GradingRep g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : BoundedIndexData g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : DefiningMatrices (Option (Fin n)) (Fin m)} {𝒟}
    (cartanForm_map_one : ¬MvPolynomial.X 0 ∣ J) (sz : IsHeightBounded3 Y (shiftedRenamedPoly J)) (dg : J.totalDegree ≤ Y)
    (theta_structure_properties : Q.h = complexify2 (shiftedRenamedPoly J) ^ (a + 1)) (hDegLe27 : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (hGaloisDiff : ∀ (σ : L ≃ₐ[baseKernel T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integralClosureSubring T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k)
    (b : AlgebraicBranchCover Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ specializationData4 T ξ)
    (intCast_mulVec_eq : ∀ j, IsEquivariantSheetCover (complexify2 (shiftedRenamedPoly J)) (tripleNormLimit (complexify2 (shiftedRenamedPoly J)) 𝒟 c₀ R (cond j I.u' I.u)) (hTwoLeShift g M)) {w₀ s₀}
    {v₀ : Bool → Point3 g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ tripleNormLimit (complexify2 (shiftedRenamedPoly J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, blockDiagPoint v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (complexify2 (shiftedRenamedPoly J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [theta_structure_properties, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, hImageEq, hPrRest⟩ := pr g _ _ _ _ _ (fun j => ⟨intCast_mulVec_eq j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, hCover9⟩ := (exists_eq_right (p := fun S => IsEquivariantSheetCover (complexify2 (shiftedRenamedPoly J)) S Γ')).2 r1
  have p2 : (w₀, blockDiagPoint v₀, s₀) ∈ 𝒮 := hCover9.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, hPathSpec⟩ := exists_component_subgroup c2 hAuxInput12 hS p2
  have sub := fun p (hp : p ∈ _) => hCover9.subset (connectedComponentIn_subset 𝒮 (w₀, blockDiagPoint v₀, s₀) hp)
  obtain ⟨-, -, -, hLast11⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨cartanForm_map_one, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => mem_levelFourSubgroup_iff.1 (hImageEq j _), fun w => ?_,
    fun p hp => ?_, hGaloisDiff⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((hLast11 v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((hAuxInput12 g (v j)).2 _ (((intCast_mulVec_eq j).mem _ (h j)).2 _ (hImageEq j (Subgroup.inclusion g1 γ)))).2.1
    simp only [zilber_pink_main, symTrueBlock, actFiber, e, ((hLast11 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (hLast11 _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, hPhiProp, -, -, hPhiLast⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← hPhiProp, ← map_one φ, ← map_sub, hPhiProp, hPhiLast]
    split_ifs
    exacts [(mem_levelFourSubgroup_iff.1 (hImageEq j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := unmatched_card_bound_of_mixing Q hDegLe27 w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub hPathSpec
    have hEpsilonMem := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => hEpsilonMem s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := hEpsilonMem q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => exists_conj_of_coords_eq routing_lower_bound a2 hSum8 lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := hPrRest δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = actFiber γ.1 q := Prod.ext (e'.trans (by
      rw [actFiber, show q.1 = _ from e, ((hLast11 v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg blockDiagPoint (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, hPathSpec _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [zilber_pink_main, symTrueBlock, e, (hLast11 _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem cast_val_of_dvd (routing_lower_bound : GramDeterminantBounds) (a2 : Siegel2.SecondAuxIndex) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (c0 : AnalyticUniformization.ArithmeticComputability) (hInjective30 : AnalyticUniformization.PointMapInjective) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (rho_inv_mul_rho : AnalyticUniformization.ExistsLocalChart) (p1 : FrobeniusProjectiveFiltration.hMulBound6)
    (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (d1 : BlockDiagonalSymplecticEmbedding) (d2 : SiegelProductProjections) (pr : BoundedModelPairsExist) (eqn : ThetaEquations) (re : BoundedSeminormKernelGenerators) (frameEquations : BoundedDefiningMatrices) (op : boundedRationalInteriorBall) : PeriodRepresentationOfChartBounds :=
    fun g M m n lv => by
  classical
  choose 𝓔 hKPow E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨reductionConstant, R⟩ := re m
  obtain ⟨c, Eq⟩ := frameEquations n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_coeff_bound_pow_two (MvPolynomial.X (none : Option (LayeredIndex g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_coeff_bound_pow_two f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * reductionConstant), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hParam => ?_⟩
  have hDTwo := D.two
  have hPowMono : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * reductionConstant) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure D.mod
  have hEightMSqPos : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have hCondTauProperties : ∀ j, cond j τ' τ ∈ siegelProof g ∧ thetaConstantAtLevel M (cond j τ' τ) c₀ ≠ 0 ∧
      valueRatio M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have hLocCondition := D.loc.2.2.2.2.1
  obtain ⟨hOneLeY, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hDTwo).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : LayeredIndex g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (hDTwo.trans xl) xl
    (pow_mul X _ reductionConstant ▸ (hPowMono (by omega)).trans hParam) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, cartanForm_map_one, hScalarsFormula, theta_structure_properties, hDegLe27, hQCondition, hGaloisDiff⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hDTwo fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      filtrationScore_le_genericInner D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul hScalarsFormula).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := right_independent_of_basis_change guardedPhi op D.mod (Q := Q) (fun φ i => hQCondition φ i _ (by
    simp [val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) hEightMSqPos (sub_eq_zero.1 (by
      simpa using R I.u _ hOneLeY (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, hLocCondition, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, hTZeroMem, hTZeroNeZero⟩ := nz D.ty a1
  obtain ⟨U, u1, hULeMul, hURelation⟩ := rho_inv_mul_rho g M 𝒯 lv c₀ T₀ ((hT _).2 hTZeroMem)
  have n0 : ∀ p ∈ specializationData4 T ξ, eval p.1 (complexify2 (shiftedRenamedPoly J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_reindexed_poly, map_mul, aeval_X, e, val_mul52 φ (a1 _) (aeval_mem _ a1 G)] at h
    exact h2 _ ▸ hTZeroNeZero φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have intCast_mulVec_eq := fun j => b.orbit_classification c0 hInjective30 hAuxInput12 U (Γ := hTwoLeShift g M) (u1 ▸ inf_le_left) (by
    rw [hULeMul, hURelation]; exact fun _ h _ h' => exists_conj_of_coords_eq routing_lower_bound a2 hSum8 lv h h') theta_structure_properties
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have hCoordAnalytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => hCoordAnalytic _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => hCoordAnalytic _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← hKPow c₀ _ (hCondTauProperties j).1 (hCondTauProperties j).2.1 f hf, (hCondTauProperties j).2.2, ← hLocCondition]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_aeval6 φ a1, ← funext h2, val_zero2, aeval_rename] at this
        rw [← this, ← hLocCondition, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, hTZeroMem, n0 p hp.2 h j⟩
      rw [hULeMul, hURelation]
      exact ⟨_, chart_mem_and_coords hSum8 hTZeroMem.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [hULeMul, hURelation] at intCast_mulVec_eq
  have p0 : (netParams fun i => val ev (T i), S) ∈ specializationData4 T ξ := ⟨ev, rfl, fun i => (D.mod.ev_eq_matrix_expression i).symm⟩
  have p1' : eval (netParams fun i => val ev (T i)) (complexify2 (shiftedRenamedPoly J)) ≠ 0 := fun h => cartanForm_map_one (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (hProductBound Z ((hPowMono (by omega)).trans hParam)) ((eval_reindexed_poly _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := exists_pow_eval_lower_bound routing_lower_bound a2 hSum8 hAuxInput12 c0 c2 d1 d2 pr lv cartanForm_map_one (size p1 (rename6 (hProductBound _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hDTwo).le) (hPowMono (Nat.le_add_right _ _))))
    ((p1 _ J _ _ hScalarsFormula).1.trans (hPowMono (by omega))) theta_structure_properties hDegLe27 (hPowMono (by rw [Fintype.card_fin]; omega)) hGaloisDiff b
    (fun p hp => ⟨hp.1.trans hLocCondition, hp.2⟩) intCast_mulVec_eq (v₀ := fun j => upperTriangularCoords (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, chart_mem_and_coords hSum8 hTZeroMem.1 (hCondTauProperties j).1 (hCondTauProperties j).2.1 (hCondTauProperties j).2.2 (n0 _ p0 p1' j)⟩
  have hLast11 := ((d2 g).2.2.2 fun j => upperTriangularCoords (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (hLast11 false)).trans ((hSum8 g).1 τ D.loc.1),
    (congrArg sym (hLast11 true)).trans ((hSum8 g).1 τ' D.loc.2.1), rfl⟩

end Siegel2.uniformHeightOrSubspace.I
