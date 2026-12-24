/- Reading edition
Collects supporting lemmas on level-set membership, p-adic component bounds, coordinate
weight divisibility, rational Frobenius lifts, valuation power bounds and common algebraic
generators, then assembles the main reduction from the core statements.
-/

import P.PureShimura.I.IsogenyEndomorphismIntegralityLemmas
import P.PureShimura.A.AlgebraicGeneratorAndUniformReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2 coordWeight)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [hp : Fact p.Prime] {e : Environment D C p}
theorem mem_good_of_mem_levelSet {k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h : k ∈ levelCongruenceSet D p 3) : k ∈ e.hImageMem4 := ⟨1, 1, k, h, absoluteHeight_self, by rw [adelic_map_one, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [normProduct.ratMatrixToComplex, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem entry_bound_one_of_mem_levelSet {k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h : k ∈ levelCongruenceSet D p 3) (q : PrimesAwayFromP p) : densityProperty q 1 k ∧ densityProperty q 1 k⁻¹ :=
  ⟨(congruentMod_iff_entry_bounds.1 h.2.1 q).entry_bound_one_of_close (norm_natCast_le_one5 q 3) one_entries_norm_le_one, by simpa using congruentMod_iff_entry_bounds.1 h.2.2 q⟩
theorem componentBounded_of_pPower_integral {n j : ℕ} {β : SquareMatrix n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : PrimesAwayFromP p) : densityProperty q 1 (auxWidth p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, hNormLeR hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem denominatorBound_of_heightData {N : ℕ} {θ : SquareMatrix D.n ℚ} (h : normProduct.IsBoundedIsogeny D D N θ) : Lower2 N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem coordWeight_mul_dvd {c k : ℕ} (hk : 0 < k) : coordWeight c p * k ∣ coordWeight (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold coordWeight
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def SameCoset (e : Environment D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → isAdmissibleTorusPoint D 𝔱 x → C.GaloisCompatibleData (e.v.σ ^ f) x x u →
  ∃ δ, isFixedTorusConjugate D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, logT p M → Eqv p M δ (queryKey (u M))) ∧
  ∀ x 𝔱 δ' (g : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (f : ℕ), 0 < f → isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 δ' → Lie.isAutomorphismMatrix D.L g → (∀ a ∈ 𝔱, g *ᵥ alpha_coroot p a = alpha_coroot p a) →
    g ^ f = auxWidth p δ' → ∃ δ, isFixedTorusConjugate D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (auxWidth p δ).map (· q) = (g ^ c').map (· q)
def IsCompatibleGauge (e : Environment D C p) : Prop := ∀ a ∈ e.hImageMem4, Lie.isAutomorphismMatrix D.L a ∧ a⁻¹ ∈ e.hImageMem4 ∧ ∀ b ∈ e.hImageMem4, a * b ∈ e.hImageMem4
theorem IsCompatibleGauge.inv2 (G : IsCompatibleGauge e) {a} (h : a ∈ e.hImageMem4) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : CoordinateFamily e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : RationalSubspace D.n} {r₀ c c' : ℕ}
theorem FrobeniusStepData.exists_rational_frobenius_lift (R : SameCoset e r₀ c c') (h3 : 3 < p) (hOrderAux : FrobeniusStepData Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : isAdmissibleTorusPoint D 𝔱 Z.y) :
    ∃ δ, isFixedTorusConjugate D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ auxWidth p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := hOrderAux.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, eq_of_congruent_all_levels hp.out h3 fun M l => congruentMod_iff_entry_bounds.2 fun q =>
    (congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv hp.out (k M l)) q).trans (congruentMod_iff_entry_bounds.1 (h2 M l.1 l.2.2) q)]
theorem FrobeniusStepData.bounded_equiv_of_indep_specialization (R : SameCoset e r₀ c c') (G : IsCompatibleGauge e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ levelCongruenceSet D p 3)
    (hOrderAux : FrobeniusStepData Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : isAdmissibleTorusPoint D 𝔱 Z.y) (ta : FixesCombinedOffsets Z.a 𝔱 γ) {x w' E j} (mv : SingleStepContraction (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : SquareMatrix D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ Lower2 (p ^ j) α ∧ Z.a = auxWidth p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, densityProperty q 1 w'⁻¹) ∧ isAdmissibleTorusPoint D (𝔱.map β.mulVecLin) x ∧
      (∀ g, FixesCombinedOffsets Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ alpha_coroot p z = w' *ᵥ alpha_coroot p z) ∧
      ∃ δ, isFixedTorusConjugate D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * auxWidth p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : PrimesAwayFromP p, q.1.1 ∣ r₀ → (w' * auxWidth p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, hAlphaSpec, hAlphaAux, -⟩ := mv
  have dα := denominatorBound_of_heightData hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := mem_good_of_mem_levelSet (e := e) hOrderAux.on.1
  obtain ⟨hOneLeZ2, dvd_of_hat_eq_zero⟩ := G.inv2 hz
  have hBetaMulAlpha : auxWidth p β * auxWidth p α = 1 := by rw [← adelic_map_mul, e1, adelic_map_one]
  have e3 : w'⁻¹ = auxWidth p β * Z.a := by rw [hAlphaAux, ← Matrix.mul_assoc, hBetaMulAlpha, Matrix.one_mul]
  have hInvMulEqOne : w'⁻¹ * (Z.a⁻¹ * auxWidth p α) = 1 := by rw [e3, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, hOneLeZ2, Matrix.one_mul, hBetaMulAlpha]
  have hInvMul8 : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ hInvMulEqOne)))
  have hWMulBeta : w' * auxWidth p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← hOneLeZ2, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← e3, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 hInvMul8, Matrix.one_mul]
  have hInvMulAlpha : Z.a⁻¹ * auxWidth p α = w' := by rw [← hWMulBeta, Matrix.mul_assoc, hBetaMulAlpha, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos hOrderAux.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := hOrderAux.exists_rational_frobenius_lift R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (powAct hOneLeZ2 dvd_of_hat_eq_zero) γ n).symm
  have hw : ∀ n : ℕ, w' * (auxWidth p β * (Z.a * γ * Z.a⁻¹) ^ n * auxWidth p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWMulBeta, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dvd_of_hat_eq_zero, Matrix.one_mul,
      Matrix.mul_assoc, hInvMulAlpha]
  have k2 : (Z.a * γ * Z.a⁻¹) ^ (f * c) = auxWidth p δ' := by rw [hg, ← k', Matrix.mul_assoc, hOneLeZ2, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (mem_good_of_mem_levelSet hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) k2
  have hPowEq : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, hAlphaAux, hInvMul8, fun q => e3 ▸ (componentBounded_of_pPower_integral (fun i i' => (den i' i).2) q).densityOne_mul (entry_bound_one_of_mem_levelSet hOrderAux.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [hAlphaSpec, ← rational_action_mul, e1, rational_action_one] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← adelic_map_mulVec, mulVec_mulVec _ w', hWMulBeta]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, dvd_of_hat_eq_zero, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← adelic_map_mulVec, mulVec_mulVec _ w', hWMulBeta] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, hOneLeZ2, one_mulVec]
  · have := map_isIntegral_int (powAct e1 e2) (isIntegral_of_pow hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, hPowEq, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show powAct e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (powAct e1 e2) _ _).symm, hPowEq, adelic_map_mul, adelic_map_mul, adelic_map_pow, ← k2,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * auxWidth p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, adelic_map_mul, adelic_map_mul, adelic_map_pow, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (auxWidth p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem G_mono2 {n l : ℕ} {H : Transfer4.WeightedLieData n l} {R : Type} [CommRing R] {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    FiniteGrowthAlgebra.G H Λ A ≤ FiniteGrowthAlgebra.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem mem_full_and_reduction_of_factorization {e : Loc p} {Λ b} (h : ∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) :
    b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ e.modularRelationBound Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (G_mono2 le_top le_top hk) ((le_sup_left : FiniteGrowthAlgebra.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem exists_valuation_pow_bound {n : ℕ} (ν : ℂ → ℝ) (ϱ : SquareMatrix n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem fixedVectorsCommuteAt.pow {q η} (h : fixedVectorsCommuteAt (p := p) D q η) {m : ℕ} (hm : 0 < m) : fixedVectorsCommuteAt D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem mem_realSpan_top {n : ℕ} (y : Vec2 n ℝ) : y ∈ project2 (⊤ : RationalSubspace n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [countable_algebraicClosure_rat, Pi.single_apply]; split_ifs <;> simp⟩)
theorem FieldInequalityAt.surjective_mulVec {c x h} (a : FieldInequalityAt P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, e3⟩, -, E₀, on, hInvMulEqOne⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨normProduct.ratMatrixToComplex β *ᵥ z', ?_⟩
  rw [← e3, hInvMulEqOne, mulVec_mulVec, Matrix.mul_assoc, show normProduct.ratMatrixToComplex α * normProduct.ratMatrixToComplex β = normProduct.ratMatrixToComplex (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, normProduct.ratMatrixToComplex, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem generalPosition_of_expansion (h : ExpansionTermIndex P b γ) : GeneralPosition2 D ⊤ 0 P.y ∧ genericFiberImageIsWeightSpace ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, mem_realSpan_top _⟩, trivial, fun z _ => by simp [ad, matrixCentralizer], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.surjective_mulVec (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, mem_realSpan_top _, funext fun j => by
    simp only [permutationTags, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem commute_of_mem_realSpan {U : RationalSubspace D.n} {t : Vec2 D.n ℚ} {y : Vec2 D.n ℝ} (hy : y ∈ project2 U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ countable_algebraicClosure_rat t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (countable_algebraicClosure_rat a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, countable_algebraicClosure_rat, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem natDegree_minpoly_le_of_mem_adjoin {n : ℕ} {θ z : SquareMatrix n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem exists_common_algebraic_generator {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := exists_algebraic_fixing_generator (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem main_of_core : MainReductionStatement := by
  rintro S ⟨env, rec, root, hBaseFact, grp, -, inner_frame_apply_eq_matrix_sum, base, rat, frobenius_twist_separable_of_inputs, one_le_Co, tor, pass, height_bound_of_coordinate_selection, theta, hThetaAux, den, ord, -, -⟩ hb lieCenter D hD r₀ hr h2
  obtain ⟨g, c1, ζ, hOneLeZ2, env⟩ := env D hD
  obtain ⟨radius, ζ', hR, dvd_of_hat_eq_zero, rec⟩ := rec D hD
  obtain ⟨cRoot, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, hzCondition, hzSpec⟩ := exists_common_algebraic_generator hOneLeZ2 dvd_of_hat_eq_zero
  obtain ⟨yBound, hY, hBaseFact⟩ := hBaseFact D _ g hD
  obtain ⟨c2, -, grp⟩ := grp D _ g hD
  obtain ⟨frameBound, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D _ g hD
  obtain ⟨cBase, -, base⟩ := base D _ g hD
  obtain ⟨ratBound, -, rat⟩ := rat D _ g hD
  obtain ⟨cComm, -, frobenius_twist_separable_of_inputs⟩ := frobenius_twist_separable_of_inputs D _ g hD
  obtain ⟨etaConstant, -, one_le_Co⟩ := one_le_Co D _ g hD
  obtain ⟨cTor, -, tor⟩ := tor g.toTaggedSlotIndex
  obtain ⟨passBound, hP, pass⟩ := pass D _ g hD
  obtain ⟨cHeight, -, height_bound_of_coordinate_selection⟩ := height_bound_of_coordinate_selection D _ g hD
  obtain ⟨ordBound, -, ord⟩ := ord D _ g hD
  obtain ⟨auxBound, -, hb⟩ := hb D _ g hD
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨denBound, den⟩ := den D
  have h0 : 0 < cRoot * (passBound * radius) := by positivity
  obtain ⟨finalBound, -, lieCenter⟩ := lieCenter r₀ _ hr.out.pos h0 D _ g hD
  refine ⟨_, c1 + radius + yBound + c2 + frameBound + cBase + ratBound + cComm + etaConstant + cTor + passBound + cHeight + ordBound + auxBound + finalBound + r₀, z, h0, hzCondition,
    fun p v y u cp cy cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (hzSpec _ hz).1
  have G : IsCompatibleGauge e := fun a h => ⟨((inner_frame_apply_eq_matrix_sum p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : SameCoset e (3 * r₀) radius cRoot := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (hzSpec _ hz).2, root p⟩
  obtain ⟨Y, hBaseFact⟩ := hBaseFact p e eg (by omega)
  obtain ⟨E, b, γ, hGamma, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, hEta, hEtaBound, hEtaMulLe, hEtaLt⟩ := (one_le_Co p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk hGamma cy cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η hEta hEtaBound
  obtain ⟨hFirstCond, hSum, hRatCond, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 hEtaMulLe
  have wn := bs.2.2.2.2.2
  have hBaseAux := frobenius_twist_separable_of_inputs p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, hRhoSpec⟩ := tor p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) b {j ^ m} (mem_full_and_reduction_of_factorization wn).1 hBaseAux.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem hFirstCond m, hBaseAux.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) hSum), Commute.pow_left hRatCond m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := exists_valuation_pow_bound (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, hOrderAux⟩ := pass p e eg (by omega) _ Y hBaseFact ⊤ _ b γ ϱ B bs (mem_full_and_reduction_of_factorization wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := hOrderAux.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := height_bound_of_coordinate_selection p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (hOrderAux.fix _ _ pp (hRhoSpec _ (Finset.mem_singleton_self _))) (hEtaLt.pow hm)
  have ta := ta γ (mem_good_of_mem_levelSet bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (passBound * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP hBaseFact (generalPosition_of_expansion bs).1
    (generalPosition_of_expansion bs).2 bs wn hOrderAux ha
  obtain ⟨α, β, -, -, -, -, -, -, hInvMul8, hCubicBound, mt', hShiftChain, δ, d1, d2, d3, hCombinedWidthBound⟩ := hOrderAux.bounded_equiv_of_indep_specialization R G (by omega) hR bs.2.2.2.1 mt ta mv (passBound * radius)
  obtain ⟨t, ht, sp⟩ := (hThetaAux D _ x mt').2
  obtain ⟨θ, N, -, hThetaSpec, -, hThetaPowers⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (commute_of_mem_realSpan mt'.1.2.2 ((mt'.2 _).1 ht))
  have hThetaPowOne := hThetaPowers 1 one_pos
  rw [pow_one] at hThetaPowOne
  have i0 : isFixedTorusConjugate D _ θ := ⟨hThetaSpec.2.1, (denominatorBound_of_heightData hThetaSpec).2.1, fun z hz => (hThetaPowOne.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have hSubAddBound := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (natDegree_minpoly_le_of_mem_adjoin hThetaPowOne.1) 1) _)
  have hDenBound := fun δ N' i => den _ x θ δ N N' mt' i0 i (denominatorBound_of_heightData hThetaSpec) hSubAddBound
  have hEBound := frobenius_level_bound_of_estimates (E := (yBound * passBound * (a + 1) * p ^ (passBound * (B + 1) + 1)) ^ ordBound + N + (N + 2) ^ denBound * p ^ (cRoot * (passBound * radius)) +
      ((N + 2) ^ denBound + (cRoot * (passBound * radius) + 1) * (f * radius)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ hGamma lw (G.inv2 (mem_good_of_mem_levelSet bs.2.2.2.1)).1
    (fun q => (entry_bound_one_of_mem_levelSet bs.2.2.2.1 q).2) hInvMul8 hCubicBound mt' ((hShiftChain γ).1 ta) i0 (denominatorBound_of_heightData hThetaSpec) (hDenBound θ 1 i0).2.1 ⟨(hDenBound θ 1 i0).1, hSubAddBound⟩
    (fun δ N' i => (hDenBound δ N' i).2.2) d1 d2 (Nat.mul_pos hOrderAux.frob.1 hR) d3 hCombinedWidthBound
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ finalBound ≤ p ^ (c1 + radius + yBound + c2 + frameBound + cBase + ratBound + cComm + etaConstant + cTor + passBound + cHeight + ordBound + auxBound + finalBound + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hFirstConclusion, k2⟩ := lieCenter p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk hGamma hEBound
  refine ⟨_, _, x, w, _, θ, δ, hEBound, ?_, fun hInput => ?_, fun N g a b c d => (k2 N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm cRoot]
    exact ((mul_dvd_mul_right hOrderAux.frob.2.2.1 radius).trans (coordWeight_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (coordWeight_mul_dvd hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := hFirstConclusion hInput
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end PureShimura2.LatticeModel
