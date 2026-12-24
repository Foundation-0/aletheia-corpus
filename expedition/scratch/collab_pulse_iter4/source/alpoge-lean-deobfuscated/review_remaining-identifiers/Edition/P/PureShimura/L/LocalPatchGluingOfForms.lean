/- Reading edition
Studies an invariant quadratic form on the domain, proving equivalence with the Euclidean
norm and entry bounds, then defines patch data and a gluing property producing a global
automorphic approximant from local functions.
-/

import P.PureShimura.Z.ZilberPinkInputStatements
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.B.BoundedDomainChartGrowth

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.Std
open Matrix Complex Filter Topology PureShimura2.SubdataAndModularForms
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure FrameworkConditions isLieEmbeddingWithBasepoint UniformApproximationBound2 isIrreducibleDatum AdmissibleExtension ExponentVector SubFamily)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open L (hgZero2)

theorem domainPairMatrix_automorphism_invariant {D : Datum2} {h : SquareMatrix D.n ℝ} (a : N.isAutomorphismMatrix D h) (y v : Vec2 D.n ℝ) : hPolar D (h *ᵥ y) (h *ᵥ v) = hPolar D y v := by
  rw [hPolar, EntrywiseAnalyticAt.P.twisted_killing_transpose_conj a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, hPolar]
theorem eq_zero_of_zsmul_eq_zero {D : Datum2} {y : Vec2 D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ hPolar D y v ∧ hPolar D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, hPos55, a⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (Q := D.twistedKillingForm y) (EntrywiseAnalyticAt.P.point2 h).2
  obtain ⟨S, S0, b⟩ := FunctionalTranscendence.BoundedDomainChart.exists_biadditive_polarization (toBilin' (D.twistedKillingForm y))
  exact ⟨μ, S, hPos55, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem partitionEntropy {D : Datum2} {y : Vec2 D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : SquareMatrix D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * hPolar D y (A *ᵥ v) ≤ hPolar D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, hPos55, S0, a⟩ := eq_zero_of_zsmul_eq_zero h
  refine ⟨⌈S / μ⌉₊, fun A k hK6 b i j => (le_div_iff₀ hK6).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have hMulLe := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) hPos55.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at hMulLe
  refine le_of_eq_of_le ?_ hMulLe
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem exists_conj_perturbation_bound {D : Datum2} {y : Vec2 D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → SquareMatrix D.n ℝ) {η : ℝ} (hBaseCase7 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : SquareMatrix D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, hPolar D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * hPolar D y v := by
  obtain ⟨μ, S, hPos55, S0, a⟩ := eq_zero_of_zsmul_eq_zero h
  have c : ContinuousAt (fun u : hasGraphSizeBound D.n => (of u)⁻¹) (1 : SquareMatrix D.n ℝ) := continuousAt_matrix_inv (1 : SquareMatrix D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : hasGraphSizeBound D.n in 𝓝 (1 : SquareMatrix D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : SquareMatrix D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos hBaseCase7 hPos55)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 hBaseCase7.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : Datum2) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℝ)
structure StdModularFamily (k : ℕ) (Γ : Subgroup (IntGL D.n)) (Ω : Set (Vec2 D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → SquareMatrix D.n ℝ)
    (f : ι → Vec2 D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ IsTrivialOn D (l a), ∃ h ∈ FrameworkConditions D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ FrameworkConditions D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ FrameworkConditions D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * hPolar D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ hPolar D y₀ v
  rational_point_approximation_holds : ∀ h ∈ FrameworkConditions D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, hPolar D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * hPolar D y₀ v) → ∀ x, (∀ i, x ∈ IsTrivialOn D (l (a i))) → approxClosure D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ IsTrivialOn D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ approxClosure D (1 / k) x' x
  grp : ∀ γ ∈ Γ, hgZero2 ℝ γ ∈ FrameworkConditions D ∧ (∀ y ∈ Ω, act2 γ y ∈ Ω) ∧ ∀ y ∈ D.X, act2 γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | approxClosure D r (act2 γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * hgZero2 ℝ γ.1 = hgZero2 ℝ γ.1 * l a ∧
    ∀ y ∈ IsTrivialOn D (l a), f (γ • a) (act2 γ.1 y) = D.idx5 (domainActionMatrix D γ.1) y ^ k * f a y
  rowSchedule : ∀ a, D.IsHolomorphicAtIdentity (f a) ∧ ∀ y ∈ IsTrivialOn D (l a), norm2 D k (f a) y ≤ 1
def archimedeanSum : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (IntGL D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), StdModularFamily c η D y₀ t k Γ Ω s l f →
  ∃ u, D.IsHolomorphicAtIdentity u ∧ (∀ y ∈ D.X, norm2 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ IsTrivialOn D (l a), (∀ x, approxClosure D 1 x y → x ∈ Ω) → norm2 D k (u - f a) y ≤ 1 / 2
end

theorem exists_ringEquiv_of_square_full_rank {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : SquareMatrix n ℝ ≃+* SquareMatrix m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem isHolomorphic_mul_pow {D : Datum2} {f j : Vec2 D.n ℝ → ℂ} (a : D.IsHolomorphicAtIdentity f) (b : D.IsHolomorphicAtIdentity j) (k : ℕ) : D.IsHolomorphicAtIdentity fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, b1, b2⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (b1.pow k), fun y m => by simp only [a2 y m, b2 y m]⟩

theorem patchGluing_of_base (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (gp : QuadraticFieldExtensionBound) (st : UniformApproximationBound2) (D₁ : Datum2) (t₁ : Fin 2 → SquareMatrix D₁.n ℝ) {η : ℝ} (hBaseCase7 : 0 < η)
    (a1 : ∀ i, hasFamilySizeWithAdvice D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, isLieEmbeddingWithBasepoint D₁ D g → (∀ i, t i * g = g * t₁ i) → archimedeanSum c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := partitionEntropy (D := D₁) EntrywiseAnalyticAt.P.base_point_mem_domain
  obtain ⟨δ, δ0, hDeltaLeft, hDeltaRight⟩ := exists_conj_perturbation_bound EntrywiseAnalyticAt.P.base_point_mem_domain t₁ hBaseCase7
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k hK Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, hPhiProp⟩ := exists_ringEquiv_of_square_full_rank r.1 r.2.1
  obtain ⟨T1, hAlgSizeBounds, -, hTorsionValues, j, hFirstCond, hSum, hCubic, hValBounds⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : Vec2 D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => hPhiProp y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → SquareMatrix D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have hMemIff : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ IsTrivialOn D (Φ h) ↔ x ∈ IsTrivialOn D₁ h := fun h x => and_congr (hMemIff x) (by rw [mv, inj])
  have cl : ∀ ρ x y, approxClosure D ρ (g *ᵥ x) (g *ᵥ y) ↔ approxClosure D₁ ρ x y := fun ρ x y => and_congr (hMemIff x) (by
    rw [← mulVec_sub, ← hPolar, hAlgSizeBounds, hPolar])
  have hPhiMemIff : ∀ h, Φ h ∈ FrameworkConditions D ↔ h ∈ FrameworkConditions D₁ := fun h => (hValBounds h _ (p1 h)).2.1
  have hJNeZero : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (hCubic x m).1, z]; simp)
  have hTransform : ∀ (F : Vec2 D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → norm2 D k F (g *ᵥ x) = norm2 D₁ k F₁ x := fun F F₁ x m e => by
    rw [norm2, norm2, e, ← (hCubic x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have hFactorEq : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hJNeZero x m), one_pow, mul_one]
  obtain ⟨φ, hPhiInj, hPhiEq⟩ : ∃ φ : IntGL D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = hgZero2 ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = act2 γ (g *ᵥ x) := fun γ x => by rw [← mv, hPhiEq]; rfl
  have hPhiMem : ∀ γ ∈ Γ, (φ γ).1 ∈ FrameworkConditions D₁ := fun γ m => (hPhiMemIff _).1 (hPhiEq γ ▸ (w.grp γ m).1)
  have hCocycle : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.idx5 (domainActionMatrix D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.idx5 ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := hValBounds _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (hPhiMem γ m)).1) x n
    rwa [hPhiEq] at this
  have hK6 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ hPhiInj).symm.toMonoidHom
  obtain ⟨u, u1, hLeMul, hMonodromyZero⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ IsTrivialOn D₁ (l a) ∩ IsTrivialOn D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, b1, b2, first_index_card_le_two_pow_T⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (hPhiMemIff h).1 b1, (inj _ _).1 ((mv _ _).symm.trans b2), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h b1 b2 i => by
      obtain ⟨a, c1, α, c2, hDenProp, hDenEq⟩ := w.den _ ((hPhiMemIff h).2 b1) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h b1
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((hPhiMemIff α).1 c2), e2 _ k hK6 fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := hDenEq (g *ᵥ v)
      rw [← map_sub, mv, mv, hAlgSizeBounds, hAlgSizeBounds] at this
      rw [← domainPairMatrix_automorphism_invariant b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((EntrywiseAnalyticAt.P.point2 (b.1.2 _ EntrywiseAnalyticAt.P.base_point_mem_domain)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h b1 b2 a b s0 s1 n0 n1 x m c => by
      have first_index_card_le_two_pow_T := (g1 h b1).1.1
      have n : ∀ i a, W.FormAlgebra D₁ δ h (t₁ i) (l a) → ∀ v, hPolar D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * hPolar D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, hAlgSizeBounds, hAlgSizeBounds, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, domainPairMatrix_automorphism_invariant first_index_card_le_two_pow_T]
        exact hDeltaRight u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.rational_point_approximation_holds _ ((hPhiMemIff h).2 b1) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le hDeltaLeft 2)⟩)
      rw [← hPhiProp x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨hPhiMem γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((hMemIff y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ hPhiInj).surjective γ
      rw [show Γ.equivMapOfInjective φ hPhiInj γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ hPhiInj γ).1 = φ γ.1 from rfl]
      obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := w.eqv γ a
      refine ⟨b1, Φ.injective (by rwa [map_mul, map_mul, hPhiEq]), fun y m => ?_⟩
      have z := hJNeZero y m.1
      have z' := hJNeZero _ ((g1 _ (hPhiMem _ γ.2)).1.2 y m.1)
      rw [ac, first_index_card_le_two_pow_T _ ((fx _ _).2 m), eq_div_of_mul_eq z (hCocycle _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨isHolomorphic_mul_pow ((hTorsionValues _).1 (w.rowSchedule a).1) hSum.1 k, fun y m => (hTransform _ _ y m.1 (hFactorEq a y m.1)).ge.trans ((w.rowSchedule a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (hTorsionValues _).2 (by simpa only [p2] using isHolomorphic_mul_pow u1 hFirstCond.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [hMemIff] at m
    refine ⟨(hTransform _ u x m (by simp only [p2])).trans_le ((hLeMul x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (hLeMul x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← hCocycle γ n x m]
    ring
  · rw [fx] at m
    exact (hTransform _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← hFactorEq a x m.1])).trans_le
      (hMonodromyZero a x m fun z n => o _ ((cl _ _ _).2 n))

end PureShimura2.ModularFunctionBounds.Std
