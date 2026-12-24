/- Reading edition
Shows retractions intertwine p-adic images of rational group elements under complex
embeddings, and combines valuation estimates with scheme class, lifting and arithmetic
inputs to derive height statements.
-/

import P.PureShimura.T.TorusScalingAndHeightAssembly
import P.PureShimura.E.ExponentialOrbitDescriptions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.HeightsFromUniform
open Matrix Finset LevelBoundAlgebraic LiftedCellExistence ModularImageIndex PureShimura2.L NumberField
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)
open W (reindexRat)
section
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) {A : FiniteGrowthAlgebra D₁.n}
theorem retract_map_padic_intertwine {A₀ : SquareMatrix D.n ℂ} (h : b.J' * hMem8 A.1 = A₀ * b.J') {l : pairConsistencyIndicator} (v : Place2 l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (shiftedCoordEval l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, complexMatrix_map_ringEquiv3]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem embed_inv_eq_inv_embed {k : GL (Fin D.n) ℂ} (h : b.Upper A k.1) : b.J' * hMem8 A⁻¹.1 = k⁻¹.1 * b.J' :=
  swapLabel (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem map_sub_one4 {n : ℕ} (A : SquareMatrix n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem isLinearApproach_reindex_of_bounded (pl : BoundedSplitPrimeForPairs) {k : GL (Fin D.n) ℂ} (h : b.Upper A k.1) {l : pairConsistencyIndicator} (v : Place2 l) {r R : ℝ} (realZero : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, RationalPeriodMap v.toVal r ((k.1 - 1).map σ) ∧ RationalPeriodMap v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (hSizeBound8 : 1 ≤ R) : Control (padicVal l) R (shiftedCoordEval l A) :=
  isLinearApproach_mono2 ⟨composeLeft b pl v realZero fun σ => ⟨_, retract_map_padic_intertwine b h.2 v σ, map_sub_one4 _ σ ▸ (a σ).1⟩,
    composeLeft b pl v realZero fun σ => ⟨_, retract_map_padic_intertwine b (embed_inv_eq_inv_embed b h) v σ, map_sub_one4 _ σ ▸ (a σ).2⟩⟩ (max_le e hSizeBound8)
theorem mem_Q_and_fixes_base_point (arithmetic_group_properties_hold : arithmeticGroupFacts) (e : ε ∈ lieCenter D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.Upper A k.1) {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ}
    (a : D.IsAdmissibleExtension 𝔱 x) (f : ∀ s ∈ degreeBlock 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ reindexRat A.1 (reindexRat (height_mul2 ℚ b.ι) x) = reindexRat (height_mul2 ℚ b.ι) x := by
  have : reindexRat A.1 (reindexRat (height_mul2 ℚ b.ι) x) = reindexRat (height_mul2 ℚ b.ι) x := by
    change realMatrix _ *ᵥ realMatrix _ *ᵥ _ = realMatrix _ *ᵥ _
    rw [mulVec_mulVec, ← ratMatrixToReal_mul]
    refine LinearGroup.DomainOrbitGeometry.eq_on_realSpan_of_eq_rat (fun s m => ?_) x a.2.2
    have := rat_eq_of_retract_eq b (A := A.1 * height_mul2 ℚ b.ι * replicateCol Unit s) (B := height_mul2 ℚ b.ι * replicateCol Unit s) (by
      rw [complexMatrix_mul, complexMatrix_mul, complexMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, retract_mul_embedding_eq_idem,
        ← mem_centralizer_iff8.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [realMatrix_mulVec_cast, realMatrix_mulVec_cast]
    exact congrArg countable_algebraicClosure_rat (funext fun i => congrFun₂ this i ())
  exact ⟨((arithmetic_group_properties_hold D₁).1 A h.1).2.2 ⟨_, b.quarterMin.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.quarterMin.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem commute_ad_of_fixes {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : Vec2 n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : harm L k.1 := g.1.1
  rw [this a, h]
theorem ad_comp_eq_map {n : ℕ} {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec2 n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem map_mulVec_comp8 {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : SquareMatrix n R) (x : Vec2 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem valuation_natCast2 {l : pairConsistencyIndicator} (v : Place2 l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem div_le_inv_mul {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have hyPos : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ hyPos, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem heightsStatement_of_uniform (cls : SchemeClassFromZeroBound) (ex : ResiduePowerLifting) (arithmetic_group_properties_hold : arithmeticGroupFacts) (pl : BoundedSplitPrimeForPairs) : heightsStatementFromUniform := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.quarterMin.2.1
  have hFa := s.proj2.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b hFa).2.1
  have cm := CayleyChart.specialPoint_sup s.mem_roots_map_of_eval_eq_zero.1.pt.2.2 s.fl.1
  obtain ⟨_, hFlAux, hFlDep⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨torFirst, hh⟩ := tor pl s.mem_roots_map_of_eval_eq_zero.1 qq q0 τ.htPos2.mem.1 τ.htPos2.ty.isBounded_iff2.1
  obtain ⟨torSecond, hx⟩ := tor pl s.mem_roots_map_of_eval_eq_zero.1 qq q0 τ.htPos2.mem.2.1 τ.htPos2.ty.isBounded_iff2.2.1
  obtain ⟨u1, hUnitLeMul, hUnitDiff, u4⟩ := s.un
  obtain ⟨hWidthBound, -, hGeodesicDist, -, ternaryWeights, hScaleLe, hAddBound, -⟩ := s.proj2.1.ww
  have u0 := left_ne_zero_of_mul_eq_one hUnitLeMul
  obtain ⟨co, f1, ⟨k₁, g1, e1, hCoFirst⟩, hCoBound, n1⟩ := hh _ u0
  obtain ⟨δ, hDeltaSpec⟩ := ex k₁ g1 (e1 ▸ hCoBound.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) hUnitLeMul)
  obtain ⟨w, hWSpec⟩ := ex _ hWidthBound fun x y => have := s.fl.1.1; CayleyChart.hPartitionFixed fun σ a =>
    congrFun₂ (hAddBound σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, hqPrime, -, hPrimeAux, -⟩ := s.hy
  have hQPos : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos hqPrime.pos _)) 3
  obtain ⟨π, m, hProjBase, m0, hm, -, hPiAux, hPiRest⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.1
      have := s.mem_roots_map_of_eval_eq_zero.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.mem_roots_map_of_eval_eq_zero.2.2.trans (by omega))) hF)) hQPos fun l zero_add_shift_eq_mixed_add_zero h =>
    (τ.pl l zero_add_shift_eq_mixed_add_zero).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : pairConsistencyIndicator, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : pairConsistencyIndicator) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (one_le_prime l).le
  have hNuOff : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).IsProductDecomp ρ ∧ IsRelated2 (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (hPiRest l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have hNuBounds : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).IsProductDecomp ρ ∧ IsRelated2 (s.L ⊔ i.F) σ ρ
    · have := hPiRest l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (hPiRest l σ 0 (Or.inr ⟨rfl, h⟩)).2, (hNuOff l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have hPiNeZero : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (hNuBounds ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have hRatioNeZero : π / star π ≠ 0 := div_ne_zero hPiNeZero (star_ne_zero.2 hPiNeZero)
  obtain ⟨branchWitness, f2, ⟨k₂, g2, e2, hGammaRel⟩, hTwoPowBound, -⟩ := hx _ hRatioNeZero
  obtain ⟨t, hTSpec⟩ := ex k₂ g2 (e2 ▸ hTwoPowBound.2 _ s.fl.1 s.fl.2.1 (div_mem hProjBase (cm.2.2 starRingAut π hProjBase).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 hPiNeZero), div_self hPiNeZero]))
  have hRootUnityBound : ∀ (l : pairConsistencyIndicator) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      RationalPeriodMap (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((torSecond ζ - 1).map σ) ∧ RationalPeriodMap (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((torSecond ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z realZero h => ⟨(hx ζ z).2.2.2.2 _ σ r realZero h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r realZero fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have hNuScale : ∀ (l : pairConsistencyIndicator) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    val_zpow_sub_one_le_pow _ (one_le_mul_of_one_le_of_one_le (one_le_inv_valuation_natCast _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact div_le_inv_mul (mp l) (one_pos.trans_le a1) (hNuBounds l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact div_le_inv_mul (mp l) (one_pos.trans_le a1) (hNuBounds l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : pairConsistencyIndicator) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have b1 := one_le_inv_valuation_natCast (τ.v l).toVal pl q0
    have b2 := one_le_inv_valuation_natCast (τ.v l).toVal pl m0
    have hKeyBound6 := one_le_mul_of_one_le_of_one_le b1 b2
    rw [norm_pow, ← inv_pow, ← valuation_natCast2 (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKeyBound6 (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKeyBound6) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) b2).trans_eq (by ring)
  have hConjBound : ∀ (A : FiniteGrowthAlgebra D₁.n) (k : GL (Fin D.n) ℂ), b.Upper A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), RationalPeriodMap v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      RationalPeriodMap v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → Transfer4.Lower2 (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((arithmetic_group_properties_hold D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have b1 := one_le_inv_valuation_natCast (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← valuation_natCast2 (τ.v l)]
      exact isLinearApproach_reindex_of_bounded b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ b1 (by omega)) (one_le_pow₀ b1)
  have hCommuteT : ∀ (A : FiniteGrowthAlgebra D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.Upper A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => rat_eq_of_retract_eq b (by
      rw [complexMatrix_mul, complexMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, hTSpec.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, hTSpec.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, commute_of_weight_scalar τ.htPos2.ty.isBounded_iff2.2.1 branchWitness (commute_ad_of_fixes g f)])
  have hTorsionApp := mem_Q_and_fixes_base_point b arithmetic_group_properties_hold hFa g1 hDeltaSpec s.mem_roots_map_of_eval_eq_zero.1.pt.1 (e1 ▸ f1)
  have hTorsionGeod := mem_Q_and_fixes_base_point b arithmetic_group_properties_hold hFa hWidthBound hWSpec s.mem_roots_map_of_eval_eq_zero.1.pt.1 fun a m => (hGeodesicDist a m).1
  refine ⟨δ, w, t, _, m, ?_, hWSpec, hDeltaSpec, e1 ▸ co, m0, hm.trans ((pow_le_pow_mul3 (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(mem_Q_and_fixes_base_point b arithmetic_group_properties_hold hFa g2 hTSpec s.mem_roots_map_of_eval_eq_zero.1.pt.1 (e2 ▸ f2)).1, mem_centralizer_iff8.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) hDeltaSpec.2
    simp only [Units.val_one, complexMatrix_one, Matrix.mul_one, Matrix.mul_assoc, b.conj_mul_eq2.1, ← mem_centralizer_iff8.1 g1.2 _ hFa] at k
    refine τ.htPos2.ty.mem.2.2.2.2.1 (eq_zero_of_ad_eq_zero D.mem ?_)
    rw [← τ.htPos2.ty.mem.1, ← s.proj2.1.fa.2.1, ← mulVec_mulVec, τ.htPos2.ty.mem.1, ad_center_mulVec4 hFa]
    refine ext_of_weightSpaces τ.htPos2.ty.isBounded_iff2.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, mem_wt_iff2.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun hContra => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 hContra) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine add_le_pow_succ3 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact pow_le_pow_mul3 (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => valuation_conj_le_inv_of_isIntegral v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact hUnitDiff.mul (isIntegral_natCast k))
    have hValBound : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : SquareMatrix D.n ℂ), IsIntegralWithDenom q A → RationalPeriodMap v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [map_sub_one4, sub_eq_add_neg]
      exact mono46 ((bounded_map_of_denominator v pl q0 σ (of_dvd7 h qq)).add (neg4 (mono46 entryBound_one (one_le_inv_valuation_natCast v pl q0))))
        (le_self_pow₀ (one_le_inv_valuation_natCast v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨hTorsionApp.1, hConjBound _ _ hDeltaSpec fun v σ => ?_, hTorsionApp.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have hInvLe : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right hUnitLeMul]; exact ub v (starRingAut.trans σ)
      rw [e1, hCoFirst, pow_succ]
      exact ⟨n1 v σ _ p fun k => val_zpow_sub_one_le_pow v (one_le_inv_valuation_natCast v pl q0) (ub v σ) hInvLe, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        val_zpow_sub_one_le_pow v (one_le_inv_valuation_natCast v pl q0) (map_inv₀ σ s.u ▸ hInvLe) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨hTorsionGeod.1, hConjBound _ _ hWSpec fun v σ => ⟨hValBound v σ _ ternaryWeights, hValBound v σ _ hScaleLe⟩, hTorsionGeod.2⟩
  · rintro _ (rfl | rfl)
    exacts [hCommuteT _ _ g1 hDeltaSpec (e1 ▸ f1 _ τ.htPos2.mem.2.1), hCommuteT _ _ hWidthBound hWSpec (hGeodesicDist _ τ.htPos2.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → Control (padicVal l) R (shiftedCoordEval l t) := fun r R realZero h k =>
    isLinearApproach_reindex_of_bounded b pl hTSpec (τ.v l) (mul_nonneg realZero (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ hGammaRel ▸ hRootUnityBound l σ _ r hRatioNeZero realZero (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => hNuScale l σ 1 le_rfl (hNuOff l σ fun k => h k.1)
      (hNuOff l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun zero_add_shift_eq_mixed_add_zero => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => hNuScale l σ _ (lp l _) (hNuBounds l σ).2 (hNuBounds l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d hdSpec => ?_⟩⟩
  · have hNuPos := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have b1 : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ hNuPos.le (by
      rw [valuation_natCast2, norm2 l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (one_le_prime l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (hPrimeAux.trans qq))).ne')) three_ne_zero
    have b2 : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ hPiAux)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 hQPos.ne'))] at this
      refine this.trans ?_
      rw [valuation_natCast2, valuation_natCast2, norm2 l q0, norm2 l hQPos, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (one_le_prime l).le ((l.2.pow_dvd_iff_le_factorization hQPos.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 hqPrime).1 h]; exact dvd_mul_left _ _
    have hKeyBound6 : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).add7 (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((b2 σ').trans_lt b1).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 hPiNeZero), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).add7 _ _).trans
        (max_le (b2 σ) (((τ.v l).ν.map_neg _).trans_le (b2 σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => val_zpow_sub_one_le _ b1.le (by rw [map_div₀]; exact hKeyBound6 σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact hKeyBound6 (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (padicGLToComplex (τ.v l) (d.t₀⁻¹ * shiftedCoordEval l t)).1 = (torSecond ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have hConjMap : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (padicGLToComplex (τ.v l) (shiftedCoordEval l t)).1 = k₂.1.map σ * b.J'.map σ := retract_map_padic_intertwine b hTSpec.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).IsProductDecomp ρ ∧ IsRelated2 i.F σ ρ
    · obtain ⟨ρ, hRhoMem12, hAgree10⟩ := h
      have hPowNeZero : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, hK3Eq, hK3Spec⟩, -⟩ := hx _ hPowNeZero
      have ten_pow_eight_le_T : b.J' * (padicGLToComplex (τ.v l) d.t₀).1 = k₃.1 * b.J' := ext_of_mulVec_single2 fun j => by
        have := addHom_ext_of_weightSpaces d.ty.1.isBounded_iff2.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, hK3Eq, cl i _ (mem_wt_iff2.2 (by
              rw [← hdSpec.on.2.2.2, mulVec_mulVec, ← retract_mul_ad_comm b hFa, ← mulVec_mulVec, ad_comp_eq_map, map_mulVec_comp8, mem_wt_iff2.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), map_mulVec_comp8, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero hPowNeZero) hRatioNeZero
      have o := hNuOff l starRingAut fun ⟨_, ρ, hRhoMem12, hAgree10⟩ => by
        obtain ⟨a, ha, a0⟩ := s.mem_roots_map_of_eval_eq_zero.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((hAgree10 a ((le_sup_left : s.L ≤ _) ha)).trans (sp l zero_add_shift_eq_mixed_add_zero ρ hRhoMem12 (fun z hz =>
          (hAgree10 z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := hPiRest l (.refl ℂ) _ (Or.inl ⟨rfl, zero_add_shift_eq_mixed_add_zero, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, valuation_natCast2, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => val_zpow_sub_one_le_pow _ (by simpa using one_le_inv_valuation_natCast _ pl m0) (by
        rw [(τ.v l).iso ρ hRhoMem12, e]; exact div_le_inv_mul (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ hRhoMem12, e, inv_div]; exact div_le_inv_mul (mp l) one_pos (hNuBounds l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => hAgree10 _ (b.rat.2.1 x y), show (padicGLToComplex (τ.v l) d.t₀)⁻¹.1 =
        (padicGLToComplex (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (hRhoMem12 _).symm, ← Matrix.map_mul, swapLabel ten_pow_eight_le_T, Matrix.map_mul, Matrix.mul_assoc, hConjMap,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, hK3Spec, finiteCoords_unique τ.htPos2.ty.isBounded_iff2.2.1 (finiteCoords_mul (hx _ (inv_ne_zero hPowNeZero)).1 branchWitness) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [commute_of_weight_scalar d.ty.1.isBounded_iff2.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine ext_of_mulVec_single2 fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (mem_wt_iff2.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← ad_center_mulVec4 d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have ten_pow_eight_le_T : b.J'.map σ * (padicGLToComplex (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (hdSpec.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, hRatioNeZero, by rw [swapLabel ten_pow_eight_le_T, inv_one, Units.val_one, Matrix.one_mul, hConjMap, e2], hNuScale l σ 1 le_rfl
        (hNuOff l σ fun ⟨_, ρ, hRhoMem12, hAgree10⟩ => h ⟨ρ, hRhoMem12, fun z hz => hAgree10 z ((le_sup_right : i.F ≤ _) hz)⟩)
        (hNuOff l (starRingAut.trans σ) fun ⟨_, ρ, hRhoMem12, hAgree10⟩ => h ⟨ρ, hRhoMem12, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (hAgree10 z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have realZero := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine isLinearApproach_mono2 ⟨composeLeft b pl (τ.v l) realZero fun σ => ?_, composeLeft b pl (τ.v l) realZero fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, map_sub_one4 _ ρ ▸ (hRootUnityBound l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, hK4Eq, hK4Spec⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, swapLabel (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← hK4Eq]; rfl)),
      map_sub_one4 _ ρ ▸ hK4Spec ▸ (hRootUnityBound l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end PureShimura2.PadicLevelBounds.HeightsFromUniform
