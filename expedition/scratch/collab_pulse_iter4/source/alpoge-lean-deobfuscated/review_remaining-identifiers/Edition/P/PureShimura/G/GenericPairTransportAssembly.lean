/- Reading edition
Shows conjugating automorphisms transport adjoint maps, Killing and twisted forms and Gram
matrices, constructs equivariant automorphisms fixing involution loci, and assembles these
into the generic pair statement.
-/

import P.PureShimura.S.SuccessiveMinimaSizeSums
import P.PureShimura.C.ContractionFromAdmissibility
import P.PureShimura.H.HolomorphicMatrixEntriesAndChartVolume

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.E
open Matrix Complex PureShimura2.L Metric Finset
open W (isIrreducibleDatum boundedIntegralGeneratorData realSquareMatrix IsReduced2 isLieEmbeddingWithBasepoint IsTrivialOn norm2)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2)
variable {D₁ D : Datum2} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : SquareMatrix D₁.n ℝ} {j : ℕ}
theorem exists_inverse_of_square_rank {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (mulVec_injective_of_rank g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem auxiliary_comparison {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hRPos20 : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self hRPos20⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ hRPos20.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self hRPos20))⟩
theorem eq_zero_of_commuting_kernel (s : isIrreducibleDatum D) {ω : SquareMatrix D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ countable_algebraicClosure_rat v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ countable_algebraicClosure_rat y = 0) =>
    show ω *ᵥ countable_algebraicClosure_rat _ = 0 by
      rw [show countable_algebraicClosure_rat (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (countable_algebraicClosure_rat x) *ᵥ countable_algebraicClosure_rat y from funext fun i => by simp [countable_algebraicClosure_rat, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ countable_algebraicClosure_rat (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show countable_algebraicClosure_rat (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [countable_algebraicClosure_rat, o], mulVec_single_one] at k
  exact congrFun k a
theorem sigma_equivariant (gp : QuadraticFieldExtensionBound) (hI : IsAdmissible14 D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ IsTrivialOn D₁ t) :
    ∃ h, isLieEmbeddingWithBasepoint D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ IsTrivialOn D₁ t, h *ᵥ x ∈ IsTrivialOn D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : isLieEmbeddingWithBasepoint D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem ad_conj_eq (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem transport_gram_eq (Q : SquareMatrix D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem killing_conj_eq : gᵀ * killingMatrix2 D.L ℝ * g = killingMatrix2 D₁.L ℝ := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← bilinear_mulVec_eq_gram, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_conj_eq a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem twisted_conj_eq (x) : gᵀ * D.twistedKillingForm (g *ᵥ x) * g = D₁.twistedKillingForm x := by
  rw [Datum2.twistedKillingForm, Datum2.twistedKillingForm, ← killing_conj_eq a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem scaleFilter (s : isIrreducibleDatum D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D))
    {S : Set (SquareMatrix D.n ℤ)} (hS : (Submodule.span ℚ (Transfer4.queryKey '' S) : Set (SquareMatrix D.n ℚ)) = boundedIntegralGeneratorData D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, hPolar D y (ω.map Int.cast *ᵥ v) ≤ H * hPolar D y v) (k : ∀ v w, (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w) ^ 2 ≤ hPolar D y v * hPolar D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, quadFormAtInt (D.twistedKillingForm y) (Bᵀ l) < 1 ∧ ∀ w, quadFormAtInt (D.twistedKillingForm y) w ≤ H * quadFormAtInt (D.twistedKillingForm y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * killingMatrix2 D₁.L ℝ * B' = 0 ∧ (∃ A : SquareMatrix (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = countable_algebraicClosure_rat (matrixCentralizer (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← killing_conj_eq a i i', transport_gram_eq i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (domainPair_nonneg D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (killingMatrix2 D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show countable_algebraicClosure_rat (matrixCentralizer (Bᵀ l)) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer (Bᵀ l')) = (Bᵀ l ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [countable_algebraicClosure_rat, matrixCentralizer, dotProduct, mulVec, killingMatrix2]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (Transfer4.queryKey '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [quadFormAtInt, castVec_mulVec]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, Transfer4.queryKey] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := eq_zero_of_commuting_kernel s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ad_conj_eq a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := matrixCentralizer (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (mulVec_injective_of_rank _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem auxNode : genericPairAssembly := fun tr hGen gp nu localCharts_of_scaled_bounds hSizeCost hCentered matrixCentralizer D₁ t P hAeval tt ty hW P0 PP pc => by
  have hI : IsAdmissible14 D₁ t D₁.y₀ := ⟨hAeval, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, localCharts_of_scaled_bounds⟩ := localCharts_of_scaled_bounds D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := localCharts_of_scaled_bounds D₁ le_rfl t _ hI
  obtain ⟨r, s, hBase, hRPos20, r1, s0, hBaseCase7, hSProp⟩ := hCentered D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, hEtaLe, hEtaLeOne, hBaseCase7⟩ : ∃ η ≤ hBase, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min hBaseCase7 one_pos⟩
  obtain ⟨c₃, matrixCentralizer⟩ := matrixCentralizer D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => exists_contraction_or_minimum_bound hSizeCost n s0 hBaseCase7 hEtaLeOne T1
  choose m hm using fun n => minimaSum_le_pow_of_lower_bound hSizeCost n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos hBaseCase7))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f hDBound hRankData w dt hTraceCong hf b x hBound hExceptionRate => ?_⟩
  rw [hRankData.2.1] at ha hc
  obtain ⟨-, S, hS, hSBound⟩ := matrixCentralizer D X hRankData.2.1.ge hDBound dt
  have hTwoLeXAddTwo : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have hOneLeMul := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have hTrFirst := (tr D₁ D g hRankData).1.1
  have pd := fun y (u : y ∈ IsTrivialOn D₁ t) => twistedForm_posDef D (hTrFirst u.1)
  let α := fun y => weightedMinimaSum s (K D.n * (X + 2) ^ c₃) (D.twistedKillingForm (g *ᵥ y))
  have hAlphaGe : ∀ y ∈ IsTrivialOn D₁ t, 1 ≤ α y := fun y u => one_le_sizeSum hSizeCost (pd y u) hOneLeMul
  have hKillingPSD : ∀ x ∈ D.X, ∀ y ∈ D.X, domainSeparation D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.twistedKillingForm y - D.twistedKillingForm x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((twistedForm_posDef D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (twistedForm_posDef D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D hRankData.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (domainPair_nonneg D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have hDerivBound : ∀ D' g, isLieEmbeddingWithBasepoint D₁ D' g → ∀ a ∈ ball 0 1, domainSeparation D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ domainSeparation D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g hRankData a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [domainSeparation, domainSeparation, ← mulVec_sub, ← mulVec_sub, (tr _ _ g hRankData).2.1, (tr _ _ g hRankData).2.1, ← ch.jet_block_map_eq_top.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.IsHolomorphicAtIdentity f → (∀ y ∈ IsTrivialOn D₁ t, norm2 D₁ k f y ≤ 1) → 0 < norm2 D₁ k f x → ∃ y ∈ IsTrivialOn D₁ t, IsReduced2 D ((X + 2) ^ c) (g *ᵥ y) ∧
      norm2 D₁ k f x / α x ^ (C * (k + 1)) ≤ norm2 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ norm2 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine exists_target_of_doubling_steps (Φ := fun y => norm2 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (hAlphaGe y u))).trans
      (b y u)) (fun y u hYV => ?_) hBound (div_pos p (pow_pos (one_pos.trans_le (hAlphaGe x hBound)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, hLimit, hUnit, rfl, hBlock, hRest⟩ := sigma_equivariant gp hI pc u
    have hRelated : isLieEmbeddingWithBasepoint D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 hUnit)).trans hRankData.1, hRankData.2.1, fun x => by
      rw [Matrix.mul_assoc, hLimit.2.2.1, ← Matrix.mul_assoc, hRankData.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ hTrFirst u.1⟩
    obtain ⟨g', i, i'⟩ := exists_inverse_of_square_rank hRankData.2.1 hRelated.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := hUnit.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← hBlock, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => hRest _ (ch.pt a v).1
    have hWeighted : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), hRelation3 (D₁.twistedKillingForm x) (g' * B) = hRelation3 (D.twistedKillingForm (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [hRelation3, ← twisted_conj_eq hRelated i i', transport_gram_eq i, mulVec_mulVec, hRelation3]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => hYV ⟨hTrFirst u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le hTwoLeXAddTwo a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (domainPair_nonneg D (hTrFirst u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := scaleFilter (j := j) (B := B) hRelated i i' hDBound P0 pc w' hS (hTrFirst u.1) (fun ω o => hSBound ω o _ (hTrFirst u.1))
        (fun v w => ((nu D hRankData.2.1.ge _ (hTrFirst u.1) _ (hTrFirst u.1)).2.2.2.2.2.2.2 v w).2) r l
      hSProp ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (hAlphaGe y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := hKillingPSD _ (hTrFirst u.1) _ (hTrFirst u.1) (by simp [domainSeparation, hPolar])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [hRPos20.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos hBaseCase7 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have hDiffOn : ∀ F, D₁.IsHolomorphicAtIdentity F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, hLowerBound37, hUpperBound29⟩ := ((hGen D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h hLimit).2.2.2.1 F).1 o)
      exact (hLowerBound37.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (hUpperBound29 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have hGenProp := fun x v => ((hGen D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => normalized_norm_eq D₁ k f x _ (hGenProp x v) (norm_pos_iff.2 (hGenProp _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := auxiliary_comparison (((hDiffOn f hf).fun_mul ((hDiffOn _ (isHolomorphic_matrixPointMap D₁ (tensor2 D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(blockMinGram D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) hRPos20 r1
    obtain ⟨p, l'⟩ := exponent_arith_bound (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := hDerivBound D _ hRelated _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), hKillingPSD _ (hTrFirst (fx _ (ms p ζ e)).1) _ (hTrFirst u.1) (by simpa only [mulVec_mulVec] using o.1),
          hKillingPSD _ (hTrFirst u.1) _ (hTrFirst (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [hWeighted] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (posDef_congr_of_rank (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show rho2 D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (hGenProp _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.jet_block_map_eq_top.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨hLowerBound37, -, hUpperBound29, -⟩ := nu D₁ le_rfl _ v _ u.1
        have hInvPowLe := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (hUpperBound29.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (domainPair_nonneg D₁ u.1 _)) ((add_le_add le_rfl
            (hDerivBound _ h hLimit _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) hLowerBound37.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) hInvPowLe k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ norm2 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((hGen D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [norm2])
      (by simp [norm2])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have hZNonneg := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (hAlphaGe x hBound)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (hAlphaGe y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (hAlphaGe x hBound))
      (hm D.n _ Z (X + Z + 2) _ (pd x hBound) hOneLeMul (by linarith) hZNonneg (by linarith) hExceptionRate.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end PureShimura2.SubdataAndModularForms.E
