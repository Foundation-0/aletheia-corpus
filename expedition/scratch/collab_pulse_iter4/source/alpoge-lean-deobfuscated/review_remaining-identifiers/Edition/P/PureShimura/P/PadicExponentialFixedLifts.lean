/- Reading edition
Proves ultrametric norm and near-identity product estimates, and shows small fixed vectors
give p-adic matrix exponentials that are invertible symmetries commuting with a given
torsion element.
-/

import P.PureShimura.P.PadicMatrixExponentialAndCosetCounts
import P.PureShimura.R.RingHomMapsOfWeightSpaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.PadicFixedPointExponentials
open Matrix IsUltrametricDist PureShimura2.E.TorsionApproximation PureShimura2.L

theorem exists_linearMap_inner_inverse {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] (f : E →ₗ[K] F) :
    ∃ g : F →ₗ[K] E, ∀ x, f (g (f x)) = f x := by
  obtain ⟨a, ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  exact ⟨a ∘ₗ b, fun x => congrArg Subtype.val ((LinearMap.congr_fun ha _).trans (LinearMap.congr_fun hb (f.rangeRestrict x)))⟩
theorem auxiliary_bound_of_function_estimate {K E F G : Type} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] [NormedAddCommGroup G] [NormedSpace K G] [FiniteDimensional K F] [FiniteDimensional K G]
    (Φ : E →ₗ[K] F) (Λ : F →ₗ[K] G) (h : ∀ D, Λ D = 0 → ∃ e, Φ e = D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D, ∃ e, ‖e‖ ≤ C * ‖D‖ ∧ ‖D - Φ e‖ ≤ C * ‖Λ D‖ := by
  obtain ⟨P, p⟩ := exists_linearMap_inner_inverse Λ
  obtain ⟨Q, q⟩ := exists_linearMap_inner_inverse Φ
  obtain ⟨a, a0, ha⟩ := (Q ∘ₗ (.id - P ∘ₗ Λ)).toContinuousLinearMap.bound
  obtain ⟨b, hbPos, hb⟩ := P.toContinuousLinearMap.bound
  refine ⟨1 + a + b, by linarith, fun D => ⟨Q (D - P (Λ D)), (ha D).trans (by gcongr; linarith), ?_⟩⟩
  obtain ⟨e, k⟩ := h (D - P (Λ D)) (by rw [map_sub, p, sub_self])
  rw [← k, q, k, sub_sub_cancel]
  exact (hb _).trans (by gcongr; linarith)
theorem norm_add_le_of_ultrametric {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ} (p : ‖a‖ ≤ r) (q : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (norm_add_le_max a b).trans (max_le p q)
theorem degree_blockSum_ge {𝔸 : Type} [NormedRing 𝔸] [IsUltrametricDist 𝔸] {A B a b : 𝔸} {ε η : ℝ} (l : ε ≤ η) (s : η * η ≤ ε) (p : ‖A - 1 - a‖ ≤ ε)
    (q : ‖B - 1 - b‖ ≤ ε) (p' : ‖a‖ ≤ η) (q' : ‖b‖ ≤ η) : ‖A * B - 1 - (a + b)‖ ≤ ε := by
  rw [show A * B - 1 - (a + b) = A - 1 - a + (B - 1 - b) + (A - 1 - a + a) * (B - 1 - b + b) by noncomm_ring]
  exact norm_add_le_of_ultrametric (norm_add_le_of_ultrametric p q) ((norm_mul_le _ _).trans ((mul_le_mul (norm_add_le_of_ultrametric (p.trans l) p') (norm_add_le_of_ultrametric (q.trans l) q') (norm_nonneg _)
    ((norm_nonneg _).trans p')).trans s))

variable {l : ℕ} [Fact l.Prime] {n : ℕ} {L : LieLattice2 n} {T : SquareMatrix n ℚ_[l]}
theorem exists_bounded_fixed_lift_mod (N : centralizerSet n ℚ_[l]) (s : ∀ x ∈ N, T *ᵥ x ∈ N) (h : ∃ a, T *ᵥ a - a ∉ N) : ∃ (d : ℕ) (β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] Vec2 n ℚ_[l]),
    d < Module.finrank ℚ_[l] (Vec2 n ℚ_[l] ⧸ N) ∧ (∀ t, T *ᵥ β t = β t ∧ ‖β t‖ ≤ primeNorm2 l ^ 2 * ‖t‖) ∧ ∀ y, T *ᵥ y = y → ∃ t, y - β t ∈ N := by
  obtain ⟨W, w⟩ : ∃ W : centralizerSet n ℚ_[l], ∀ y, y ∈ W ↔ T *ᵥ y = y := ⟨LinearMap.eqLocus T.mulVecLin .id, fun _ => Iff.rfl⟩
  obtain ⟨a, ha⟩ := (N.mkQ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have e := (Module.finBasis ℚ_[l] (LinearMap.range (N.mkQ ∘ₗ W.subtype))).equivFun
  obtain ⟨C, -, c⟩ := (W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap).toContinuousLinearMap.bound
  obtain ⟨k, hk⟩ := (eventually_norm_pow_mul_lt (l := l) C (pow_pos (hrZeroCond (l := l)) 2)).exists
  refine ⟨_, (l : ℚ_[l]) ^ k • W.subtype ∘ₗ a ∘ₗ e.symm.toLinearMap, Submodule.finrank_lt fun t => ?_,
    fun t => ⟨(w _).1 (W.smul_mem _ (Subtype.prop _)), ?_⟩,
    fun y p => ⟨((l : ℚ_[l]) ^ k)⁻¹ • e ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩), ?_⟩⟩
  · obtain ⟨x, h⟩ := h
    obtain ⟨y, p⟩ := t.ge (Submodule.mem_top (x := N.mkQ x))
    replace p : y.1 - x ∈ N := (Submodule.Quotient.eq N).1 p
    exact h (by simpa [mulVec_sub, (w _).1 y.2] using sub_mem p (s _ p))
  · rw [LinearMap.smul_apply, norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (c t) (by positivity)).trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · rw [map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ relativeMass), one_smul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (Submodule.Quotient.eq N).1 (congrArg Subtype.val (LinearMap.congr_fun ha
      ((N.mkQ ∘ₗ W.subtype).rangeRestrict ⟨y, (w y).2 p⟩))).symm
theorem matrix_exp_of_small_fixed (hT : harm L T) {y : Vec2 n ℚ_[l]} (h : ‖y‖ ≤ primeNorm2 l ^ 2) (f : T *ᵥ y = y) : hHeightAux4 L (matrixExp (ad L _ y)) ∧
    (matrixExp (ad L _ y))⁻¹ = matrixExp (-ad L _ y) ∧ matrixExp (ad L _ y) * matrixExp (-ad L _ y) = 1 ∧ Commute (matrixExp (ad L _ y)) T :=
  have k := (norm_ad_le2 L y).trans h
  have a := matrixExp_integral_and_inv L k fun x => (ad_bracket_eq_commutator y x).symm
  ⟨a.1, a.2, matrixExp_mul_neg k, matrixExp_commute k ((hT y).trans (by rw [f])).symm⟩

theorem proof_of_main_statement : CentralizerCosetCountBound := by
  classical
  intro n L l _ 𝔥 T ⟨J, hJWitness⟩ hT _ hh ha
  obtain ⟨d, β, hd, hBetaProperties, hSupplement⟩ := exists_bounded_fixed_lift_mod _ (mulVec_mem_normalizer L hT hh) ha
  obtain ⟨K, K1, A⟩ := auxiliary_bound_of_function_estimate (adLinear L ℚ_[l] ∘ₗ β.coprod (lieNormalizer L 𝔥 ⊓ LinearMap.eqLocus T.mulVecLin .id).subtype)
    (LinearMap.prod (LinearMap.pi fun i => LinearMap.mulRight ℚ_[l] (ad L _ (Pi.single i 1)) - LinearMap.mulLeft ℚ_[l] (ad L _ (Pi.single i 1)) -
      adLinear L _ ∘ₗ applyVecLinear (Pi.single i 1)) (LinearMap.mulRight ℚ_[l] T - LinearMap.mulLeft ℚ_[l] T)) fun D z => by
    obtain ⟨y, e⟩ := exists_ad_of_derivation hJWitness (δ := D) (PadicLevelBounds.CellAssignment.ratio_scalar_descends _ (by simp [ad_zero]) (fun x y p q => by
      rw [mulVec_add, ad_add, ad_add, p, q]; noncomm_ring) fun i t => by
        rw [mulVec_smul, ad_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (sub_eq_zero.1 (congrFun (congrArg Prod.fst z) i)).symm)
    subst e
    have f : T *ᵥ y = y := ad_injective hJWitness (hT.1.mul_right_cancel ((hT.2 y).symm.trans (sub_eq_zero.1 (congrArg Prod.snd z)).symm))
    obtain ⟨t, m⟩ := hSupplement y f
    exact ⟨(t, ⟨_, m, show T *ᵥ _ = _ by rw [mulVec_sub, f, (hBetaProperties t).1]; rfl⟩), congrArg (ad L _) (add_sub_cancel _ _)⟩
  have p0 := primeNorm_pos (l := l)
  have p1 := (primeNorm_lt_one (l := l)).le
  obtain ⟨δ₀, d0, d1⟩ : ∃ δ₀, 0 < δ₀ ∧ K * (K * δ₀) = primeNorm2 l ^ 2 * primeNorm2 l := ⟨primeNorm2 l ^ 2 * primeNorm2 l / K / K, by positivity, by field_simp⟩
  have p2 : primeNorm2 l ^ 2 ≤ 1 := pow_le_one₀ p0.le p1
  have d2 : K * δ₀ ≤ primeNorm2 l ^ 2 := (le_mul_of_one_le_left (by positivity) K1).trans (d1.trans_le (mul_le_of_le_one_right (by positivity) p1))
  have hBetaNormLe {t} (h : ‖t‖ ≤ 1) : ‖β t‖ ≤ primeNorm2 l ^ 2 := (hBetaProperties t).2.trans (mul_le_of_le_one_right (by positivity) h)
  have column_transfer_from_rank_embeddings {t t' τ} (hTauLeOne5 : τ ≤ 1) (h : ‖t‖ ≤ τ) (h' : ‖t'‖ ≤ τ) : ‖ad L _ (β (t - t'))‖ ≤ ‖t - t'‖ ∧
      ‖matrixExp (-ad L _ (β t')) * matrixExp (ad L _ (β t)) - 1 - ad L _ (β (t - t'))‖ ≤ τ * ‖t - t'‖ := by
    have k := (norm_ad_le2 L _).trans ((hBetaProperties (t - t')).2.trans (mul_le_of_le_one_left (norm_nonneg _) p2))
    have := matrixExp_neg_mul_sub_le (mul_le_of_le_one_right (by positivity) hTauLeOne5) ((norm_ad_le2 L _).trans ((hBetaProperties t').2.trans (by gcongr)))
      ((norm_ad_le2 L _).trans ((hBetaProperties t).2.trans (by gcongr)))
    rw [← ad_sub, ← map_sub, inv_pow, inv_mul_cancel_left₀ (by positivity)] at this
    exact ⟨k, this.trans (mul_le_mul_of_nonneg_left k ((norm_nonneg _).trans h))⟩
  have I (g) (g1 : harm L g) (g2 : Commute g T) (hComp10 : ‖g - 1‖ ≤ δ₀) (m : ℕ) : ∃ t z h, ‖t‖ ≤ K * δ₀ ∧ harm L z ∧ Commute z T ∧
      ‖z - 1‖ ≤ primeNorm2 l ^ m * δ₀ ∧ ‖h‖ ≤ 1 ∧ (∀ a ∈ 𝔥, h *ᵥ a ∈ 𝔥) ∧ g = matrixExp (ad L _ (β t)) * z * h := by
    induction m with
    | zero => exact ⟨0, g, 1, by rw [norm_zero]; positivity, g1, g2, by simpa using hComp10, norm_one_le_one, by simp, by simp [ad_zero, matrixExp_zero]⟩
    | succ m ih =>
      obtain ⟨t, z, h, t1, htCondition, hzCondition, hNormBound37, h1, h2, e⟩ := ih
      rw [pow_succ', mul_assoc]
      have δ0 : 0 < primeNorm2 l ^ m * δ₀ := by positivity
      have hScaledDeltaLe2 : K * (primeNorm2 l ^ m * δ₀) ≤ K * δ₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left d0.le (pow_le_one₀ p0.le p1)) (by positivity)
      generalize primeNorm2 l ^ m * δ₀ = δ at *
      obtain ⟨⟨s, w, hsCondition, hwCondition⟩, a1, a2⟩ := A (z - 1)
      obtain ⟨s1, hwNormLe : ‖w‖ ≤ _⟩ := norm_prod_le_iff.1 (a1.trans (mul_le_mul_of_nonneg_left hNormBound37 (by positivity)))
      have n1 : K * δ₀ * (K * δ) ≤ primeNorm2 l ^ 2 * (primeNorm2 l * δ) := le_of_eq (by linear_combination δ * d1)
      have hNormReduced := n1.trans (mul_le_of_le_one_left (by positivity) p2)
      have hDeltaProductLe : K * δ * (K * δ) ≤ K * δ₀ * (K * δ) := by gcongr
      have hScaledDeltaLe : primeNorm2 l * δ ≤ K * δ := by gcongr; exact p1.trans K1
      have t2 := norm_add_le_of_ultrametric t1 (s1.trans hScaledDeltaLe2)
      have hChainedBound := hwNormLe.trans (hScaledDeltaLe2.trans d2)
      have hwImageBound := (norm_ad_le2 L w).trans hwNormLe
      obtain ⟨x1, -, -, hSolBound⟩ := matrix_exp_of_small_fixed hT.2 (hBetaNormLe (t1.trans (d2.trans p2))) (hBetaProperties t).1
      obtain ⟨correction, -, hCorrectionBound, y2⟩ := matrix_exp_of_small_fixed hT.2 (y := -β (t + s)) (norm_neg (β _) ▸ hBetaNormLe (t2.trans (d2.trans p2))) (by rw [mulVec_neg, (hBetaProperties _).1])
      obtain ⟨u1, -, hMem66, hLeMul3⟩ := matrix_exp_of_small_fixed hT.2 (y := -w) (norm_neg w ▸ hChainedBound) (by rw [mulVec_neg]; exact congrArg _ hwCondition)
      rw [ad_neg] at correction y2 hCorrectionBound u1 hLeMul3 hMem66
      rw [neg_neg] at hCorrectionBound hMem66
      obtain ⟨c1, c2⟩ := column_transfer_from_rank_embeddings (d2.trans p2) t1 t2
      rw [sub_add_cancel_left, norm_neg] at c1 c2
      refine ⟨t + s, matrixExp (-ad L _ (β (t + s))) * matrixExp (ad L _ (β t)) * z * matrixExp (-ad L _ w), matrixExp (ad L _ w) * h, t2,
        ((harm.mul correction.1.2 x1.1.2).mul htCondition).mul u1.1.2, ((y2.mul_left hSolBound).mul_left hzCondition).mul_left hLeMul3, ?_,
        (norm_mul_le_of_norm_le_one (norm_matrixExp_le_one (hwImageBound.trans (hScaledDeltaLe2.trans d2))) h).trans h1, fun a m => ?_, ?_⟩
      · have k : ‖z - 1 - ad L _ (β s + w)‖ ≤ primeNorm2 l * δ := a2.trans (le_trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
          ⟨(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ * (K * δ))).2 fun i => ?_, ?_⟩) (by positivity))
          (mul_assoc K δ _ ▸ hDeltaProductLe.trans hNormReduced))
        · have := degree_blockSum_ge hScaledDeltaLe (hDeltaProductLe.trans hNormReduced) (c2.trans ((by gcongr : _ ≤ K * δ₀ * (K * δ)).trans hNormReduced)) k (c1.trans s1)
            ((norm_ad_le2 L _).trans (norm_add_le_of_ultrametric ((hBetaProperties s).2.trans ((mul_le_of_le_one_left (norm_nonneg _) p2).trans s1)) hwNormLe))
          rw [← ad_add, map_neg, neg_add_cancel_left] at this
          simpa only [add_neg_cancel, sub_zero] using degree_blockSum_ge hScaledDeltaLe (hDeltaProductLe.trans hNormReduced) this ((norm_matrixExp_sub_linear_le (A := -ad L _ w)
            (norm_neg (ad L _ w) ▸ hwImageBound.trans (hScaledDeltaLe2.trans d2))).trans (by
              rw [norm_neg, inv_pow, inv_mul_le_iff₀ (by positivity), sq ‖_‖]
              exact (mul_self_le_mul_self (norm_nonneg _) hwImageBound).trans (hDeltaProductLe.trans n1))) hwImageBound (norm_neg (ad L _ w) ▸ hwImageBound)
        · change ‖(z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1)‖ ≤ _
          rw [show (z - 1) * ad L _ (Pi.single i 1) - ad L _ (Pi.single i 1) * (z - 1) - ad L _ ((z - 1) *ᵥ Pi.single i 1) =
            ad L _ ((z - 1) *ᵥ Pi.single i 1) * (z - 1) by rw [sub_mulVec, one_mulVec, ad_sub, sub_mul z, htCondition]; noncomm_ring]
          exact (norm_mul_le _ _).trans (mul_le_mul ((norm_ad_le2 L _).trans ((norm_mulVec_le3 _ _).trans (by simpa [Pi.norm_single] using hNormBound37)))
            (hNormBound37.trans (le_mul_of_one_le_left δ0.le K1)) (norm_nonneg _) δ0.le)
        · change ‖(z - 1) * T - T * (z - 1)‖ ≤ _
          rw [(hzCondition.sub_left (Commute.one_left T)).eq, sub_self, norm_zero]; positivity
      · rw [← mulVec_mulVec]
        refine matrixExp_preserves_submodule (hwImageBound.trans (hScaledDeltaLe2.trans d2)) 𝔥 (fun v p => ?_) _ (h2 a m)
        rw [ad_mul_vec_antisymm]; exact neg_mem ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hsCondition v) p)
      · simp only [← mul_assoc]
        rw [mul_eq_one_comm.1 hCorrectionBound, one_mul, mul_assoc _ _ (matrixExp (ad L _ w)), hMem66, mul_one, e]
  obtain ⟨s₀, s1, s2, hApproxCover⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall (0 : SquareMatrix n ℚ_[l]) 1).totallyBounded.subset
    (s₁ := {g | hHeightAux4 L g ∧ Commute g T}) fun g m => mem_closedBall_zero_iff.2 ((matrix_norm_le_iff zero_le_one).2 m.1.2.1)) δ₀ d0
  refine ⟨s2.toFinset.card, fun m => ⟨(s2.toFinset ×ˢ Finset.univ).image fun p : _ × (Fin d → Fin (l ^ m)) =>
    p.1 * matrixExp (ad L _ (β fun i => (p.2 i : ℕ))), Finset.card_image_le.trans ?_, fun g g1 g2 => ?_⟩⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨u, m₀, hMem66⟩ := Set.mem_iUnion₂.1 (hApproxCover ⟨g1, g2⟩)
  obtain ⟨u1, hLeMul3⟩ := s1 m₀
  have u4 := mul_nonsing_inv u ((isUnit_iff_isUnit_det u).1 u1.1.1)
  have hUnitCondition := (matrix_norm_le_iff zero_le_one).2 u1.2.2
  obtain ⟨t, z, h, t1, -, -, hNormBound37, h1, h2, e⟩ := I (u⁻¹ * g) ((harm.inv2 u1.1.2 u4).mul g1.1.2) (Commute.mul_left
    (Commute.units_inv_left (u := ⟨u, u⁻¹, u4, mul_eq_one_comm.1 u4⟩) hLeMul3) g2) (by
      rw [← mul_eq_one_comm.1 u4, ← mul_sub]; exact (norm_mul_le_of_norm_le_one hUnitCondition _).trans (mem_ball_iff_norm.1 hMem66).le) m
  replace t1 := t1.trans (d2.trans p2)
  replace hNormBound37 := hNormBound37.trans (mul_le_of_le_one_right (by positivity) ((le_mul_of_one_le_left d0.le K1).trans (d2.trans p2)))
  choose a a1 using fun i => show ∃ a : Fin (l ^ m), ‖t i - (a : ℕ)‖ ≤ primeNorm2 l ^ m from ⟨⟨_, PadicInt.appr_lt
    ⟨t i, (norm_le_pi_norm t i).trans t1⟩ m⟩, prime_zpow_neg_eq_primeNorm_pow (l := l) m ▸ (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m _)⟩
  have a2 : ‖fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => norm_natCast_le_one8 _
  have a3 : ‖t - fun i => ((a i : ℕ) : ℚ_[l])‖ ≤ primeNorm2 l ^ m := (pi_norm_le_iff_of_nonneg (by positivity)).2 a1
  obtain ⟨x1, hSolBound, -, -⟩ := matrix_exp_of_small_fixed hT.2 (hBetaNormLe a2) (hBetaProperties _).1
  obtain ⟨c1, c2⟩ := column_transfer_from_rank_embeddings le_rfl t1 a2
  have o {y : SquareMatrix n ℚ_[l]} (h : ‖y - 1‖ ≤ primeNorm2 l ^ m) : ‖y‖ ≤ 1 := sub_add_cancel y 1 ▸ norm_add_le_of_ultrametric (h.trans (pow_le_one₀ p0.le p1)) norm_one_le_one
  have hCombinedBounds := norm_add_le_of_ultrametric (c2.trans ((one_mul _).trans_le a3)) (c1.trans a3)
  rw [sub_add_cancel] at hCombinedBounds
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (s2.mem_toFinset.2 m₀) (Finset.mem_univ a)),
    ⟨⟨u1.1.1.mul x1.1.1, harm.mul u1.1.2 x1.1.2⟩, (matrix_norm_le_iff zero_le_one).1 ((norm_mul_le_of_norm_le_one ((matrix_norm_le_iff zero_le_one).2 u1.2.1) _).trans ((matrix_norm_le_iff zero_le_one).2 x1.2.1)),
      (matrix_norm_le_iff zero_le_one).1 ?_⟩, ?_⟩ <;> rw [Matrix.mul_inv_rev]
  · exact (hProd5 hUnitCondition _).trans ((matrix_norm_le_iff zero_le_one).2 x1.2.2)
  · rw [hSolBound, mul_assoc, e, mul_assoc, ← mul_assoc]
    exact approxStab_mul (o hCombinedBounds) ((hProd5 h1 z).trans (o hNormBound37)) (approxStab_of_near_one _ hCombinedBounds) (approxStab_mul (o hNormBound37) h1 (approxStab_of_near_one _ hNormBound37) (approxStab_of_preserves _ _ h2))

theorem padic_packing_and_centralizer_covering : PadicPackingAndCentralizerCovering := pointCountingAssembly proof_of_main_statement
end PureShimura2.GeometricPointStabilizers.PadicFixedPointExponentials
