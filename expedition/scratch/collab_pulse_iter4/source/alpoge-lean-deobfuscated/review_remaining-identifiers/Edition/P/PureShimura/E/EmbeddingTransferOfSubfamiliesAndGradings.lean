/- Reading edition
Shows that an embedding of period data moves subfamily membership both ways with
polynomially raised parameters, and gives spread-gain points in fixed loci and pulled-back
grading representations.
-/

import P.PureShimura.C.CongruenceIntertwiningBoxSpans
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.S.SubdatumReductionAndCommutingSpans
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SameWeightHeightLe
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.GaloisTransferData Submodule
open scaleFactor5.SpanProjection (IsAdCompatible basePoint_mem restrictedStabilizer hxBound3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions approxClosure)
open N.A (cartanInnerProduct IsZeroWeightSupported cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm mk_eq_of_eventuallyEq)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration
section
variable {n W : ℕ} {D H : Datum2} {l : SquareMatrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : Vec2 D.n ℝ} {q : ℚ}
  {y : Vec2 H.n ℝ} {γ : IntGL D.n} {γ' : IntGL H.n}
namespace BoundedEmbeddingData
variable (I : BoundedEmbeddingData n W D H l φ ψ c q)
include I
end BoundedEmbeddingData
theorem subfamily_iff_along_embedding (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) PureShimuraBounds2.WeightedTensor.Condition fun k => ∀ W D H l φ ψ c q, BoundedEmbeddingData n W D H l φ ψ c q → ∀ y ∈ H.X,
    (SubFamily H W y → SubFamily D (W ^ k) (realMatrix φ *ᵥ y + c)) ∧ (SubFamily D W (realMatrix φ *ᵥ y + c) → SubFamily H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := exists_fixed_commuting_span w z n
  obtain ⟨c2, b⟩ := subfamily_of_commuting_span2 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := a H W y (queryKey 1) I.o' s (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans I.o.2.2.2))
      ((arithmetic_action_of_mem 1 y).symm.trans ((congrArg (· *ᵥ y) cast_integral_matrix_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, hSPrimeProp⟩ := I.exists_box_span_pushforward (k := c1 + 2) m (s1.trans (boxRow_mono (pow_le_pow_of_le6 I.o.eq_zero_of_zsmul_eq_zero (by omega)))) mulVec_eq_zero_of_det_ne_zero
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.mem_hom_iff_intertwines m).1 t1 (hSPrimeProp fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := a D W _ l I.o s I.L.i I.dl (I.L.mem_hom_iff_intertwines m).2
  obtain ⟨k, hkCond, e⟩ := I.L.down2 I.dp I.periodVector3 m
  refine b H _ y ((k • (realMatrix ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ hkCond).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • realMatrix ψ *ᵥ u, k • realMatrix ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.hWeight4 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.trace_duality_and_real_span, I.L.mulVec_offset_eq_zero, add_zero] using
    apply_mem_span_image_of_mem_span (k • (realMatrix ψ).mulVecLin) mulVec_eq_zero_of_det_ne_zero
end
variable {D H : Datum2} {n W : ℕ} {T r : ℝ}
theorem exists_spread_gain_in_fixed_locus (h : SmallPointNearFixedLocus) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 33) PureShimuraBounds2.WeightedTensor.Condition fun k => ∀ W D l y, withinBounds n W D → D.EquivariantBasisChanges D l → hasBoundedDenominator W l → y ∈ IsTrivialOn D (realSquareMatrix l) →
    ∃ x ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, spreadGain_mono a.2.1
    ((pow_le_pow_bound o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem exists_spread_gain_point2 (h : SmallPointNearFixedLocus) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 34) PureShimuraBounds2.WeightedTensor.Condition fun k => ∀ W D, withinBounds n W D → ∃ x, IsReduced2 D (W ^ (k + 1)) x := (exists_spread_gain_in_fixed_locus h n).imp_of_const fun _ h W D o =>
  (h W D (queryKey 1) _ o (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans o.2.2.2))
    ⟨basePoint_mem, by rw [cast_intMatrix, cast_integral_matrix_one, one_mulVec]⟩).imp fun _ a => a.2
theorem grading_rep_pullback_along_embedding (w : ReductionTheoryBounds) (h : SmallPointNearFixedLocus) (z : BoundedFixedPointRepresentatives) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 35) PureShimuraBounds2.WeightedTensor.Condition fun k => ∀ W D H l φ ψ c q Γ, BoundedEmbeddingData n W D H l φ ψ c q → GradingRep D Γ W →
    ∃ Γ', GradingRep H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ := by
  obtain ⟨c0, s⟩ := exists_bounded_subdatum_of_spread_gain w n
  obtain ⟨c1, h⟩ := exists_spread_gain_point2 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨boundNat, w⟩ := w n
  obtain ⟨b, hHeightCond, hbCond, hBlockBound⟩ : ∃ b, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition (max ((c0 + 1 + 1) * n) (3 * boundNat + (1 + (n * 3 + 7))))) (PureShimuraBounds2.WeightedTensor.Condition b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * boundNat + (1 + (n * 3 + 7)) ≤ b := ⟨_, .logDetDefect le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, hy⟩ := h W H I.o'
  have hWidthBound := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono hWidthBound
  replace v : GradingRep D Γ _ := ⟨v.1, v.2.1, v.2.2.trans hWidthBound⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v hy
  have t := I.o.eq_zero_of_zsmul_eq_zero
  replace hWidthBound := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (IntGL H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', mul_intertwine2 e e', mul_intertwine2 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [queryKey], by simp [queryKey]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, inv_intertwine e, inv_intertwine f⟩ }
  have t1 : ∀ δ : H.level2 3, IsReduced2 H W (realMatrix (queryKey δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! spreadGain_transport (N := 1) (mem_congruence_eq_one_add (inv_mem δ.2)).1 (inv_eq_right_inv (mul_inv_cast δ.1).2 ▸ denomBound_intCast _) hy
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 hComp10 _ hComp11 using fun δ : H.level2 3 => s2 l _ I.L.i (denomBound_mono I.dl hWidthBound) (I.L.mem_hom_iff_intertwines (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, hSubspace, -⟩ := I.exists_box_span_pushforward (t1 δ).1 subset_rfl (span_boxRow_of_reduction B trivial)
    exact squareThickening I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).eq_zero_of_zsmul_eq_zero (I.L.mem_hom_iff_intertwines (t1 δ).1).1 (span_mono u1 hSubspace) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (pow_le_pow_of_le6 t hbCond)))
  have j : Function.Injective fun a : H.level2 3 ⧸ Γ'.subgroupOf (H.level2 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : queryKey ((γ δ')⁻¹ * γ δ) = queryKey (γ δ')⁻¹ * queryKey (γ δ) := cast_integral_matrix_mul _ _
    have e1 : queryKey ((γ δ')⁻¹ * γ δ) * l = l * queryKey ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← hComp10, e, ← mul_one (p δ').1, ← (mul_inv_cast (γ δ')).1, ← mul_assoc (p δ').1, hComp10, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (mul_inv_cast _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.upper_companion (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have hOneLtWPow : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have hPairComparison := quadratic_dist_le_of_approx I.o.1 t ((congruence_has_family_property (v.1 (g1 δ))).2 _ (I.L.mem_hom_iff_intertwines (t1 δ).1).1) ((congruence_has_family_property (v.1 (g1 δ'))).2 _ (I.L.mem_hom_iff_intertwines (t1 δ').1).1)
      (e ▸ hComp11 δ) (hComp11 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 hOneLtWPow.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), cast_integral_matrix_mul, ← mulVec_mulVec, ← mulVec_sub, hodge_form_aut_invariant (congruence_has_family_property (v.1 (g1 δ'))).1, ← cast_intMatrix,
      show realSquareMatrix _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (cast_mulVec_intertwine e2 _) (I.galois_level_statement_of_inputs (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.form_pullback_eq, I.L.trace_duality_and_real_span, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at hPairComparison
    rw [domainSeparation, domainPairMatrix_eq_quadForm, arithmetic_action_of_mem, mulVec_mulVec, ← ratMatrixToReal_mul, show queryKey _ * queryKey δ'.1⁻¹ = queryKey γ' * queryKey δ.1⁻¹ from (cast_integral_matrix_mul _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (cast_integral_matrix_mul _ _)), ratMatrixToReal_mul, ← mulVec_mulVec] at k
    have z0 := (height_bound_of_offdiag (t1 δ').1).nonneg8 (realMatrix (queryKey γ') *ᵥ realMatrix (queryKey δ.1⁻¹) *ᵥ y - realMatrix (queryKey δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k hPairComparison z0
    have hAMulWPowSqLe : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.periodVector3 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left hPairComparison (by positivity)))
    have := (mul_le_pow_add5 t (by exact_mod_cast pow_le_pow_bound I.o.2.2.2 le_rfl le_rfl boundNat : (W + W + 2 : ℝ) ^ boundNat ≤ _) hAMulWPowSqLe (by positivity)).trans
      (pow_le_pow_of_le6 (j := b + 1) t (hBlockBound.trans b.le_succ))
    have hMulWPowSqLe := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at hMulWPowSqLe
    exact (hMulWPowSqLe.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.upper_companion (v.1 a) f
    Units.ext (intCast_injective3 (evaluation_eq_and_mem_of_height_bounds (growthRate.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (pow_add_le_pow I.o.2.2.2 hWidthBound hWidthBound le_rfl c2)))⟩, fun _ => .rfl⟩
end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
