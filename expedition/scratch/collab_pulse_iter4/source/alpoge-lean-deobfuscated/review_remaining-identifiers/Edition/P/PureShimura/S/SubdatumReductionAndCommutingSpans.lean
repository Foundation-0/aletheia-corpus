/- Reading edition
Shows that spread-gain points have bounded subdatum reductions, and relates subfamily
membership to a point lying in the real span of a commuting set of bounded box-row
elements.
-/

import P.PureShimura.L.LocalBoxesAndCommutingSpans
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.S.SmallFixedPointApproximation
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
variable {n W : ℕ} {D : Datum2} {x : Vec2 D.n ℝ} {T T' : ℝ}
theorem exists_bounded_subdatum_of_spread_gain (w : ReductionTheoryBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 10) PureShimuraBounds2.WeightedTensor.Condition fun c => ∀ D W x, withinBounds n W D → IsReduced2 D W x → ∃ P, BoundedSubdatumReduction D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := uniform_spread_gain_representative w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.eq_zero_of_zsmul_eq_zero
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (pow_le_pow_of_le6 this (Nat.le_succ _)))
theorem subfamily_of_commuting_span2 (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) PureShimuraBounds2.WeightedTensor.Condition fun c => ∀ D W x (S : Set _), withinBounds n W D → x ∈ D.X → S ⊆ BoxRow D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → SubFamily D (W ^ c) x := by
  obtain ⟨c, w⟩ := exists_bounded_subdatum_of_spread_gain w n
  obtain ⟨c1, hOneLeZ2⟩ := bounded_form_witness_power_exponent z n 1
  obtain ⟨c2, dvd_of_hat_eq_zero⟩ := bounded_form_witness_power_exponent z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := height_bound_of_offdiag m
  have hNLePow := Nat.le_self_pow n.succ_ne_zero W
  have exceptionRateNNReal : IsReduced2 D (W ^ (n + 1)) x := squareThickening o.1 o.eq_zero_of_zsmul_eq_zero m (span_mono s h) (by exact_mod_cast pow_le_pow_of_le6 o.eq_zero_of_zsmul_eq_zero n.le_succ)
  replace o := o.mono hNLePow
  replace s := s.trans (boxRow_mono (Nat.cast_le.2 hNLePow))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s exceptionRateNNReal
  obtain ⟨P, B⟩ := w D W x o exceptionRateNNReal
  have t := B.2.1
  obtain ⟨u, k1_2⟩ := hOneLeZ2 D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨bracket_mem_lattice (s a.2).1 (basis_mem_lattice i), (C.weightedProductSum _ _).trans
    (mul_le_pow_add5 t ((s a.2).2.trans (le_pow_succ o.eq_zero_of_zsmul_eq_zero c)) (B.one2 i) (C.nonneg8 _))⟩
  obtain ⟨v, hvSpec⟩ := dvd_of_hat_eq_zero D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨bracket_mem_lattice (k1_2.1 j).1 (basis_mem_lattice i), (C.weightedProductSum _ _).trans
    (mul_le_pow_add5 t (k1_2.1 j).2.1 (B.one2 i) (C.nonneg8 _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (Vec2 D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : Vec2 D.n ℝ} {s : Set (Vec2 D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => lie_eq_zero_comm (q b r)
  have a1 : ∀ a ∈ V, ∀ b : Vec2 D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (k1_2.2.1 b fun s => q s s.2)
  have horizontalPoints : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => lie_eq_zero_comm (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.NilpotentOrbitDegeneration.hbStep V, ∀ b ∈ N.NilpotentOrbitDegeneration.hbStep V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((ad_cast_mulVec_cast a b).symm.trans (a1 _ p _ fun s r => lie_eq_zero_comm (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.IsAdmissibleExtension (N.NilpotentOrbitDegeneration.hbStep V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := hvSpec.1 j
    rw [← r] at q ⊢
    exact cast_mem_realSpan ((hV _).2 q)) (hvSpec.2.1 x fun j => a0 (fun b r => (k1_2.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := hvSpec.2.2 fun a p b => C.eq_zero_of_self_eq_zero (by rw [localForm_eq_neg_killing_of_commute (horizontalPoints a ((hV a).2 p)), b, neg_zero])
  refine ⟨spreadGain_mono exceptionRateNNReal (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_of_le6 o.eq_zero_of_zsmul_eq_zero (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [Datum2.sd, Datum2.hFinMod, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := ad_sq_on_pp_eq_neg m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from horizontalPoints u (realSpan_le_iff.2 (fun _ p => (sInf_le a3.2 : D.partner x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • frameZeroSet a - frameZeroSet b = countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) from funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]] at this
  exact Rat.cast_eq_zero.1 ((PrimeFiltrationFamily.killing_pairing_rat_cast_real _ _).symm.trans this)
theorem exists_fixed_commuting_span (w : ReductionTheoryBounds) (z : IntegralKernelBasisBounds) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) PureShimuraBounds2.WeightedTensor.Condition fun c => ∀ D W x l, withinBounds n W D → SubFamily D W x → D.EquivariantBasisChanges D l → hasBoundedDenominator W l → reindexRat l x = x →
    ∃ S ⊆ BoxRow D x (W ^ c), (∀ a ∈ S, reindexRat l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := exists_bounded_subdatum_of_spread_gain w n
  obtain ⟨c1, hOneLeZ2⟩ := bounded_form_witness_power_exponent z n 3
  obtain ⟨c2, dvd_of_hat_eq_zero⟩ := bounded_form_witness_power_exponent z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨exceptionRateNNReal, s0, N, n1, U, u1, hL, n0, hMonodromyZero⟩ i ⟨q, q0, hBoundedDefinable, hDown⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o exceptionRateNNReal
  have t := B.2.1
  have C := height_bound_of_offdiag exceptionRateNNReal.1
  have horizontalPoints : ∀ a ∈ project2 U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrank_inf_pp_eq_two_mul (compatible_of_admissible (admissible_minimal_subspace exceptionRateNNReal.1))).trans (congrArg (2 * ·) s0))).le
    ⟨bracket_mem_of_generators (fun a p b q => cast_mem_realSpan (hL a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b b1 b2 using fun i => hMonodromyZero (P.1ᵀ i)
  replace b2 : ∀ i, ∀ a ∈ project2 U, killingBilin D ((N : ℝ) • coordinateVector2 P i - frameZeroSet (b i)) a = 0 := fun i a p => by
    rw [basis_eq_cast_transpose_row, show (N : ℝ) • frameZeroSet _ - frameZeroSet (b i) = countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (P.1ᵀ i) - matrixCentralizer (b i)) from funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]]
    exact killing_orthogonal_extends_to_real_span (b2 i) a p
  have hBracketBound : ∀ i j, ⁅frameZeroSet (b i), coordinateVector2 P j⁆ ∈ integralLattice3 D.n ∧ 𝐐[D, x] ⁅frameZeroSet (b i), coordinateVector2 P j⁆ ⁅frameZeroSet (b i), coordinateVector2 P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨bracket_mem_lattice (castIntVec_mem_lattice _) (basis_mem_lattice j), (C.weightedProductSum _ _).trans (mul_le_pow_add5 t ((localForm_le_of_orthogonal exceptionRateNNReal.1 ((localForm_eq_neg_killing_of_commute (horizontalPoints _ (cast_mem_realSpan (b1 i)))).trans (neg_eq_zero.2
      (b2 i _ (cast_mem_realSpan (b1 i)))))).trans ((cartanForm_smul _ _).trans_le (mul_le_pow_add5 t (sq_le_pow_double t N.cast_nonneg ((Nat.cast_le.2 n1).trans (le_pow_succ o.eq_zero_of_zsmul_eq_zero c)))
      (B.one2 i) (C.nonneg8 _)))) (B.one2 j) (C.nonneg8 _))⟩
  have hx : (N : ℝ) • x = ∑ i, (coordinateVector2 P).repr x i • frameZeroSet (b i) := sub_eq_zero.1 (killing_nondegenerate_on_real_span (compatible_of_admissible u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (cast_mem_realSpan (b1 i)))) fun a p => by
      nth_rw 1 [← (coordinateVector2 P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (b2 i a p))
  obtain ⟨u, k1_2⟩ := hOneLeZ2 D x P _ _ (fun i => PureShimura2.N.A.ad (frameZeroSet (b i))) o.1 B hBracketBound
  obtain ⟨v, v1, v2, -⟩ := dvd_of_hat_eq_zero D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((realSquareMatrix l).mulVecLin - LinearMap.id))
    fun j => PureShimura2.N.A.ad (j.elim u fun i => frameZeroSet (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (realSquareMatrix l *ᵥ coordinateVector2 P k - coordinateVector2 P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (realSquareMatrix l *ᵥ coordinateVector2 P k - coordinateVector2 P k)) ((q : ℝ) • _) ≤ _
      have := hodge_form_aut_invariant (rational_aut_has_family_property i).1 x (coordinateVector2 P k) (coordinateVector2 P k)
      have a := add_bound t (B.one2 k) (B.one2 k)
      rw [show realSquareMatrix l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (coordinateVector2 P k) ▸ sub_mem (cleared_rat_matrix_mulVec_mem hDown (basis_mem_lattice k)) (int_smul_mem_lattice ⟨q, rfl⟩ (basis_mem_lattice k)), (cartanForm_smul _ _).trans_le
        ((mul_le_pow_add5 t (sq_le_pow_double t q.cast_nonneg ((Nat.cast_le.2 hBoundedDefinable).trans (le_pow_succ o.eq_zero_of_zsmul_eq_zero c))) ((C.norm_sub_le3 _ _).trans
          (by linarith [add_bound t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))⟩
    exacts [⟨bracket_mem_lattice (k1_2.1 j).1 (basis_mem_lattice k), ((C.weightedProductSum _ _).trans (mul_le_pow_add5 t (k1_2.1 j).2.1 (B.one2 k) (C.nonneg8 _))).trans (pow_le_pow_of_le6 t (by omega))⟩,
      ⟨(hBracketBound j k).1, (hBracketBound j k).2.trans (pow_le_pow_of_le6 t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (PureShimura2.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => lie_eq_zero_comm ((v1 j).2.2 (some (.inl i))))
      (k1_2.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (lie_eq_zero_comm ((k1_2.1 j).2.2 i)))
  exact lie_eq_zero_comm (horizontalPoints _ (cast_mem_realSpan (b1 j)))
end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
