/- Reading edition
Proves that subspaces cut out by small integer equations are spanned by small integer
vectors and conversely, with polynomial exponents, then combines these with adjoint entry
bounds to assemble integral descent and reduction bounds.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds
import P.Siegel.C.CommutantAndKernelBounds
import P.Siegel.D.DominanceClosurePropertiesOfForms

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.LinearGroup.HeightBoundedSubspaces
open Matrix PureShimura2.L PureShimura2.Datum2
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open ThetaMatrixArithmetic (queryKey)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {n : ℕ} {U V W : RationalSubspace n} {X Y : ℕ}
theorem span_bound_of_cutout_bound {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) (l : n ≤ rankBound3) : ∃ c ≤ PureShimuraBounds2.A 3 rankBound3, ∀ (W : RationalSubspace n) X, CutOutInWeight2 W X → SpannedByBounded W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin n) rankBound3 exists_model_with_given_periods (by simpa)
  refine ⟨c, PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (matrixCentralizer s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaMatrixArithmetic.traceOrthogonal _ from fun _ => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (queryKey z) (matrixCentralizer s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem cutout_bound_of_span_bound {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) (l : n ≤ rankBound3) : ∃ c ≤ PureShimuraBounds2.A 3 rankBound3, ∀ (V : RationalSubspace n) X, SpannedByBounded V X → CutOutInWeight2 V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := span_bound_of_cutout_bound exists_model_with_given_periods l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, ofReal_dotProduct x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (indicator2 (W := ofReal_dotProduct w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (matrixCentralizer a ∈ ⨅ x ∈ V, ofReal_dotProduct x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (indicator2 (W := ofReal_dotProduct x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem abs_ad_entry_le {D : Datum2} {C : ℕ} (h : PureShimuraBounds2.Setup6.SizeAtMost2 D C) (a : Vec2 D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact rowSchedule b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem exists_polynomial_bound2 {C : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 C) {D : Datum2} (s : PureShimuraBounds2.Setup6.SizeAtMost2 D C) : ∃ c ≤ PureShimuraBounds2.A 3 C, ∀ U X y, SpannedByBounded U X → D.TorsionMatrixCompatibility U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (killingMatrix2 D.L ℤ).det.natAbs ^ 2, D.PrimePowerOrbitLocalSpec U N := by
  have hC := abs_ad_entry_le s
  obtain ⟨c, c1, H⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin D.n) C exists_model_with_given_periods (by simpa using s.1)
  refine ⟨c, PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨hNMem, d⟩, b⟩ := (H (U.map (adLinear D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (indicator2 h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, ad_cast_int a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [PrimeFiltrationFamily.trace_form_nondegenerate o m fun a q => (killing_eq_trace_ad_mul _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have hDetNeZero : ((killingMatrix2 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos hNMem (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 hDetNeZero)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : matrixCentralizer (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = queryKey (killingMatrix2 D.L ℤ) *ᵥ w := funext fun i => by
    have := killing_eq_trace_ad_mul (L := D.L) (matrixCentralizer (Pi.single i 1)) w
    rw [ad_cast_int, ad_eq_ad_linear w, e, ThetaMatrixArithmetic.Z.trace_mul_int_cast, show matrixCentralizer (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [matrixCentralizer, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : matrixCentralizer (((killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((killingMatrix2 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (killingMatrix2 D.L ℤ).det (killingMatrix2 D.L ℤ).adjugate (killingMatrix2 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [int_cast_mulVec_rat, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← ad_cast_int, ← e, ad_eq_ad_linear, ← map_smul, ← map_sub, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ← killing_eq_trace_ad_mul] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem integral_descent_of_height_bounds : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound := fun D e exists_model_with_given_periods s => by
  obtain ⟨a, _, ha⟩ := span_bound_of_cutout_bound exists_model_with_given_periods s.1
  obtain ⟨b, _, hb⟩ := cutout_bound_of_span_bound exists_model_with_given_periods s.1
  have he := abs_ad_entry_le s
  obtain ⟨g, _, hd⟩ := exists_polynomial_bound2 exists_model_with_given_periods s
  have := s.1
  have := PureShimuraBounds2.Setup6.killing_det_le_ack exists_model_with_given_periods s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (killingMatrix2 D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds2.A 30 e := fun X => by repeat' first | exact PureShimuraBounds2.Ackermann2.self_le_shifted_ack_pow exists_model_with_given_periods | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.up ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Ackermann2.auxWidth exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.mul_le_shifted_ack_pow exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.cartan_form_lie_y exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | matrixCentralizer a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact rowSchedule (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ matrixCentralizer (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (matrixCentralizer a) *ᵥ z) ⬝ᵥ matrixCentralizer s := fun s a => by
      rw [← mulVec_transpose, int_cast_mulVec_rat, dotProduct_mulVec, ← mulVec_transpose, ad_cast_int]
      rfl
    simp only [mem_commutatorPreimage_iff, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_mul_vec_antisymm]
    exact neg_mem (indicator2 (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end PureShimura2.LinearGroup.HeightBoundedSubspaces
namespace PureShimura2.LinearGroup.EffectiveHeightBounds4
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.HeightBoundedSubspaces
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat twisted_killing_pairing_eq)
open Siegel2 (intMatrixToReal2)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 pair2 gradedProjector count2)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {n : ℕ} {D : Datum2} {U W : RationalSubspace D.n} {x y w z : Vec2 D.n ℝ} {N : ℕ} {v : SquareMatrix D.n ℤ} {t : Vec2 D.n ℤ} {γ : IntGL D.n}
def comparisonStatement (D : Datum2) (P P' : IntGL D.n) (c : ℝ) := PureShimuraBounds2.Setup6.rowSchedule fun h : IntertwinerEntryBound ∧ 0 < c => h.1 D P P' c h.2
def reductionChartWitness2 (D : Datum2) (P : IntGL D.n) (c : ℝ) := PureShimuraBounds2.Setup6.rowSchedule fun h : QuadraticProjectionBound ∧ 0 < c => h.1 D P c h.2
theorem pair_witness_of_large_bound {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) {P P' : IntGL D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ rankBound3) (l : c⁻¹ ≤ rankBound3) (s : PureShimuraBounds2.CellAssignment rankBound3 P) (s' : PureShimuraBounds2.CellAssignment rankBound3 P') {b : ℕ}
    (u : PureShimuraBounds2.A 12 rankBound3 ≤ b) : comparisonStatement D P P' c b := by
  obtain ⟨C, c1, H⟩ := Siegel2.ThetaAndLieBounds.T.paired_lie_bounds_of_inputs (κ := Fin D.n) Siegel2.dominance_closure_properties hc (PureShimuraBounds2.Setup6.hundred_le_lam exists_model_with_given_periods (j := 1)) (by simpa using PureShimuraBounds2.Setup6.ad exists_model_with_given_periods (j := 0) (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) (PureShimuraBounds2.Setup6.standardProductBasis ‹_›))
    (l.trans (Nat.cast_le.2 (PureShimuraBounds2.Setup6.standardProductBasis le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ rankBound3 := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ rankBound3 := fun q => by exact_mod_cast (s _ _).2
  have := (PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound (PureShimuraBounds2.Setup6.hundred_le_lam exists_model_with_given_periods (j := 1)) (j := 5) le_rfl).trans_eq PureShimuraBounds2.Setup6.A_comp_eq_add
  have : rankBound3 ≤ rankBound3 := le_rfl
  have k : D.n * (D.n * (rankBound3 * (GrowthBounds.E 5 (PureShimuraBounds2.A 1 rankBound3) * 2)) * rankBound3) ≤ PureShimuraBounds2.A 12 rankBound3 := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : IntGL D.n) (Z : SquareMatrix D.n ℝ), intMatrixToReal2 γ.1 * (intMatrixToReal2 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show intMatrixToReal2 γ.1 * intMatrixToReal2 γ⁻¹.1 = 1 from (cast_integral_matrix_inv_products γ).1, one_mul]
    change (intMatrixToReal2 P.1)ᵀ * _ * intMatrixToReal2 P.1 * _ = ((intMatrixToReal2 P'.1)ᵀ * _ * intMatrixToReal2 P'.1 * _)ᵀ
    simp only [intMatrixToReal_mul3, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, hyPolar hx', mul_assoc]
    rw [← mul_assoc (D.twistedKillingForm x), ← e, mul_assoc]) (by
    rw [← intMatrixToReal_mul3, int_to_real_trace, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := mul_le_of_factor_bounds2 (B := P⁻¹.1) (mul_le_of_factor_bounds2 (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (rankBound3 * (GrowthBounds.E 5 (PureShimuraBounds2.A 1 rankBound3) * (2 * ν))) * rankBound3)) (by gcongr) (by ring)
theorem span_and_projection_of_witness {P : IntGL D.n} {c : ℝ} {C : ℕ} (H : reductionChartWitness2 D P c C) : ∀ U y N, D.IntegralChangeOfBasis P c y → D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U N →
    SpannedByBounded U (C * N ^ 2) ∧ ∃ v, D.IsCellProjection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨le_of_basis_mem ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem chart_pair_bound_of_witnesses {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (s : PureShimuraBounds2.Setup6.SizeAtMost2 D rankBound3) {P P' : IntGL D.n} {c : ℝ}
    (h1 : reductionChartWitness2 D P c rankBound3) (h2 : reductionChartWitness2 D P' c rankBound3) (h3 : comparisonStatement D P P' c rankBound3) (h4 : comparisonStatement D P' P' c rankBound3) : PureShimuraBounds2.Ackermann2.torsionPairBound D P P' c (PureShimuraBounds2.A 50 rankBound3) := by
  obtain ⟨a, _, ha⟩ := integral_descent_of_height_bounds D rankBound3 exists_model_with_given_periods s
  replace h1 := span_and_projection_of_witness h1
  replace h2 := span_and_projection_of_witness h2
  have := s.1
  have : rankBound3 ≤ rankBound3 := le_rfl
  have : ⌈(rankBound3 : ℝ)⌉₊ ≤ rankBound3 := (Nat.ceil_natCast rankBound3).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ PureShimuraBounds2.A 2 rankBound3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  have hk : ∀ X, (2 * (rankBound3 * X ^ 2 + ⌈(rankBound3 : ℝ)⌉₊ * (X + 1) + ⌈(rankBound3 : ℝ)⌉₊ * (D.n * (((rankBound3 * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ PureShimuraBounds2.A 50 rankBound3 := fun X => by repeat' first | exact PureShimuraBounds2.Ackermann2.self_le_shifted_ack_pow exists_model_with_given_periods | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.up ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Ackermann2.auxWidth exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.mul_le_shifted_ack_pow exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.cartan_form_lie_y exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods
  intro y U X Y r hYConditions d
  obtain ⟨-, -, ⟨u, hu, hz⟩, hySpec, -⟩ := overflow_le_bucket_capacity D U y hYConditions.1
  obtain ⟨N, nb, hNSpec2⟩ := (ha (D.lieCenter U) _ ((ha U _ (h1 U y X r hYConditions.1 d).1).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2).1 y hySpec
  obtain ⟨v, hvSpec7⟩ := ((overflow_le_bucket_capacity D _ y hySpec).2.1 N).1 hNSpec2
  obtain ⟨S, S1, WeightedMaximum⟩ := count2 (rankBound3 * X ^ 2 + ⌈(rankBound3 : ℝ)⌉₊ * (Y + 1) + ⌈(rankBound3 : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : Vec2 D.n ℝ) => ∃ V t, D.TorsionMatrixCompatibility V p ∧ D.IsCellProjection V X (of fun i j => d (0, i, j)) ∧
      RationalSlTwoFrame D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - intMatrixToReal2 (of fun i j => d (2, i, j)) *ᵥ y ∈ project2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, hCond, hSpec⟩ ⟨V', t', b1, b2, first_index_card_le_two_pow_T, hCondPrime, hSpecPrime⟩
    obtain rfl := le_antisymm (le_of_basis_mem a2 a1 fun _ => (b2.2 _).1) (le_of_basis_mem b2 b1 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective D.mem
      (by rw [ad_cast_int, ad_cast_int, hCond, hCondPrime] : ad D.L ℚ (matrixCentralizer t) = ad D.L ℚ (matrixCentralizer t'))) i)
    refine frame_point_unique energyBounds b1 ⟨a1.1, ((project2 V).smul_mem_iff (projection_zero_of_neg_eigenvector hvSpec7).ne').1 ?_⟩ a3 first_index_card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hSpec hSpecPrime)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((rankBound3 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have hxSpec := ((energyBounds D U y hYConditions.1).1 x m).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g hxSpec).1
  obtain ⟨-, v', hvPrimeSpec, b1⟩ := h2 _ _ X r' o' (PrimeFiltrationFamily.projection_level_map_aut g d)
  have p' := sl_two_frame_map g pi
  have b2 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (fiberPerm (ad_mulVec_centralizer_eq_zero p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ γ.1 *ᵥ t = bounded_generated_field_properties D t t := by
      conv_rhs => rw [bounded_generated_field_properties, ← cast_matrix_preserves_killing g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← killing_eq_trace_ad_mul, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have first_index_card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, transpose_mul, mul_assoc, twisted_killing_transpose_conj g, ← mul_assoc, transpose_mul_killingForm_comm hvSpec7 (overflow_le_bucket_capacity D U x hxSpec).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (matrix_ext_of_dot_mul_vec fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, twisted_killing_pairing_eq, twisted_killing_pairing_eq, PrimeFiltrationFamily.involution_eq_on_centralizer hySpec m.2 (weight_polynomial_matrix_bound hvSpec7 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact hAux12 hvSpec7 hySpec)
  refine WeightedMaximum (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hvPrimeSpec, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1 i j).trans (Nat.cast_le.2 (by omega)), (slotOf (b2 i j)).trans (Nat.cast_le.2 (by omega)),
      (slotOf (first_index_card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := hStep16 hvSpec7 hySpec hz
    rw [mulVec_sub, auxNode hySpec (weight_polynomial_matrix_bound hvSpec7 u) fun z k => (two_pow_mono hvSpec7 u k).trans (mul_eq_zero_of_right _
      (((exists_iterated_contraction D).2 y hYConditions.1.1).2.2 U ((minLie D U y).2 hYConditions).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • intMatrixToReal2 γ.1 *ᵥ x - intMatrixToReal2 (γ.1 * v) *ᵥ y ∈ _
    rw [intMatrixToReal_mul3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem reduction_bound_of_bounded_family {rankBound3 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 rankBound3) (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (all_statements_of_orthogonal_to_both : StepDescentProperty) (s : PureShimuraBounds2.Setup6.SizeAtMost2 D rankBound3) (gatherAt : PureShimuraBounds2.EffectiveBounds3.boundedReductionFamily D rankBound3) : PureShimuraBounds2.Ackermann2.auxiliaryGeneratorBound D (PureShimuraBounds2.A 50 rankBound3) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := gatherAt
  obtain ⟨a, _, ha⟩ := integral_descent_of_height_bounds D rankBound3 exists_model_with_given_periods s
  have : rankBound3 ≤ rankBound3 := le_rfl
  have hk : ∀ X, (((rankBound3 * X ^ 2 + 2) ^ a + rankBound3 * X ^ 2 + 2) ^ a + rankBound3 * X ^ 2 + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds2.A 50 rankBound3 := fun X => by repeat' first | exact PureShimuraBounds2.Ackermann2.self_le_shifted_ack_pow exists_model_with_given_periods | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.up ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Ackermann2.auxWidth exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.mul_le_shifted_ack_pow exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.cartan_form_lie_y exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods
  intro U y x X N₁ o hm m d hPointCondition
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g ((energyBounds D U y o).1 x m).1).1
  have e := (map_arithmeticAction2 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at e
  obtain ⟨V, a1, a2, d'⟩ := (((all_statements_of_orthogonal_to_both D).2 x m.1).2 N₁ hPointCondition).1 γ hγ
  obtain ⟨b1, b2⟩ := scaleFilter o' (PrimeFiltrationFamily.arithmetic_action_mem_domain g o.1) (e ▸ Submodule.map_mono hm) ((PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := rankBound3 * (X + N₁) ^ 2) (span_and_projection_of_witness (h1 P hP).1 _ _ X r o' (PrimeFiltrationFamily.projection_level_map_aut g d)).1 (by gcongr; omega)
  have s2 := mono (Y := rankBound3 * (X + N₁) ^ 2) (span_and_projection_of_witness (h1 P hP).1 _ _ N₁ r (compatible_of_admissible a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, hNSpec⟩ := (ha _ _ (sup2 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (compatible_of_admissible b1)
  have := (((all_statements_of_orthogonal_to_both D).2 _ b1.1).2 N ⟨_, b1, b2, hNSpec⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem cartan_embedding (overflow_le_bucket_capacity : F.SpecialLieStructure) : PureShimuraBounds2.Ackermann2.reductionToFiniteFamilyBounds := fun F g re D R b s u => by
  classical
  have s' := PureShimuraBounds2.Ackermann2.bounded_datum_mono4 s (PureShimuraBounds2.Ackermann2.le_apply_of_ground_relation g R)
  have exists_model_with_given_periods := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) exists_model_with_given_periods)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, WeightedMaximum⟩ := count2 (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : IntGL D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (PureShimuraBounds2.CellAssignment (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((PureShimuraBounds2.Ackermann2.outputMatrix g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => pair_witness_of_large_bound exists_model_with_given_periods (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((PureShimuraBounds2.Ackermann2.outputMatrix g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨WeightedMaximum (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, hvSpec7⟩ := ((overflow_le_bucket_capacity D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, hvSpec7.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o hvSpec7 i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((PureShimuraBounds2.Ackermann2.outputMatrix g (i := 2) (j := 0) (PureShimuraBounds2.Setup6.standardProductBasis le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem descent_of_bounded_reduction_family {b : ℕ} (h : PureShimuraBounds2.EffectiveBounds3.boundedReductionFamily D b) : PureShimuraBounds2.Setup6.smallSectionVectors D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (span_and_projection_of_witness (h P k).1 U _ N r o d).2⟩
end PureShimura2.LinearGroup.EffectiveHeightBounds4
