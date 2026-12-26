/- Reading edition
Defines local boxes of vectors with bounded local quadratic form and proves monotonicity,
spanning and minimality facts, yielding bounded commuting fixed spanning sets under
undefined reduction hypotheses.
-/

import P.PureShimura.R.ReductionSectionIntertwining
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.B.BoundedKernelBasesForReducedPoints
import P.PureShimura.I.IntegralSubalgebraEmbedding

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
theorem map_mem_of_mem_span_span {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def monoElt (D : Datum2) (R : Type) [CommRing R] : Vec2 D.n R →ₗ[R] Vec2 D.n R →ₗ[R] Vec2 D.n R := toLin'.toLinearMap ∘ₗ adLinear D.L R
def BoxRow (D : Datum2) (x : Vec2 D.n ℝ) (T : ℝ) : Set (Vec2 D.n ℝ) := {v | v ∈ integralLattice3 D.n ∧ 𝐐[D, x] v v ≤ T}
def withinBounds (n W : ℕ) (D : Datum2) : Prop := D.n ≤ n ∧ isIrreducibleDatum D ∧ |(killingMatrix2 D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem boxRow_mono (l : T ≤ T') : BoxRow D x T ⊆ BoxRow D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem withinBounds.mono (o : withinBounds n W D) {W' : ℕ} (l : W ≤ W') : withinBounds n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem withinBounds.eq_zero_of_zsmul_eq_zero (o : withinBounds n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem lie_eq_zero_comm {a b : Vec2 D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem localForm_eq_neg_killing_of_commute {u v : Vec2 D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -killingBilin D u v := by
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, (all_domains D).exceptionRateNNReal, e, lie_zero, smul_zero, add_zero]
theorem squareThickening (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (BoxRow D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : IsReduced2 D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := height_bound_of_offdiag m
  have a1 : frameZeroSet a ≠ 0 := fun e => a0 (castIntVec_injective (e.trans (map_zero (castIntVecHom _)).symm))
  have e0 := C.cartanForm_pos a1
  replace s : T ^ n * 𝐐[D, x] (frameZeroSet a) (frameZeroSet a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (mk_eq_of_eventuallyEq x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (BoxRow D x (T ^ k * 𝐐[D, x] (frameZeroSet a) (frameZeroSet a)))
  have hVMono : Monotone V := fun i j l => span_mono (boxRow_mono (mul_le_mul_of_nonneg_right (pow_le_pow_of_le6 t l) e0.le))
  have a2 : frameZeroSet a ∈ V 0 := subset_span ⟨castIntVec_mem_lattice a, by simp⟩
  obtain ⟨k, k1_2, k2⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (hVMono k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := map_mem_of_mem_span_span (monoElt D ℝ) (fun b p u q => k2 (subset_span ⟨bracket_mem_lattice p.1 q.1, (C.weightedProductSum b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.nonneg8 _) (by linarith))⟩)) x h
  have hSpanAux := map_mem_of_mem_span_span (killingBilin D) (V := ⊥) (s := BoxRow D x (T ^ k * 𝐐[D, x] (frameZeroSet a) (frameZeroSet a))) (t := BoxRow D x (T ^ k * 𝐐[D, x] (frameZeroSet a) (frameZeroSet a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le6 t k1_2.le) e0.le).trans_lt s
    exact ((one_le_sq_of_int_ne_zero2 (killing_pairing_int_on_lattice p.1 q.1) z).trans (C.sq_le_mul_self u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.nonneg8 _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := hVMono k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (hSpanAux _ a3 _ ((all_domains D).exceptionRateNNReal x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem additional_joint_input_proof (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (BoxRow D x W)) : |(killingMatrix2 D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, hIndep⟩ := exists_linearIndependent ℝ (BoxRow D x W)
  let e := (Module.Basis.mk hIndep (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := one_le_sq_of_int_ne_zero2 ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ hIndep.comp _ e.symm.injective))).ne_zero
  have b := abs_det_le_pow l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (killingMatrix2 D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((height_bound_of_offdiag m).sq_le_mul_self _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((height_bound_of_offdiag m).nonneg8 _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← killing_det_eq, abs_sq] at b
  exact_mod_cast (show ((|(killingMatrix2 D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem hbStep (w : boundedBasisAndDisplacement) (n : ℕ) : ∃ c, ∀ D W x, withinBounds n W D → IsReduced2 D W x → ∃ P, BoundedSubdatumReduction D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := bounded_reduction_of_basis_displacement w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.eq_zero_of_zsmul_eq_zero
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (pow_le_pow_of_le6 this (Nat.le_succ _)))
theorem span_boxRow_of_reduction {P : IntGL D.n} (s : BoundedSubdatumReduction D x P T) : ⊤ ≤ span ℝ (BoxRow D x T) :=
  (coordinateVector2 P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨basis_mem_lattice i, s.2.2 i⟩))
theorem le_pow_succ (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem subfamily_of_commuting_span (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), withinBounds n W D → x ∈ D.X → S ⊆ BoxRow D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → SubFamily D (W ^ c) x := by
  obtain ⟨c, w⟩ := hbStep w n
  obtain ⟨c1, hOneLeZ2⟩ := nsmul_eq_zero_of_mem_kernel z n 1
  obtain ⟨c2, dvd_of_hat_eq_zero⟩ := nsmul_eq_zero_of_mem_kernel z n c1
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
  obtain ⟨v, k2⟩ := dvd_of_hat_eq_zero D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨bracket_mem_lattice (k1_2.1 j).1 (basis_mem_lattice i), (C.weightedProductSum _ _).trans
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
    obtain ⟨⟨a, r⟩, -, q⟩ := k2.1 j
    rw [← r] at q ⊢
    exact cast_mem_realSpan ((hV _).2 q)) (k2.2.1 x fun j => a0 (fun b r => (k1_2.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := k2.2.2 fun a p b => C.eq_zero_of_self_eq_zero (by rw [localForm_eq_neg_killing_of_commute (horizontalPoints a ((hV a).2 p)), b, neg_zero])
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
theorem localForm_le_of_orthogonal (m : x ∈ D.X) {u v : Vec2 D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (height_bound_of_offdiag m).nonneg8 (u - v)
  simp only [map_sub, LinearMap.sub_apply, (height_bound_of_offdiag m).cartanForm_symm v u] at h this
  linarith
theorem exists_fixed_commuting_spanning_set (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (n : ℕ) : ∃ c, ∀ D W x l, withinBounds n W D → SubFamily D W x → D.EquivariantBasisChanges D l → hasBoundedDenominator W l → reindexRat l x = x →
    ∃ S ⊆ BoxRow D x (W ^ c), (∀ a ∈ S, reindexRat l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := hbStep w n
  obtain ⟨c1, hOneLeZ2⟩ := nsmul_eq_zero_of_mem_kernel z n 3
  obtain ⟨c2, dvd_of_hat_eq_zero⟩ := nsmul_eq_zero_of_mem_kernel z n (c1 + 4)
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
