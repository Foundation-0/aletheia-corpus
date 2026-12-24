/- Reading edition
Proves denominator-bound existence and criteria, and transports an involution with its
fixed centralizer data through a split embedding of Lie algebra data.
-/

import P.PureShimura.C.CongruenceIntertwiningBoxSpans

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
variable {D₀ H₀ D H : Datum2} {t₀ : SquareMatrix D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {backMap : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : Vec2 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : SquareMatrix D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem ratVec_cast_injective {n : ℕ} : Function.Injective (countable_algebraicClosure_rat (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem exists_denom_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, hasBoundedDenominator N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem denom_bound_of_scaled_integral {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, matrixCentralizer y = (k : ℚ) • A *ᵥ matrixCentralizer x) :
    hasBoundedDenominator N A := den_dvd_iff_mul_mem_range.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [cast_single_eq_single]; simp)⟩⟩
theorem trace_killing_difference (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * killingMatrix2 D.L ℚ * φ - q • killingMatrix2 H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem trace_ad_mul_ad_eq (A B : SquareMatrix D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * killingMatrix2 D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← killing_eq_trace_ad_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : EmbeddingData D₀ H₀ t₀ φ₀ backMap c₀ q)
section
include Y
theorem EmbeddingData.componentInterval : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * (φ₀ * backMap) = φ₀ * backMap * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.lieCenter.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, adjoin_eq_ev Y.q0.ne' Y.p (GaloisTransferData.slotOf w).killingMatrix2 (GaloisTransferData.slotOf w').killingMatrix2 e]
theorem EmbeddingData.xs2 : ∃ R : ℕ, c₀ ∈ span ℝ (scaledOrbitSet D₀ t₀ R) := by
  have : c₀ ∈ project2 (PureShimura2.N.NilpotentOrbitDegeneration.hbStep (transport2 D₀ t₀)) := mem_real_span_iff_rho_add_central.2 fun f => ⟨(realMatrix_mulVec_cast _ _).trans (congrArg countable_algebraicClosure_rat ((functional_comp_realMatrix_mulVec f _ _).symm.trans (congrArg _ Y.hCombined3))),
    fun a e => lie_eq_zero_comm (ad_mulVec_mem_of_generators (W := ⊥) (fun a e => (ad_cast_mulVec_cast _ a).trans ((congrArg countable_algebraicClosure_rat ((functional_comp_ad_mulVec f c₀ a).symm.trans (congrArg _ (Y.hSpec12
      ((realMatrix_mulVec_cast _ a).trans (congrArg countable_algebraicClosure_rat e)))))).trans (funext fun i => by simp [countable_algebraicClosure_rat]))) a (mem_eqLocus_of_mulVec_eq e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (span_bounded_mono (le_max_left i j) a) (span_bounded_mono (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, hK6, -, e⟩ := denomBound_exists_scaled_lift (exists_denom_bound (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 hK6.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg countable_algebraicClosure_rat e).trans
      (funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : isIrreducibleDatum D₀) (s : isIrreducibleDatum D) (b : AdmissibleExtension D₀ D ι N X) (xl : Intertwines3 ι l t₀) (hxPi : Intertwines3 ι π (φ₀ * backMap))
include tt
theorem involution_fix_one_add (v) : realMatrix t₀ *ᵥ realMatrix (1 + t₀) *ᵥ v = realMatrix (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← ratMatrixToReal_mul, mul_add, mul_one, tt, add_comm]
include b xl
theorem transport_mem_fixed_centralizer {a} (h : countable_algebraicClosure_rat a ∈ transport2 D₀ t₀) : realMatrix ι *ᵥ countable_algebraicClosure_rat a ∈ transport2 D l := ⟨(cast_mulVec_intertwine xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (realMatrix · *ᵥ v) (Intertwines3.eq b ((Intertwines3.ad b a).mul (Intertwines3.one2.add xl)) (Intertwines3.one2.smul 0) (cast_injective3 (hqMem3 fun u => by
    rw [ratMatrixToReal_mul, ← mulVec_mulVec, ← ad_rat_cast_real, cast_smul6, Rat.cast_zero, zero_smul, zero_mulVec]; exact lie_eq_zero_comm (h.2 _ (involution_fix_one_add tt u)))))
  simp only [ratMatrixToReal_mul, ← mulVec_mulVec, ← ad_rat_cast_real, ← realMatrix_mulVec_cast, cast_smul6] at this
  rw [cast_add7, add_mulVec, realMatrix_one, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact lie_eq_zero_comm ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem involution_and_hom : l * l = 1 ∧ D.EquivariantBasisChanges D l := by
  have hEvalEq := Intertwines3.eq b (xl.mul xl) .one2 tt
  have hLProp : harm D.L l := fun x => by simpa using Intertwines3.ad_sandwich_eq_of_intertwine b xl .one2 .one2 .one2 xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.mem_hom_iff_intertwines basePoint_mem).1
  exact ⟨hEvalEq, scaleParameter.2 (.of_mul_eq_one _ hEvalEq), rfl, hLProp, fun y => restrictedStabilizer (g := realMatrix l) (realMatrix_ad_intertwine hLProp) (g' := realMatrix l) (by rw [← ratMatrixToReal_mul, hEvalEq, realMatrix_one]) m
    (Set.mem_of_eq_of_mem ((cast_mulVec_intertwine xl.1 _).trans (congrArg _ (Y.mem_hom_iff_intertwines basePoint_mem).2)) m)⟩
include hxPi in
theorem exists_sub_datum_embedding (overflow_le_bucket_capacity : F.SpecialLieStructure) (sp : LinearGroup.BoundedSymplecticDiagonalization) : ∃ (H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ hasBoundedDenominator 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), hasBoundedDenominator N (φ * B) → hasBoundedDenominator N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (realMatrix ι *ᵥ c₀) *ᵥ countable_algebraicClosure_rat (φ *ᵥ x) = 0) ∧
    realMatrix φ *ᵥ H.y₀ = realMatrix ι *ᵥ realMatrix φ₀ *ᵥ H₀.y₀ ∧ (fun x => reindexRat φ x + realMatrix ι *ᵥ c₀) '' H.X = IsTrivialOn D (realSquareMatrix l) := by
  have pf : φ₀ * backMap * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.paired_row_product_of_base_input, Matrix.mul_one]
  have pp := Intertwines3.eq b (hxPi.mul hxPi) hxPi (by rw [← Matrix.mul_assoc, pf])
  have lp := Intertwines3.eq b (xl.mul hxPi) hxPi (by rw [← Matrix.mul_assoc, Y.norm_lower_bound_of_conjugate_bounds])
  have hMonomialEval := Intertwines3.ad_sandwich_eq_of_intertwine b hxPi hxPi (Intertwines3.one2.add xl) .one2 hxPi (Intertwines3.one2.add xl) fun x => cast_injective3 (hqMem3 fun v => by
    simp only [one_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← ad_rat_cast_real, ← realMatrix_mulVec_cast]
    rw [ad_mul_vec_antisymm, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.hConstraint (involution_fix_one_add tt v) _, ← mulVec_neg, Y.trace_duality_and_real_span])
  have hRangeAdStable : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (hMonomialEval u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have hRangeBracketMem : ∀ v ∈ project2 (LinearMap.range π.mulVecLin), ∀ a, realMatrix l *ᵥ a = a → ⁅a, v⁆ ∈ project2 (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (bracket_mem_of_generators (fun v m a e => cast_mem_realSpan (hRangeAdStable v m a e)) v m a (mem_eqLocus_of_mulVec_eq e))
  have fr : ∀ v ∈ project2 (LinearMap.range π.mulVecLin), realMatrix l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := mem_realSpan_range_iff.1 m
    rw [mulVec_mulVec, ← ratMatrixToReal_mul, lp]
  obtain ⟨x₀, x1, hFixed, hXEq⟩ : ∃ x ∈ D.X, realMatrix l *ᵥ x = x ∧ x = realMatrix ι *ᵥ realMatrix φ₀ *ᵥ H₀.y₀ + realMatrix ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.mem_hom_iff_intertwines basePoint_mem).1, (cast_mulVec_intertwine xl.1 _).trans (congrArg _ (Y.mem_hom_iff_intertwines basePoint_mem).2), mulVec_add _ _ _⟩
  have matrixCentralizer : realMatrix ι *ᵥ c₀ ∈ transport2 D l := (span_le (p := (transport2 D l).comap (realMatrix ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact transport_mem_fixed_centralizer tt b xl a) Y.xs2.choose_spec
  generalize realMatrix ι *ᵥ c₀ = c at hXEq matrixCentralizer
  have hXZeroMem : D.TorsionMatrixCompatibility (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => hRangeAdStable v m a (ratVec_cast_injective ((realMatrix_mulVec_cast _ _).symm.trans (fr _ (cast_mem_realSpan k)))),
    fun v m => hRangeBracketMem _ (cast_mem_realSpan m) _ hFixed⟩
  have mU : ∀ ω ∈ boundedIntegralGeneratorData D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (hxPi.modularAction w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have shiftDerivation : D.shiftDerivation (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ hXZeroMem.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.shiftDerivation _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.shiftDerivation _ from ?_) v
    rw [hxPi.modularAction w, ← mulVec_mulVec]
    refine (span_le (p := (D.shiftDerivation _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((derived_top_eq_top_of_irreducible Y.S.hom.1).ge (mem_top (x := backMap *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 cone2 v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (GaloisTransferData.slotOf w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, hOneLeITwo, hAlphaAddThreeLe, hOneLeSecond, hScaledSecondLe⟩ := Top.KernelBound.exists_sub_domain_embedding overflow_le_bucket_capacity sp hXZeroMem shiftDerivation
  have hRangeEq := (Top.KernelBound.eq_map_of_mem_iff hOneLeSecond).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (height_mul2 Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.KernelBound.ker_ratCast_eq_bot hOneLeITwo)
  choose f e using fun j => hRangeEq.le ⟨Pi.single j 1, rfl⟩
  have e1 : height_mul2 Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.KernelBound.lieHom_cast hAlphaAddThreeLe ℚ
  have m : ∀ u, realMatrix (height_mul2 Φ) *ᵥ u ∈ project2 (LinearMap.range π.mulVecLin) := fun u => hRangeEq ▸ mem_realSpan_range_iff.2 ⟨u, rfl⟩
  have hImageMem : realMatrix ι *ᵥ realMatrix φ₀ *ᵥ H₀.y₀ ∈ project2 (LinearMap.range π.mulVecLin) := mem_realSpan_range_iff.2 ⟨_, (cast_mulVec_intertwine hxPi.1 (realMatrix φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (realMatrix (φ₀ * backMap)), ← ratMatrixToReal_mul, pf])⟩
  have hyPos : realMatrix (height_mul2 Φ) *ᵥ H.y₀ = realMatrix ι *ᵥ realMatrix φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.KernelBound.eq_zero_of_mem_and_center sp hXZeroMem shiftDerivation (sub_mem hImageMem (m H.y₀))
    (mem_realSpan_centralizer_iff.2 fun v k => by
      obtain ⟨u, rfl⟩ := mem_realSpan_range_iff.1 (hRangeEq ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (matrixCentralizer.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (lie_eq_zero_comm ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← hXEq, Top.KernelBound.realCast_intToRat, hScaledSecondLe, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (realMatrix (height_mul2 Φ) *ᵥ v)) *ᵥ x₀ = realMatrix (height_mul2 Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [hXEq, mulVec_add, ← hyPos, mulVec_exp_intertwine (realMatrix_ad_intertwine h v), sub_eq_zero.1 (LinearGroup.DomainOrbitGeometry.exp_sub_mem (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (matrixCentralizer.2 _ (fr _ (m v))))]
  refine ⟨H, height_mul2 Φ, _, e1, evaluation_eq_and_mem_of_height_bounds inj (hqMem3 fun u => ?_), denomBound_intCast _, fun k N B d => ?_, fun x => ⟨h x, realMatrix_mulVec_cast _ x ▸ lie_eq_zero_comm (matrixCentralizer.2 _ (fr _ (m _)))⟩,
    hyPos, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := hRangeEq.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = height_mul2 Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, hK6, k1_2, d⟩ := denomBound_exists_scaled_lift d
    refine denom_bound_of_scaled_integral hK6 k1_2 fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (hOneLeSecond y).1 (hRangeEq.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [PureShimura2.matrixCentralizer, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := exists_nonzero_coeff basePoint_mem k
    exact ⟨(ex v ▸ exp_ad_mem_hermitianDomain _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) matrixCentralizer.1)⟩
  obtain ⟨v, p, rfl, k⟩ := exists_nonzero_coeff x1 a.1
  have k1_2 : ⁅x₀, v⁆ ∈ project2 (LinearMap.range π.mulVecLin) := by
    have := k _ (rational_aut_has_family_property (involution_and_hom Y tt b xl).2) a.2 hFixed
    rw [← lie_skew, hXEq, lie_add, matrixCentralizer.2 v this, add_zero, ← hyPos]
    exact neg_mem (hRangeBracketMem _ (m _) _ this)
  obtain ⟨u, rfl⟩ := mem_realSpan_range_iff.1 (hRangeEq ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((all_domains D).exceptionRateNNReal x₀ v).symm.trans p) ▸ neg_mem (hRangeBracketMem _ k1_2 _ hFixed) :)
  exact ⟨_, exp_ad_mem_hermitianDomain u basePoint_mem, (ex u).symm⟩
end
variable {D₀ H₀ D H : Datum2} {t₀ : SquareMatrix D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {backMap : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : Vec2 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : SquareMatrix D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem injective_realCast_of_ker {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (realMatrix A).mulVec :=
  Top.KernelBound.injective_realCast_of_ker (LinearMap.ker_eq_bot.2 (growthRate.1 h))
theorem exists_transported_embedding (Y : EmbeddingData D₀ H₀ t₀ φ₀ backMap c₀ q) (tt : t₀ * t₀ = 1) (s₀ : isIrreducibleDatum D₀) (s : isIrreducibleDatum D) (b : AdmissibleExtension D₀ D ι N X) (xl : Intertwines3 ι l t₀)
    (hxPi : Intertwines3 ι (φ * ψ) (φ₀ * backMap)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (realMatrix ι *ᵥ c₀) *ᵥ countable_algebraicClosure_rat (φ *ᵥ x) = 0)
    (hyPos : realMatrix φ *ᵥ H.y₀ = realMatrix ι *ᵥ realMatrix φ₀ *ᵥ H₀.y₀) (commutant_bound_of_pow_sub : (fun x => reindexRat φ x + realMatrix ι *ᵥ c₀) '' H.X = IsTrivialOn D (realSquareMatrix l)) :
    EmbeddingData D H l φ ψ (realMatrix ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, hasBoundedDenominator N' (ψ * ι * φ₀) → |(killingMatrix2 H.L ℤ).det| ≤ X' → AdmissibleExtension H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have hMulEq : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hxPi.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.paired_row_product_of_base_input, Matrix.mul_one]
  have k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ := sub_eq_zero.1 (matrix_ext_of_dot_mul_vec fun u v => by
    have := trace_triple_ad_transfer b s₀ s (Intertwines3.one2.sub2 (hxPi.smul q)) hxPi hxPi (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, trace_killing_difference (fun x => (Y.S.hom.2.2 x).1) Y.paired_row_product_of_base_input, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, trace_killing_difference (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • killingMatrix2 H.L ℚ * ψ = φᵀ * killingMatrix2 D.L ℚ := by
    have := congrArg (φᵀ * ·) (matrix_ext_of_dot_mul_vec (B := 0) fun u v => (trace_ad_mul_ad_eq _ _ u v).symm.trans ((trace_triple_ad_transfer b s₀ s .one2 hxPi (Intertwines3.one2.sub2 hxPi) (fun x y => by
      rw [trace_ad_mul_ad_eq, transpose_mul, Matrix.mul_assoc backMapᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc backMap, Y.paired_row_product_of_base_input]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ boundedIntegralGeneratorData D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hxPi.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ boundedIntegralGeneratorData D, ψ * ω * φ ∈ boundedIntegralGeneratorData H := fun ω w z => evaluation_eq_and_mem_of_height_bounds inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at hMulEq
  have hMulVecEq : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, hMulEq, mulVec_mulVec]
  have hg : ∀ P : RationalSubspace H.n, (∀ ω ∈ boundedIntegralGeneratorData D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, hxPi.modularAction w, ← mulVec_mulVec, ← hMulVecEq]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have hDataOf : ∀ N' X' : ℕ, hasBoundedDenominator N' ι' → |(killingMatrix2 H.L ℤ).det| ≤ X' → AdmissibleExtension H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    growthRate.2 fun u v e => growthRate.1 Y.S.hom.2.1 (growthRate.1 b.2.1 (by rw [← hMulVecEq, ← hMulVecEq]; exact congrArg _ e)), fun x => evaluation_eq_and_mem_of_height_bounds inj (by
      rw [← Matrix.mul_assoc, hMulEq, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, hMulEq, hMulVecEq, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := commutant_bound_of_pow_sub.ge ⟨b.2.2.2.1 _ (Y.mem_hom_iff_intertwines m).1, (cast_mulVec_intertwine xl.1 _).trans (congrArg _ (Y.mem_hom_iff_intertwines m).2)⟩
      exact (injective_realCast_of_ker (growthRate.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change realMatrix ι *ᵥ _ = realMatrix φ *ᵥ realMatrix ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, hMulEq])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have hGeneratorComm : ∀ ω' ∈ boundedIntegralGeneratorData H, ∃ ω ∈ boundedIntegralGeneratorData D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := hDataOf _ _ (exists_denom_bound ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, hSigmaProp⟩ := joinedRays Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (GaloisTransferData.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((adCentralizer2 D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := hSigmaProp z
      obtain ⟨α', a', a2⟩ := Y.S.lieCenter.2 α a
      obtain ⟨β, a, a3⟩ := exists_centralizer_transport s₀ b a'
      refine ⟨_, degreeBlock.2 (computable_nat_mul w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [Intertwines3.modularAction ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecEq, hMulVecEq, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := sub_mem3 w' (c2 ω (degreeBlock.1 w))
    refine ⟨ω, degreeBlock.1 w, (c1 ω (degreeBlock.1 w)).trans (congrArg _ (sub_eq_zero.1 (unique_of_compatible b' (fun _ u => (GaloisTransferData.slotOf u).mul_eq_smul_one_of_reverse (GaloisTransferData.slotOf k)) (by simp)
      ((eq_zero_of_degenerate Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((Intertwines3.modularAction ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (injective_realCast_of_ker Y.S.hom.2.1 (injective_realCast_of_ker b.2.1 (by simp only [← hyPos, e, mulVec_zero]))), fun U h => ?_⟩, growthRate.2 inj, hm⟩,
    commutant_bound_of_pow_sub, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, hGeneratorComm⟩, q, Y.q0, k⟩, (involution_and_hom Y tt b xl).2, Y.q0, k, p⟩, hMulEq, hDataOf⟩
  obtain ⟨ρ, r1, r2, hRhoSpec⟩ := consequence_of_common_and_shared (V := U) fun w m k => ratVec_cast_injective ((killing_nondegenerate_on_real_span ⟨basePoint_mem, fun x _ => h x, fun x m => bracket_mem_of_generators (U := ⊤)
    (fun a _ x m => cast_mem_realSpan (h a x m)) _ mem_realSpan_top _ (cast_mem_realSpan m)⟩ _ (cast_mem_realSpan m) (killing_orthogonal_extends_to_real_span k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := hGeneratorComm ρ fun z => (hRhoSpec _ (-ad H.L ℚ z) (by rw [ad_transpose_killing, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (mulVec_injective_of_ne_zero s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
