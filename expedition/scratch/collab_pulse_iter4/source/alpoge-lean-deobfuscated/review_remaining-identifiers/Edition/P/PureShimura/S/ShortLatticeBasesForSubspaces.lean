/- Reading edition
Defines subspaces spanned by integral vectors of bounded quadratic size, shows such spans
have short independent integral bases near a given vector, and assembles cell eigenspace
bounds.
-/

import P.PureShimura.B.BoundedKernelBasesForReducedPoints
import P.PureShimura.W.WeightFiltrationOfSplitSl2

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
open N.A (weightFiltration7 HasIntegralEigenvalues ev mem_realSpan_adjoin ArithmeticComputability IsSplitGadget IsAdInvariant IsInvariantSubmodule)
open Module (finrank)
variable {n : ℕ} {D : Datum2} {x u E w h : Vec2 D.n ℝ} {P : IntGL D.n} {T : ℝ} {S : Submodule ℝ (Vec2 D.n ℝ)}

theorem exists_int_trace_of_lattice {f : Module.End ℝ (Vec2 D.n ℝ)} (k : ∀ v ∈ integralLattice3 D.n, f v ∈ integralLattice3 D.n) : ∃ m : ℤ, LinearMap.trace ℝ _ f = m := by
  choose m hm using fun i => basis_repr_int_of_mem_lattice (P := 1) (k _ (basis_mem_lattice (P := 1) i)) i
  exact ⟨∑ i, m i, by simp only [LinearMap.trace_eq_matrix_trace ℝ (coordinateVector2 1), trace, diag, LinearMap.toMatrix_apply, hm, Int.cast_sum]⟩

theorem consequence_of_common_and_shared (r : IsInvariantSubmodule (N.NilpotentOrbitDegeneration.rho2 D) S) : ∃ π : Module.End ℝ (Vec2 D.n ℝ), (∀ v ∈ integralLattice3 D.n, π v ∈ integralLattice3 D.n) ∧
    ∀ v, π v ∈ S ∧ (v ∈ S → π v = v) := by
  obtain ⟨S', c⟩ := S.exists_isCompl
  obtain ⟨q, hq⟩ : ∃ q : Vec2 D.n ℤ →ₗ[ℤ] Vec2 D.n ℝ, ∀ a, q a = 0 ↔ frameZeroSet a ∈ S :=
    ⟨((LinearMap.ofIsCompl c 0 S'.subtype).toAddMonoidHom.comp (castIntVecHom _)).toIntLinearMap, fun a => by
      obtain ⟨s, p, t, p', e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := frameZeroSet a)))
      show LinearMap.ofIsCompl c 0 S'.subtype (frameZeroSet a) = 0 ↔ _
      rw [← e, map_add, LinearMap.ofIsCompl_apply_left c ⟨s, p⟩, LinearMap.ofIsCompl_apply_right c ⟨t, p'⟩, add_mem_cancel_left p,
        LinearMap.zero_apply, zero_add]
      exact ⟨fun z => (show t = 0 from z) ▸ zero_mem _, fun z => Submodule.disjoint_def.1 c.1 t z p'⟩⟩
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨A, e⟩ : ∃ A : SquareMatrix D.n ℤ, ∀ a, A *ᵥ a = a - g (q.rangeRestrict a) :=
    ⟨LinearMap.toMatrix' (LinearMap.id - g ∘ₗ q.rangeRestrict), fun a => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩
  refine ⟨(A.map (Int.cast : ℤ → ℝ)).mulVecLin, fun _ => int_matrix_mulVec_mem_lattice A, fun v => ⟨?_, fun m =>
    (realSpan_le_iff (W := LinearMap.eqLocus _ LinearMap.id)).2 (fun b p => ?_) ((N.NilpotentOrbitDegeneration.rationalPart_eq_of_defined r).ge m)⟩⟩
  · rw [← (coordinateVector2 1).sum_repr v, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, basis_eq_cast_transpose_row, mulVecLin_apply, ← castVec_mulVec2, e]
    exact Submodule.smul_mem _ _ ((hq _).1 ((map_sub _ _ _).trans (sub_eq_zero.2
      (congrArg Subtype.val (LinearMap.congr_fun hg (q.rangeRestrict _))).symm)))
  · obtain ⟨B, k⟩ := denom_bound_iff_smul_mem_int_range (t := of fun i _ => b i) (q := ∏ i, (b i).den) fun i _ =>
      Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
    have k1_2 : frameZeroSet B.diag = ((∏ i, (b i).den : ℕ) : ℝ) • countable_algebraicClosure_rat b := funext fun i => (castIntVec_apply _ i).trans (congrFun₂ k i i)
    have k2 := castVec_mulVec2 A B.diag
    rw [e, show q.rangeRestrict B.diag = 0 from Subtype.ext ((hq _).2 (k1_2 ▸ S.smul_mem _ p)), map_zero, sub_zero, k1_2,
      mulVec_smul] at k2
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (b i).den_ne_zero)) k2).symm

variable (D) in
def SpannedByShortVectors (x : Vec2 D.n ℝ) (A : ℝ) (S : Submodule ℝ (Vec2 D.n ℝ)) : Prop :=
  ∃ s : Set (Vec2 D.n ℝ), (∀ v ∈ s, v ∈ integralLattice3 D.n ∧ 𝐐[D, x] v v ≤ A) ∧ S = Submodule.span ℝ s
theorem SpannedByShortVectors.mono {A B : ℝ} (g : SpannedByShortVectors D x A S) (l : A ≤ B) : SpannedByShortVectors D x B S :=
  g.imp fun _ a => ⟨fun v m => (a.1 v m).imp_right l.trans', a.2⟩
theorem SpannedByShortVectors.map (t : 2 ≤ T) {f : Module.End ℝ (Vec2 D.n ℝ)} {i j : ℕ} (g : SpannedByShortVectors D x (T ^ i) S)
    (k : ∀ v ∈ integralLattice3 D.n, f v ∈ integralLattice3 D.n ∧ 𝐐[D, x] (f v) (f v) ≤ T ^ j * 𝐐[D, x] v v) (N : ℕ) :
    SpannedByShortVectors D x (T ^ (i + j * N)) (S.map (f ^ N)) := by
  obtain ⟨s, a, rfl⟩ := g
  refine ⟨_, Set.forall_mem_image.2 fun v m => ?_, Submodule.map_span _ _⟩
  induction N with
  | zero => exact a v m
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨(k _ ih.1).1, (k _ ih.1).2.trans ((mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans_eq (by ring))⟩

def e3 (n : ℕ) : ℕ := 1 + (4 * n + 5 + hIdem4 n + 1 + 1) * n * 4
theorem gen {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ} (Z : SizeAtMost2 (killingBilin D) (twistTerm D x) (coordinateVector2 P) a ψ h γ) (B : BoundedSubdatumReduction D x P T) (l : D.n ≤ n)
    (R : IsSplitGadget (twistTerm D x) x E w) (i : HasIntegralEigenvalues w) (st : ∀ z ∈ weightFiltration6 (coordinateVector2 P) a 0, IsAdInvariant z (ev w 2)) (hPolyEv : IsInvariantSubmodule (N.NilpotentOrbitDegeneration.rho2 D) (ev w 2)) (m : ℤ) :
    SpannedByShortVectors D x (T ^ e3 n) (weightFiltration7 w m) := by
  have M := (all_domains D).cartanDecompositionPoint x B.1
  have C := Z.C
  have t := B.2.1
  obtain ⟨φ, r⟩ := N.NilpotentOrbitDegeneration.mem_roots_map_of_eval_eq_zero (D := D)
  choose π p1 p2 using fun m => consequence_of_common_and_shared (N.A.weightFiltration_stable M R i r (fun φ ψ u x z => (PrimeFiltrationFamily.killing_pairing_rat_cast_real _ _).trans (by
    rw [killing_symm, rational_functional_pairing, show killingBilin D (countable_algebraicClosure_rat (ψ ∘ u)) x = 0 from z, map_zero, Rat.cast_zero])) hPolyEv m)
  have hAmbientLe : weightFiltration6 (coordinateVector2 P) a 0 ≤ weightFiltration7 w 0 := fun z k => (N.A.mem_weightFiltration_zero_iff M R i).2 (st z k)
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin D.n), ∀ j, j ∈ s ↔ 0 ≤ a (some j) := ⟨Finset.univ.filter fun j => 0 ≤ a (some j), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j ∈ s, killingBilin D (coordinateVector2 P j) w • hDist7 P j := ⟨_, rfl⟩
  have u1 : u ∈ integralLattice3 D.n := hu ▸ sum_mem fun j k => int_smul_mem_lattice (by
    rw [N.A.killing_trace_formula M R i p2 (hAmbientLe (weightSubmodule_antitone ((hs j).1 k) (basis_mem_weightSubmodule_self j)))]
    exact exists_int_trace_of_lattice fun v q => bracket_mem_lattice (basis_mem_lattice j) (sub_mem (sub_mem (add_mem (add_mem (add_mem (p1 2 v q) (p1 1 v q)) (p1 0 v q))
      (p1 (-1) v q)) q) q)) (castIntVec_mem_lattice _)
  have hMemLevelOne : u - killingDet D • w ∈ weightFiltration6 (coordinateVector2 P) a 1 := by
    rw [N.A.smul_eq_sum_dual_basis C (killing_pairing_dual_vector (P := P)), ← Finset.sum_add_sum_compl s, hu, sub_add_cancel_left, neg_mem_iff]
    exact sum_mem fun j k => Submodule.smul_mem _ _ (weightSubmodule_antitone (by have := mt (hs j).2 (Finset.mem_compl.1 k); omega) (dual_vector_mem_filtration Z j))
  have expMap := (R.expMap M).trans ((hodge_self_le_dim (mem_periods_of_mem_domain B.1)).trans (natCast_le_pow2 l t))
  have hNegFourSqLe : (-4) ^ 2 ≤ T ^ 4 := by linarith [pow_le_pow_left₀ zero_le_two t 4]
  have hQuadBound : 𝐐[D, x] w w ≤ T ^ (4 + (n + n)) := by
    rw [R.eq, cartanForm_smul]
    exact mul_le_pow_add5 t hNegFourSqLe ((C.weightedProductSum _ _).trans (mul_le_pow_add5 t expMap ((C.cartanForm_theta_invariant _ _).trans_le expMap) (C.nonneg8 _))) (C.nonneg8 _)
  have hQuadLe4 : 𝐐[D, x] u u ≤ T ^ (4 * n + 5 + hIdem4 n) := hu ▸ (C.cartanForm_sum_le_card_sq fun j _ => (cartanForm_smul _ _).trans_le (mul_le_pow_add5 t ((C.sq_le_mul_self _ _).trans
    (mul_le_pow_add5 t (B.one2 j) hQuadBound (C.nonneg8 _))) ((B.dualValuation l).2 j) (C.nonneg8 _))).trans ((mul_le_pow_add5 t (sq_le_pow_double t (Nat.cast_nonneg _)
      (natCast_le_pow2 ((Finset.card_le_univ s).trans ((Fintype.card_fin _).trans_le l)) t)) le_rfl (by positivity)).trans (pow_le_pow_of_le6 t (by omega)))
  obtain ⟨v1, v2, -⟩ := N.A.weightFiltration_bounds M R i
  have top : SpannedByShortVectors D x (T ^ 1) ⊤ := ⟨_, Set.forall_mem_range.2 fun j => ⟨basis_mem_lattice j, B.one2 j⟩, (coordinateVector2 P).span_eq.symm⟩
  have step : ∀ k : ℕ, k ≤ 4 → SpannedByShortVectors D x (T ^ (1 + (4 * n + 5 + hIdem4 n + 1 + 1) * n * k)) (weightFiltration7 w (k - 2)) := fun k q => by
    induction k with
    | zero => exact (v2 ((0 : ℕ) - 2) (by norm_num)).symm ▸ top
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) - 2 = k - 2 + 1 by omega, (N.A.weightFiltration_filtered_dual M R i).1.commutant_bound_of_pow_sub (N.A.weightFiltration_contracts i) killing_det_ne_zero4 (hAmbientLe (weightSubmodule_antitone zero_le_one hMemLevelOne))
        (Z.F.empty2 fun b v m => weightSubmodule_antitone (add_comm b 1).le (Z.F.monoElt _ _ _ hMemLevelOne _ m)), add_sub_cancel]
      refine ((ih (by omega)).map t (j := 4 * n + 5 + hIdem4 n + 1 + 1) (fun v m => ?_) _).mono (pow_le_pow_of_le6 t ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LieAlgebra.ad_apply]
        refine ⟨sub_mem (bracket_mem_lattice u1 m) (int_smul_mem_lattice ⟨(k - 2) * (killingMatrix2 D.L ℤ).det, by rw [Int.cast_mul, killingDet]⟩ m), (C.norm_sub_le3 _ _).trans ?_⟩
        have hKLeFour : (k : ℝ) ≤ 4 := by exact_mod_cast k.le_succ.trans q
        have d := add_bound t hQuadLe4 (((mul_pow ((k - 2 : ℤ) : ℝ) _ 2).trans_le (mul_le_pow_add5 t (le_trans (by
          push_cast; nlinarith [k.cast_nonneg (α := ℝ)]) hNegFourSqLe) (B.dualValuation l).1 (sq_nonneg _))).trans (pow_le_pow_of_le6 t (by omega)))
        rw [cartanForm_smul]
        linarith [mul_le_mul_of_nonneg_right (add_bound t d d) (C.nonneg8 v), C.weightedProductSum u v]
      · rw [Module.finrank_fin_fun, mul_add_one, add_assoc 1]
        gcongr
  rcases (by omega : 3 ≤ m ∨ m ≤ -2 ∨ (m + 2).toNat ≤ 4 ∧ m = (m + 2).toNat - 2) with q | q | ⟨q, e⟩
  · exact ⟨∅, by simp, (v1 m q).trans Submodule.span_empty.symm⟩
  · exact v2 m q ▸ top.mono (pow_le_pow_of_le6 t (Nat.le_add_right _ _))
  · rw [e]
    exact (step _ q).mono (pow_le_pow_of_le6 t (by rw [e3]; gcongr))

theorem exists_short_basis (m : x ∈ D.X) (l : D.n ≤ n) (t : 2 ≤ T) {e : ℕ} (g : SpannedByShortVectors D x (T ^ e) S) (k : u ∈ S) : ∃ (m : ℕ) (N : Fin m → Vec2 D.n ℤ),
    LinearIndependent ℤ N ∧ S = Submodule.span ℝ (Set.range fun j => frameZeroSet (N j)) ∧
      ∀ j, 𝐐[D, x] (frameZeroSet (N j) - u) (frameZeroSet (N j) - u) ≤ T ^ (2 + (n + n + e) + 1 + 1) := by
  obtain ⟨s, a, rfl⟩ := g
  obtain ⟨f, f1, f2, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  obtain ⟨μ, b⟩ := exists_int_combination_form_le m (fun j => (a _ (f1 j)).2) (Submodule.smul_mem _ (2 : ℝ)⁻¹ (f2.ge k))
  choose N hN using fun j => add_mem (int_smul_mem_lattice (c := 2) ⟨2, by norm_num⟩ (sum_mem (t := Finset.univ) fun i _ =>
    int_smul_mem_lattice ⟨μ i, rfl⟩ (a _ (f1 i)).1)) (a _ (f1 j)).1
  replace hN : ∀ j, frameZeroSet (N j) = _ := hN
  have li : LinearIndependent ℝ fun j => frameZeroSet (N j) := Fintype.linearIndependent_iff.2 fun g z => by
    have k1_2 := Fintype.linearIndependent_iff.1 hSpanEq (fun i => (∑ j, g j) * (2 * μ i) + g i) (by
      simpa only [hN, smul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul] using z)
    have k2 : (∑ j, g j) * ((2 * ∑ i, μ i + 1 : ℤ) : ℝ) = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => k1_2 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      push_cast
      linarith
    simpa only [(mul_eq_zero.1 k2).resolve_right (Int.cast_ne_zero.2 (by omega)), zero_mul, zero_add] using k1_2
  have C := height_bound_of_offdiag m
  refine ⟨_, N, .of_comp (castIntVecHom _).toIntLinearMap (li.restrict_scalars' ℤ), (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card li).trans (Fintype.card_fin _))).symm, fun j => ?_⟩
  · rw [hN]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (f1 i))))
      (Submodule.subset_span (f1 j))
  · have d := add_bound t (mul_le_pow_add5 t (pow_le_pow_left₀ zero_le_two t 2) (b.trans (mul_le_pow_add5 t (sq_le_pow_double t (Nat.cast_nonneg _) (natCast_le_pow2 ((Fintype.card_fin _).trans_le
      ((Submodule.finrank_le _).trans ((Module.finrank_fin_fun ℝ).trans_le l))) t)) le_rfl (by positivity))) (C.nonneg8 _))
      ((a _ (f1 j)).2.trans (pow_le_pow_of_le6 t (by omega)))
    rw [hN, show (2 : ℝ) • ∑ i, (μ i : ℝ) • f i + f j - u = (2 : ℝ) • (∑ i, (μ i : ℝ) • f i - (2 : ℝ)⁻¹ • u) + f j by module]
    refine (C.norm_add_le6 _ _).trans ?_
    rw [cartanForm_smul]
    linarith [add_bound t d d]

def mkNilpotentConeData {W : ℤ → Submodule ℝ (Vec2 D.n ℝ)} (m0 : x ∈ D.X) (R : IsSplitGadget (twistTerm D x) x E w) (F : TriBits W) (F' : Dual (killingBilin D) W)
    (st : ∀ z ∈ W 0, IsAdInvariant z (ev w 2)) {m : ℕ} {ν : Fin m → Vec2 D.n ℤ} (li : LinearIndependent ℤ ν)
    (hN : ∀ j, frameZeroSet (ν j) ∈ ArithmeticComputability (killingBilin D) (twistTerm D x) x w 0) : D.NilpotentConeData :=
  ⟨m, ν, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, li, N.NilpotentOrbitDegeneration.stabilizer_proj_eq_of_cond_indep (all_domains D) m0 R hN,
    ((all_domains D).curve_point_gives_solution m0 R F F' st).elim fun _ hWitnessSpec => N.NilpotentOrbitDegeneration.scaled_adjoint_product_nonneg (all_domains D) m0 R hN hWitnessSpec N.MatrixExponential.exp_properties, 0, fun _ _ _ h => h.elim⟩

theorem cell_eigenspace_bounds : cellEigenspaceBounds := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + e3 n) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g hGCond => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := exists_reduction_data2 g
  have M := (all_domains D).cartanDecompositionPoint x B.1
  have C := Z.C
  have t := B.2.1
  have hCLogPos := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.NilpotentOrbitDegeneration.mem_roots_map_of_eval_eq_zero (D := D)
  obtain ⟨_, e, b, -, O, F, -, hBaseCond, hBaseBound, hBaseAux⟩ := (all_domains D).eventual_base_mem r Z.F Z.D
    (fun b => reduce_integer_eq (P := P) a b ▸ fun φ _ m => cast_mem_realSpan (mem_real_span_iff_rho_add_central.1 m φ)) B.1
  obtain ⟨st, hPolyEv⟩ := hBaseAux Finset.univ (by simp)
  have R := O.degree_blockSum_ge M F Finset.univ
  have hPairIndep := F.hPairIndep Finset.univ
  have e1 : ∑ i, e i ∈ weightFiltration6 (coordinateVector2 P) a 1 := sum_mem fun i _ => weightSubmodule_antitone (hBaseCond i).1 (hBaseCond i).2.2.1
  replace hBaseBound := hBaseBound.1
  rw [Finset.sum_add_distrib, ← map_sum] at hBaseBound
  generalize ∑ i, e i = E, N.A.Frame2.corootSum e (twistTerm D x ∘ e) Finset.univ = w at R hPairIndep st hPolyEv e1 hBaseBound
  have hScaleKappa : ∀ j, twistTerm D x (κ j) = -κ j := fun j => mem_lie_pp_iff.1 (hGCond.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.exists_ad_eigenvector_decomp M (τ := τ) hScaleKappa (fun j => by
    have := (hGCond.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) hGCond.kernel_iff_of_simple_factors
  rw [← hGCond.sum] at f1 f2
  have key : ∀ g, N.isAutomorphismMatrix D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.unique_of_compatible C Z.F Z.D ?_ e1 (Z.hPrimeCase hCLogPos ?_) hBaseBound
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.scaled_adjoint_product_nonneg (by rw [← mulVec_smul, ← (f1 j).1, lie_bracket_preserved u, q]) (hGCond.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [lie_bracket_preserved u, q, mulVec_zero, mulVec_sub, mulVec_add, ← cartan_involution_equivariant u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, twistTerm D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact isOdd_iff_ad_sq.1 p
  have killingBilin : twistTerm D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, hScaleKappa, Finset.sum_neg_distrib]
  have e2 : E - twistTerm D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have lie_sub_eq_zero := (R.lie_sub_eq_zero M (mem_realSpan_adjoin.2 R.top)).2
    have l1 := congrArg (twistTerm D x) lie_sub_eq_zero
    have hSqRelation := sq _ killingBilin
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, lie_sub_eq_zero, l1] at hSqRelation
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • hSqRelation
  have G := gen Z B l R hPairIndep st hPolyEv
  have hMemEigTwoIff : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [mem_realSpan_adjoin, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, hNuBound⟩ := exists_short_basis B.1 l t ((N.A.weightFiltration_bounds M R hPairIndep).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (mem_realSpan_adjoin.2 R.top))
  rw [← hδ] at hNuBound
  have hBasisEstimate := (hodge_self_le_dim (mem_periods_of_mem_domain B.1)).trans (natCast_le_pow2 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, frameZeroSet (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (mul_le_pow_add5 t t2 (mul_le_pow_add5 t (hNuBound j) hBasisEstimate (C.nonneg8 _)) (mul_nonneg (C.nonneg8 _) (C.nonneg8 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have hNuQuadBound : ∀ j, 𝐐[D, x] (frameZeroSet (ν j)) (frameZeroSet (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := add_bound t (i := 2 * δ + 3 * n + 8) ((hNuBound j).trans (pow_le_pow_of_le6 t (by omega))) ((mul_le_pow_add5 t (mul_le_pow_add5 t t2 (sq_le_pow_double t p.le le_rfl) (sq_nonneg _))
      ((R.expMap M).trans hBasisEstimate) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))
    have := C.norm_add_le6 (frameZeroSet (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, cartanForm_smul, mul_pow, neg_sq] at this
    linarith [add_bound t d d]
  refine ⟨fun j => (Z.scaled_adjoint_product_nonneg (f1 j).1 (hGCond.pos j).1).2 fun z => (hGCond.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨mkNilpotentConeData B.1 R Z.F Z.D st li fun j => (N.A.mem_cone_of_close_to_E M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain B.1)).2 killingBilin⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using hGCond.binaryValuation 1, fun v => (hMemEigTwoIff v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (domainPairMatrix_eq_quadForm _ _).trans_le ((hNuQuadBound j).trans (pow_le_pow_of_le6 t (by omega)))⟩, fun α s0 u hMemLevelOne ⟨q, q0, hQCond, d⟩ hQuadLe4 u4 => ?_⟩
  · rw [← sq _ (hScaleKappa j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨frameZeroSet ⁻¹' S, fun v m => (domainPairMatrix_eq_quadForm _ _).trans_le ((s1 _ m).2.trans (pow_le_pow_of_le6 t (by omega))), (N.A.iSup_eigen_eq_weightFiltration_double hPairIndep μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := frameZeroSet) fun v m => (s1 v m).1]
  · have k1_2 := (hMemEigTwoIff E).1 (mem_realSpan_adjoin.2 R.top)
    have k2 := C.theta_eigen_neg killingBilin (k1_2.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, k1_2, k2, neg_one_smul, lie_neg, neg_neg]
  replace hQuadLe4 : realSquareMatrix α *ᵥ x = x := hQuadLe4
  have a1 := key _ u.1 hQuadLe4 u4
  have a2 : ∀ v, 𝐐[D, x] (v + realSquareMatrix α *ᵥ v) (v + realSquareMatrix α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := hodge_form_aut_invariant u.1 x v v
    rw [hQuadLe4] at this
    linarith [C.norm_add_le6 v (realSquareMatrix α *ᵥ v)]
  have a3 : realSquareMatrix α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, lie_bracket_preserved u.1, ← cartan_involution_equivariant u.1, hQuadLe4, a1]
  have hENeZero : E ≠ 0 := fun z => (hGCond.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have k1_2 := (hGCond.pos ⟨0, s0⟩).2.2.2
    have k2 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at k2
    replace k2 := k2.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (hGCond.kernel_iff_of_simple_factors ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at k1_2
    rw [← sq _ (hScaleKappa _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from k1_2, ← k2, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => hENeZero (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (mem_realSpan_adjoin.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (int_smul_mem_lattice (c := q) ⟨q, rfl⟩ (castIntVec_mem_lattice (ν j))) (cleared_rat_matrix_mulVec_mem d (castIntVec_mem_lattice (ν j)))
  replace hV : frameZeroSet V = (q : ℝ) • (frameZeroSet (ν j) + realSquareMatrix α *ᵥ frameZeroSet (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : frameZeroSet V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (mem_realSpan_adjoin.2 (by
    rw [← mulVec_smul, ← mem_realSpan_adjoin.1 (nm j), lie_bracket_preserved u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.mem_cone_of_close_to_E M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = frameZeroSet (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show frameZeroSet V - _ = (q : ℝ) • (z + realSquareMatrix α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, cartanForm_smul]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.nonneg8 x)) (sq_nonneg (q : ℝ))])
  refine ⟨mkNilpotentConeData B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 hENeZero
    ((congrArg frameZeroSet z).trans (map_zero (castIntVecHom _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show realSquareMatrix α *ᵥ frameZeroSet V = frameZeroSet V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← realSquareMatrix_mul2, hMemLevelOne, show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec, add_comm]
  have hVMemAmbient : frameZeroSet V ∈ weightFiltration6 (coordinateVector2 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.weightFiltration_filtered_dual M R hPairIndep).2 0 z).1
    ((N.A.mem_weightFiltration_zero_iff M R hPairIndep).2 (st z k)) _ (N.A.mem_weightFiltration_of_eigen (by norm_num) (mem_realSpan_adjoin.1 v1)))
  have hDown := down2 Z hVMemAmbient fun i k => (Z.gap_le_of_lt i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (frameZeroSet V) (frameZeroSet V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, cartanForm_smul]
    exact (mul_le_pow_add5 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 hQCond) 2) ((a2 _).trans (mul_le_pow_add5 t (i := 2) (by linarith) (hNuQuadBound j) (C.nonneg8 _)))
      (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at hDown
  refine le_trans ?_ (hDown.trans v6)
  rw [domainPairMatrix_eq_quadForm]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((height_bound_of_offdiag ((all_domains D).mem _ _ B.1)).nonneg8 _)

theorem cell_eigenspace_bounds_of_inputs : cellEigenspaceAssembly := fun _ _ => cell_eigenspace_bounds

end PureShimura2.SubdataAndModularForms.U
