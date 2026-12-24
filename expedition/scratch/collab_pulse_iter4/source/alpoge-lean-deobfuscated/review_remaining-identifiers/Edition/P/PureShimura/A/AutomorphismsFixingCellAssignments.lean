/- Reading edition
Shows that an automorphism matrix with bounded denominators fixing a point also fixes the
associated cell direction, and that such fixed matrices commute with the induced flow map.
-/

import P.PureShimura.I.IntegralLatticeKillingFormTools

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {T C : ℕ} {x y h : Vec2 D.n ℝ} {t : SquareMatrix D.n ℚ}

theorem mulVec_fix_of_cell_assignment (c : 3 ≤ C) (s : CellAssignment D T C y x h) (a : N.isAutomorphismMatrix D (realSquareMatrix t)) (d : hasBoundedDenominator T t) (e : realSquareMatrix t *ᵥ y = y) : realSquareMatrix t *ᵥ h = h := by
  obtain ⟨q, q0, cartanForm_map_one, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := exists_reduction_data2 s
  have S' := modularAction S B.1 (lie_self h)
  refine S'.perm_apply_eq_of_fixes_torsion (t := (realSquareMatrix t).mulVecLin) (aut_surjective_mulVec a) (lie_bracket_preserved a) (fun v => (cartan_involution_equivariant a _ v).symm.trans (congrArg (twistTerm D · _) e))
    fun i j l => by_contra fun z => ?_
  have k1_2 := (one_le_sq_of_int_ne_zero2 (killing_pairing_int_on_lattice (basis_mem_lattice (P := P) j) (cleared_rat_matrix_mulVec_mem d (basis_mem_lattice (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.sq_le_mul_self _ _)
  have k2 := hodge_form_aut_invariant a (expAdLinear D h x) (coordinateVector2 P i) (coordinateVector2 P i)
  have hPointwiseBound := fun i => (eq_of_points S (some i) (basis_mem_weightSubmodule_self i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.exists_nonzero_control_one_of_inv_ht (some i)
  have hSomeJBound := S.gap_le_of_lt (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast cartanForm_map_one
  have hExpProdCubeLeOne : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at k2
  rw [cartanForm_smul, k2] at k1_2
  replace k1_2 := k1_2.trans (mul_le_mul (hPointwiseBound j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (hPointwiseBound i) (S'.C.nonneg8 _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.nonneg8 _)) (by positivity))
  have hSquareMulBound := ((mul_le_mul_of_nonneg_right k1_2 (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) hExpProdCubeLeOne 2)
  nlinarith

theorem cell_fixing_statement_holds : cellRespectsInvolutions := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => mulVec_fix_of_cell_assignment c s a.1⟩

theorem eq_of_comp_equiv_symm_eq (h x : Vec2 D.n ℝ) : expAdLinear D (-h) (expAdLinear D h x) = x := by simpa only [neg_neg] using (all_domains D).inv (-h) x

theorem automorphism_fixes_flow_point {g : SquareMatrix D.n ℝ} (a : N.isAutomorphismMatrix D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ expAdLinear D h y = expAdLinear D h y :=
  (all_domains D).degree_closure_realization h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [lie_bracket_preserved a, e, m]) y k

theorem quadForm_le_scaled_of_spreadGain (s : CellAssignment D T C y x h) {Z : ℕ} (k : IsReduced2 D Z y) (v : Vec2 D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := exists_reduction_data2 s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine subgroup_bound_of_coset_cover S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have k1_2 := (one_le_quadForm_of_lattice k (basis_mem_lattice i) ((coordinateVector2 P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((eq_of_points S (some i) (basis_mem_weightSubmodule_self i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at k1_2
  linarith

theorem torsion_coset_definable_holds (u : cellCoverExists) : nearbyBoundedFixedPoint := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, cartanForm_map_one, hDown⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (rational_aut_has_family_property a).1
  have e := mulVec_fix_of_cell_assignment le_rfl S r ⟨q, q0, by omega, hDown⟩ m.2
  obtain ⟨P, b, ψ, -, K, hK⟩ := exists_reduction_data2 S
  refine ⟨x, ⟨K.1, ?_⟩, K.squareThickening (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := automorphism_fixes_flow_point (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [hK, eq_of_comp_equiv_symm_eq] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have hTLe : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have k1_2 := (quadForm_le_scaled_of_spreadGain S k y).trans (mul_le_pow_add5 Y (mul_le_pow_add5 Y (i := 1) (by rw [pow_one]; linarith) hTLe T.cast_nonneg)
    ((hodge_self_le_dim (mem_periods_of_mem_domain m.1)).trans (natCast_le_pow2 l Y)) ((height_bound_of_offdiag m.1).nonneg8 _))
  have k2 := add_bound Y k1_2 (((hodge_self_le_dim (mem_periods_of_mem_domain K.1)).trans (natCast_le_pow2 l Y)).trans (pow_le_pow_of_le6 Y (by omega)))
  rw [domainSeparation, domainPairMatrix_eq_quadForm]
  linarith [add_bound Y k2 k2, (height_bound_of_offdiag K.1).norm_sub_le3 y x]

theorem core_statement_holds : nearbyFixedPointAssembly := fun _ u _ => torsion_coset_definable_holds u

end PureShimura2.SubdataAndModularForms.U
