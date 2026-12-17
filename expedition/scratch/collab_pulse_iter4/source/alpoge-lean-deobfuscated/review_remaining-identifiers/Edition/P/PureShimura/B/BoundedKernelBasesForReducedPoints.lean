/- Reading edition
Uses integer kernel bases of polynomial size and the quadratic form at a reduced point to
build bounded generating vectors for kernels of linear maps, then assembles these into a
structural finiteness statement.
-/

import P.PureShimura.R.RationalMatrixCastsAndReductionCounting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
variable {n : ℕ} {D : Datum2} {x u : Vec2 D.n ℝ} {P : IntGL D.n} {T : ℝ}

theorem cast_dotProduct_eq (a b : Vec2 n ℤ) : ((a ⬝ᵥ b : ℤ) : ℝ) = frameZeroSet a ⬝ᵥ frameZeroSet b := by simp [dotProduct]
theorem row {F : Vec2 D.n ℝ →ₗ[ℝ] ℝ} {r : Vec2 D.n ℤ} (h : ∀ j, F (coordinateVector2 P j) = r j) (c : Vec2 D.n ℝ) : frameZeroSet r ⬝ᵥ c = F (hgZero2 ℝ P *ᵥ c) := by
  simp only [castMatrix_mulVec_eq_sum, map_sum, map_smul, h, dotProduct, castIntVec_apply, smul_eq_mul, mul_comm]
theorem exists_int_combination_form_le (m : x ∈ D.X) {ι : Type} [Fintype ι] {v : ι → Vec2 D.n ℝ} {A : ℝ} (h : ∀ j, 𝐐[D, x] (v j) (v j) ≤ A)
    (k : u ∈ Submodule.span ℝ (Set.range v)) : ∃ c : ι → ℤ,
      𝐐[D, x] (∑ j, (c j : ℝ) • v j - u) (∑ j, (c j : ℝ) • v j - u) ≤ Fintype.card ι ^ 2 * A := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 k
  refine ⟨fun j => ⌊t j⌋, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (height_bound_of_offdiag m).cartanForm_sum_le_card_sq fun j _ => ?_
  rw [← sub_smul, cartanForm_smul]
  exact (mul_le_of_le_one_left ((height_bound_of_offdiag m).nonneg8 _) (by nlinarith [Int.floor_le (t j), Int.lt_floor_add_one (t j)])).trans (h j)
theorem BoundedSubdatumReduction.abs_le_ceil_of_form_le (s : BoundedSubdatumReduction D x P T) (h : 𝐐[D, x] u u ≤ T) (i : Fin D.n) {m : ℤ} (e : killingBilin D (coordinateVector2 P i) u = m) : |m| ≤ ⌈T⌉₊ := by
  have k := abs_le.2 (abs_le_of_sq_le_sq' (((height_bound_of_offdiag s.1).sq_le_mul_self _ _).trans (mul_le_pow_add5 s.2.1 (s.one2 i) (h.trans_eq (pow_one T).symm)
    ((height_bound_of_offdiag s.1).nonneg8 _))) (by linarith [s.2.1]))
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil T)

variable (D) in
def BoundedKernelBasis (x : Vec2 D.n ℝ) (B : ℝ) {ι : Type} (A : ι → Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ) (v : Fin D.n → Vec2 D.n ℝ) : Prop :=
  (∀ j, v j ∈ integralLattice3 D.n ∧ 𝐐[D, x] (v j) (v j) ≤ B ∧ ∀ a, A a (v j) = 0) ∧
  (∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range v)) ∧ ((∀ u, (∀ a, A a u = 0) → killingBilin D u u = 0 → u = 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∀ a : Vec2 D.n ℤ, ∃ b : Vec2 D.n ℤ, (∀ i, A i (frameZeroSet b) = 0) ∧
      ∀ u, (∀ i, A i u = 0) → killingBilin D ((N : ℝ) • frameZeroSet a - frameZeroSet b) u = 0)

theorem exists_polynomial_bounded_kernel_basis (z : boundedIntegralKernelStatement) (n : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) x P (T : ℝ) (ι : Type) (A : ι → Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ), D.n ≤ n → BoundedSubdatumReduction D x P T →
    (∀ a i, A a (coordinateVector2 P i) ∈ integralLattice3 D.n ∧ 𝐐[D, x] (A a (coordinateVector2 P i)) (A a (coordinateVector2 P i)) ≤ T) → ∃ v, BoundedKernelBasis D x (T ^ c) A v := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic n).image c).bddAbove
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := height_bound_of_offdiag s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (pow_le_pow_of_le6 t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => killing_pairing_int_on_lattice (basis_mem_lattice (P := P) i) (h a j).1
  choose K hK using fun i j => killing_pairing_int_on_lattice (basis_mem_lattice (P := P) i) (basis_mem_lattice (P := P) j)
  have hOrthIff : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), frameZeroSet q ⬝ᵥ c = 0) ↔ ∀ a, A a (hgZero2 ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := killingBilin D (coordinateVector2 P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.auxNode (LinearMap.congr_fun ((coordinateVector2 P).ext (f₁ := (killingBilin D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have k1_2 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (hgZero2 ℝ P *ᵥ frameZeroSet c) = 0 := fun c => by
    simp only [← hOrthIff, ← cast_dotProduct_eq, Int.cast_eq_zero]
  have k2 : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ killingBilin D (hgZero2 ℝ P *ᵥ frameZeroSet a) (hgZero2 ℝ P *ᵥ frameZeroSet b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, cast_dotProduct_eq, row (P := P) (r := of K *ᵥ b) (F := (killingBilin D).flip (hgZero2 ℝ P *ᵥ frameZeroSet b)) fun i =>
      (row (hK i) _).symm.trans (cast_dotProduct_eq _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, hgZero2 ℝ P *ᵥ hgZero2 ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (cast_integral_matrix_inv_products P).1, one_mulVec]
  have e' : ∀ u, hgZero2 ℝ P⁻¹ *ᵥ hgZero2 ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (cast_integral_matrix_inv_products P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.abs_le_ceil_of_form_le (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => hgZero2 ℝ P *ᵥ frameZeroSet (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (hgZero2 ℝ P⁻¹ *ᵥ u) ((hOrthIff _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (hgZero2 ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → killingBilin D (hgZero2 ℝ P *ᵥ frameZeroSet w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (killingBilin D _))).2 (Set.range_subset_iff.2 fun j => (k2 _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨int_matrix_mulVec_mem_lattice _ (castIntVec_mem_lattice _), (quadratic_bound s.1 (P := P) fun i => mul_le_pow_add5 t ?_ (s.one2 i) (C.nonneg8 _)).trans
    (mul_le_pow_add5 t (sq_le_pow_double t (Nat.cast_nonneg _) (natCast_le_pow2 l t)) le_rfl (by positivity)), (k1_2 _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [basis_repr_eq_inv_mulVec, e', castIntVec_apply, ← sq_abs]
    exact sq_le_pow_double t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.abs_le_ceil_of_form_le (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => castIntVec_injective (by
      rw [← e' (frameZeroSet w), nd _ ((k1_2 w).1 a) (or w o _ ((k1_2 w).1 a)), mulVec_zero]
      exact (map_zero (castIntVecHom _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (pow_le_pow_of_le6 t (by omega))), fun a => ?_⟩
  obtain ⟨b, b1, hBSpec⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [castVec_mulVec2] using (k1_2 b).1 b1, fun u k => ?_⟩
  have := or _ hBSpec u k
  rwa [show frameZeroSet (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • frameZeroSet (P⁻¹.1 *ᵥ a) - frameZeroSet b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    castVec_mulVec2, e, ← castVec_mulVec2] at this

theorem nsmul_eq_zero_of_mem_kernel (z : boundedIntegralKernelStatement) (n j : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) x P (T : ℝ) (ι : Type) (A : ι → Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ), D.n ≤ n → BoundedSubdatumReduction D x P T →
    (∀ a i, A a (coordinateVector2 P i) ∈ integralLattice3 D.n ∧ 𝐐[D, x] (A a (coordinateVector2 P i)) (A a (coordinateVector2 P i)) ≤ T ^ (j + 1)) → ∃ v, BoundedKernelBasis D x (T ^ c) A v :=
  let ⟨c, h⟩ := exists_polynomial_bounded_kernel_basis z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩

theorem height_bound_of_coordinate_selection {B B' : ℝ} {w x' : Vec2 D.n ℝ} {c v : Fin D.n → Vec2 D.n ℝ} (m : x' ∈ D.X) (k1_2 : BoundedKernelBasis D x B (fun _ : Unit => N.A.ad w) c)
    (k2 : BoundedKernelBasis D x B' (fun j => N.A.ad (c j)) v) (e : ⁅w, x'⁆ = 0) (h : ∀ u : Vec2 D.n ℝ, ⁅w, u⁆ = 0 → ⁅x', u⁆ = 0) :
    D.sd x' = 0 ∧ ∃ N : ℕ, N ≤ B' ∧ D.KernelTestBounds x' N := by
  have C := height_bound_of_offdiag m
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (Vec2 D.n ℝ), ∀ u, u ∈ S ↔ ∀ j, N.A.ad (c j) u = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (c j)), fun u => by simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  have sk : ∀ {a b : Vec2 D.n ℝ}, ⁅a, b⁆ = 0 → ⁅b, a⁆ = 0 := fun q => by rw [← lie_skew, q, neg_zero]
  have a1 : ∀ u ∈ S, ∀ u' : Vec2 D.n ℝ, ⁅w, u'⁆ = 0 → ⁅u, u'⁆ = 0 := fun u a u' b =>
    (Submodule.span_le (p := LinearMap.ker (N.A.ad u))).2 (Set.range_subset_iff.2 fun j => sk ((hS u).1 a j)) (k1_2.2.1 u' fun _ => b)
  have a2 : ∀ a ∈ N.NilpotentOrbitDegeneration.hbStep S, ∀ b ∈ N.NilpotentOrbitDegeneration.hbStep S, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((ad_cast_mulVec_cast a b).symm.trans (a1 _ p _ (sk (a1 _ q w (lie_self w))))) i)
  have a3 : D.IsAdmissibleExtension (N.NilpotentOrbitDegeneration.hbStep S) x' := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := k2.1 j
    rw [← r] at q ⊢
    exact cast_mem_realSpan ((hS _).2 q)) (k2.2.1 x' fun j => sk (h _ ((k1_2.1 j).2.2 ())))⟩
  obtain ⟨N, n0, n1, q⟩ := k2.2.2 fun u a b => C.eq_zero_of_self_eq_zero (by
    rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, (all_domains D).exceptionRateNNReal, sk (a1 u ((hS u).2 a) _ e), lie_zero, smul_zero, add_zero, b, neg_zero])
  refine ⟨?_, N, n1, _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0, fun a => (q a).imp fun b r => ⟨(hS _).2 r.1, fun u p => ?_⟩⟩
  · rw [Datum2.sd, Datum2.hFinMod, Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := ad_sq_on_pp_eq_neg m a.2
    rw [show ad D.L ℝ x' *ᵥ u = 0 from sk (a1 u (realSpan_le_iff.2 (fun _ p => (sInf_le a3.2 : D.partner x' ≤ _) p) a.1) _ e), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  · have := r.2 _ ((hS _).1 p)
    rw [show (N : ℝ) • frameZeroSet a - frameZeroSet b = countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) from funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]] at this
    exact Rat.cast_eq_zero.1 ((PrimeFiltrationFamily.killing_pairing_rat_cast_real _ _).symm.trans this)

theorem rational_point_approximation_holds (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (Z : CharacterizationStatement) : fixedPointRationalApprox := fun n => by
  obtain ⟨c, w⟩ := bounded_reduction_of_basis_displacement w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, hC1Kernel⟩ := nsmul_eq_zero_of_mem_kernel z n 4
  obtain ⟨c2, hC2Kernel⟩ := nsmul_eq_zero_of_mem_kernel z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨kernelBound, hKernel⟩ := nsmul_eq_zero_of_mem_kernel z n c2
  refine ⟨c * (n + 4 + kernelBound), fun D X l s d B α x hXCond h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have b1 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 hXCond
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + kernelBound) = ((X + B + 2) ^ (c * (n + 4 + kernelBound)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := height_bound_of_offdiag S.1
  choose q q0 cartanForm_map_one down2 using fun i => (h i).2.1
  have r := fun i => rational_aut_has_family_property (h i).1
  have e : ∀ i, realSquareMatrix (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((realSquareMatrix (α i)).mulVecLin - LinearMap.id) : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ) u = 0 ↔ realSquareMatrix (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (realSquareMatrix (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := hC1Kernel D x P T _ (fun i => (q i : ℝ) • ((realSquareMatrix (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (realSquareMatrix (α i) *ᵥ coordinateVector2 P j - coordinateVector2 P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (realSquareMatrix (α i) *ᵥ coordinateVector2 P j - coordinateVector2 P j)) ((q i : ℝ) • _) ≤ _
    have := hodge_form_aut_invariant (r i).1 x (coordinateVector2 P j) (coordinateVector2 P j)
    have a := add_bound t (S.one2 j) (S.one2 j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (coordinateVector2 P j) ▸ sub_mem (cleared_rat_matrix_mulVec_mem (down2 i) (basis_mem_lattice j)) (int_smul_mem_lattice ⟨q i, rfl⟩ (basis_mem_lattice j)), (cartanForm_smul _ _).trans_le
      ((mul_le_pow_add5 t (sq_le_pow_double t (q i).cast_nonneg ((Nat.cast_le.2 (cartanForm_map_one i)).trans tb)) ((C.norm_sub_le3 _ _).trans
        (by linarith [add_bound t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at hC2Kernel
  obtain ⟨μ, a1⟩ := exists_int_combination_form_le S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have hSumMem : ∑ j, (μ j : ℝ) • v j ∈ integralLattice3 D.n := sum_mem fun j _ => int_smul_mem_lattice ⟨_, rfl⟩ (v1 j).1
  have hSumFixed : ∀ i, realSquareMatrix (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 hSumMem hSumFixed
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have hTransBound := (hodge_self_le_dim (mem_periods_of_mem_domain S.1)).trans (natCast_le_pow2 l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (mul_le_pow_add5 t (sq_le_pow_double t (Nat.cast_nonneg _) (natCast_le_pow2 l t)) le_rfl (by positivity))
  have a2 : ζ * domainSeparation D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [domainSeparation, domainPairMatrix_eq_quadForm, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], cartanForm_smul, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (mul_le_pow_add5 t (sq_le_pow_double t B.cast_nonneg tb) (mul_le_pow_add5 t (natCast_le_pow2 le_rfl t) a1 (C.nonneg8 _)) (mul_nonneg ζ.cast_nonneg (C.nonneg8 _))).trans
      (pow_le_pow_of_le6 t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 b1)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [ad_smul, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have hQuadBound : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.norm_add_le6 (u - T ^ ρ • x) (T ^ ρ • x)
    have a := add_bound t (a1.trans (pow_le_pow_of_le6 t (by omega))) (mul_le_pow_add5 t (sq_le_pow_double t p.le le_rfl) hTransBound (C.nonneg8 _))
    rw [sub_add_cancel, cartanForm_smul] at this
    linarith [add_bound t a a]
  have hAdPreserves : ∀ u ∈ integralLattice3 D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (coordinateVector2 P i) ∈ integralLattice3 D.n ∧
      𝐐[D, x] (N.A.ad u (coordinateVector2 P i)) (N.A.ad u (coordinateVector2 P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨bracket_mem_lattice a (basis_mem_lattice i), (C.weightedProductSum _ _).trans (mul_le_pow_add5 t b (S.one2 i) (C.nonneg8 _))⟩
  obtain ⟨γ, g1⟩ := hC2Kernel D x P T Unit (fun _ => N.A.ad u) l S fun _ => hAdPreserves u hSumMem _ hQuadBound
  obtain ⟨γ', g2⟩ := hKernel D x P T _ (fun j => N.A.ad (γ j)) l S fun j => hAdPreserves _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := height_bound_of_coordinate_selection m g1 g2 e0 d3
  refine ⟨x', ⟨BoundedSubdatumReduction.squareThickening (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (composeLeft C x' _).trans
    ((mul_le_pow_add5 t (i := n + 3) ?_ (S.one2 i) (C.nonneg8 _)).trans (pow_le_pow_of_le6 t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((pow_le_pow_of_le6 t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.norm_add_le6 (x' - x) x
    rw [sub_add_cancel, ← domainPairMatrix_eq_quadForm x (x' - x)] at this
    rw [domainSeparation] at d1
    rw [pow_add]
    nlinarith [hodge_self_le_dim (mem_periods_of_mem_domain S.1), succ_le_pow2 l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := lie_bracket_preserved (r i).1 u x'
    rw [e0, hSumFixed, mulVec_zero] at this
    exact this.symm

theorem kernel_basis_statement_holds : fixedPointApproxAssembly := fun _ => rational_point_approximation_holds

end PureShimura2.SubdataAndModularForms.U
