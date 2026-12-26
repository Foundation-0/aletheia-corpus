/- Reading edition
Develops the integral lattice in the Lie algebra, its Killing pairing, adapted bases and
dual vectors, automorphism invariance of Hodge-type forms, and bounds for reduced lattice
data.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.B.BasisFiltrationCartanEstimates
import P.PureShimura.D.DegenerationStatementAssembly
import P.PureShimura.S.StructureMatrixOrbitFiniteness
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix PureShimura2.L
open W (realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn approxClosure SubFamily isIrreducibleDatum)
open N.A (cartanInnerProduct IsZeroWeightSupported TriBits Dual weightFiltration6 SizeAtMost2 inducedMap mem_weightSubmodule_iff weightSubmodule_le_of_basis_mem weightSubmodule_antitone basis_mem_weightSubmodule_self cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear auxHeight2 mk_eq_of_eventuallyEq isLocalThetaSystem_of_mem)
open scoped N.NilpotentOrbitDegeneration
scoped notation:max "𝐐[" D ", " y "]" => N.A.cartanInnerProduct (N.NilpotentOrbitDegeneration.killingBilin D) (N.NilpotentOrbitDegeneration.twistTerm D y)
variable {n : ℕ} {D : Datum2} {x y u v h : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ} {P : IntGL D.n} {T : ℝ}

theorem domainPairMatrix_eq_quadForm (y v : Vec2 D.n ℝ) : hPolar D y v = 𝐐[D, y] v v := (mk_eq_of_eventuallyEq y v v).symm
theorem all_domains (D : Datum2) : auxHeight2 D := N.NilpotentOrbitDegeneration.complexDimension2 level_three_special_set_spec_holds integral_grading_basis scaled_integrality_transitivity_holds N.MatrixExponential.exp_properties
  (N.LocalExponentialSurjectivity.main_reduction2 bounded_frobenius_prime_holds domain_automorphism_properties3 (N.HolomorphicSliceChart.relfinrank_bounds_of_orbit_card bounded_frobenius_prime_holds domain_automorphism_properties3) N.MatrixExponential.exp_properties)
theorem height_bound_of_offdiag (h : y ∈ D.X) : IsZeroWeightSupported (killingBilin D) (twistTerm D y) := isLocalThetaSystem_of_mem (mem_periods_of_mem_domain h)

theorem succ_le_pow2 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem natCast_le_pow2 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [succ_le_pow2 l t]
theorem pow_le_pow_of_le6 (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem add_bound (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem mul_le_pow_add5 (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem abs_det_le_pow {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : SquareMatrix m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (mul_le_pow_add5 t ?_ (pow_le_pow_of_le6 t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (natCast_le_pow2 l t) m).trans ((pow_mul T n m).ge.trans (pow_le_pow_of_le6 t (by gcongr))))
theorem one_le_sq_of_int_ne_zero2 {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem castIntVec_apply (v : Vec2 n ℤ) (i : Fin n) : frameZeroSet v i = v i := Rat.cast_intCast _
theorem castVec_mulVec2 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Vec2 n ℤ) : frameZeroSet (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ frameZeroSet v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem castIntVec_injective : Function.Injective (frameZeroSet (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem killing_cast : killingMatrix2 D.L ℝ = (killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem bracket_castIntVec (a b : Vec2 D.n ℤ) : ⁅frameZeroSet a, frameZeroSet b⁆ = frameZeroSet (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ frameZeroSet b) (N.NilpotentOrbitDegeneration.ad_cast_eq_map a)).trans (castVec_mulVec2 _ b).symm
theorem killing_form_int (a b : Vec2 D.n ℤ) : killingBilin D (frameZeroSet a) (frameZeroSet b) = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ b : ℤ) := by
  show frameZeroSet a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet b = _
  rw [killing_cast, ← castVec_mulVec2]
  simp [dotProduct]
def castIntVecHom (n : ℕ) : Vec2 n ℤ →+ Vec2 n ℝ := .mk' frameZeroSet fun _ _ => funext fun _ => by simp
def integralLattice3 (n : ℕ) : AddSubgroup (Vec2 n ℝ) := (castIntVecHom n).range
theorem castIntVec_mem_lattice (a : Vec2 n ℤ) : frameZeroSet a ∈ integralLattice3 n := ⟨a, rfl⟩
theorem bracket_mem_lattice : u ∈ integralLattice3 D.n → v ∈ integralLattice3 D.n → ⁅u, v⁆ ∈ integralLattice3 D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (bracket_castIntVec a b).symm⟩
theorem killing_pairing_int_on_lattice : u ∈ integralLattice3 D.n → v ∈ integralLattice3 D.n → ∃ m : ℤ, killingBilin D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, killing_form_int a b⟩
theorem int_matrix_mulVec_mem_lattice (A : SquareMatrix n ℤ) {u : Vec2 n ℝ} : u ∈ integralLattice3 n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ integralLattice3 n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, castVec_mulVec2 A a⟩
theorem int_smul_mem_lattice {c : ℝ} (k : ∃ m : ℤ, c = m) {u : Vec2 n ℝ} (a : u ∈ integralLattice3 n) : c • u ∈ integralLattice3 n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem denom_bound_iff_smul_mem_int_range {t : SquareMatrix n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : SquareMatrix n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • realSquareMatrix t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem cleared_rat_matrix_mulVec_mem {t : SquareMatrix n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : Vec2 n ℝ} (a : u ∈ integralLattice3 n) : (q : ℝ) • realSquareMatrix t *ᵥ u ∈ integralLattice3 n := by
  obtain ⟨A, e⟩ := denom_bound_iff_smul_mem_int_range k
  rw [← smul_mulVec, ← e]
  exact int_matrix_mulVec_mem_lattice A a

def coordinateVector2 (P : IntGL D.n) : Module.Basis (Fin D.n) ℝ (Vec2 D.n ℝ) := .ofEquivFun (toLin'OfInv (cast_integral_matrix_inv_products P).1 (cast_integral_matrix_inv_products P).2)
theorem basis_repr_eq_inv_mulVec (x : Vec2 D.n ℝ) (i : Fin D.n) : (coordinateVector2 P).repr x i = (hgZero2 ℝ P⁻¹ *ᵥ x) i := rfl
theorem basis_eq_mulVec_single (i : Fin D.n) : coordinateVector2 P i = hgZero2 ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem basis_eq_cast_transpose_row (i : Fin D.n) : coordinateVector2 P i = frameZeroSet (P.1ᵀ i) := (basis_eq_mulVec_single i).trans (funext fun j => by simp)
theorem basis_mem_lattice (i : Fin D.n) : coordinateVector2 P i ∈ integralLattice3 D.n := ⟨_, (basis_eq_cast_transpose_row i).symm⟩
theorem basis_repr_int_of_mem_lattice (a : u ∈ integralLattice3 D.n) (i : Fin D.n) : ∃ m : ℤ, (coordinateVector2 P).repr u i = m :=
  let ⟨b, e⟩ := int_matrix_mulVec_mem_lattice P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (castIntVec_apply b i)⟩
theorem frame_mul (γ : IntGL D.n) (i : Fin D.n) : coordinateVector2 (γ * P) i = hgZero2 ℝ γ *ᵥ coordinateVector2 P i := by rw [basis_eq_mulVec_single, basis_eq_mulVec_single, mulVec_mulVec, cast_integral_matrix_mul]
theorem castMatrix_mulVec_eq_sum (c : Vec2 D.n ℝ) : hgZero2 ℝ P *ᵥ c = ∑ i, c i • coordinateVector2 P i := by
  rw [← (coordinateVector2 P).sum_repr (hgZero2 ℝ P *ᵥ c)]
  simp only [basis_repr_eq_inv_mulVec, mulVec_mulVec, (cast_integral_matrix_inv_products P).2, one_mulVec]
def hDist7 (P : IntGL D.n) (i : Fin D.n) : Vec2 D.n ℝ := frameZeroSet ((killingMatrix2 D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def killingDet (D : Datum2) : ℝ := ((killingMatrix2 D.L ℤ).det : ℤ)
theorem killing_det_eq : killingDet D = (killingMatrix2 D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem killing_det_ne_zero4 : killingDet D ≠ 0 := killing_det_eq.trans_ne (killing_det_ne_zero D.mem)
theorem killing_pairing_dual_vector (x : Vec2 D.n ℝ) (i : Fin D.n) : killingBilin D x (hDist7 P i) = killingDet D * (coordinateVector2 P).repr x i := by
  rw [basis_repr_eq_inv_mulVec]
  show x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet _ = _
  rw [killing_cast, ← castVec_mulVec2, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, killingDet, Finset.mul_sum, castIntVec_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lie_bracket_preserved (a : N.isAutomorphismMatrix D g) (u v : Vec2 D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := harm.monoElt a.2 u v
theorem killing_pairing_aut_invariant (a : N.isAutomorphismMatrix D g) (u v : Vec2 D.n ℝ) : killingBilin D (g *ᵥ u) (g *ᵥ v) = killingBilin D u v := by
  show (g *ᵥ u) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, harm.killingMatrix2 a.2 (mul_nonsing_inv _ a.1)]
theorem cartan_involution_equivariant (a : N.isAutomorphismMatrix D g) (y v : Vec2 D.n ℝ) : twistTerm D (g *ᵥ y) (g *ᵥ v) = g *ᵥ twistTerm D y v := by
  rw [(all_domains D).exceptionRateNNReal, (all_domains D).exceptionRateNNReal, mulVec_add, mulVec_smul, lie_bracket_preserved a, lie_bracket_preserved a]
theorem hodge_form_aut_invariant (a : N.isAutomorphismMatrix D g) (y u v : Vec2 D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, IsZeroWeightSupported.mk_eq_of_eventuallyEq, cartan_involution_equivariant a, killing_pairing_aut_invariant a]
theorem aut_surjective_mulVec (a : N.isAutomorphismMatrix D g) (v : Vec2 D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem rational_aut_has_family_property {l : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D l) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realSquareMatrix l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (basis_change_bijective_surjective a).1.1), realMatrix_mul_ad_eq_ad_mul a.2.2⟩, a.2.2.2⟩
theorem congruence_has_family_property {M : ℕ} {γ : IntGL D.n} (a : γ ∈ D.level2 M) : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (hgZero2 ℝ γ) :=
  have b := ((canonical_heights_holds3 D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad b.1⟩, fun _ => PrimeFiltrationFamily.arithmetic_action_mem_domain b.1⟩

theorem hodge_self_le_dim (h : y ∈ periodPoints2 D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.trace_idempotent_eq_nat_le_card (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, show twistTerm D y y = y from involution_mulVec_self, show killingBilin D y y = _ from killing_eq_trace_ad_mul y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem composeLeft {θ : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ} (C : IsZeroWeightSupported (killingBilin D) θ) (x v : Vec2 D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * cartanInnerProduct (killingBilin D) θ x x) * cartanInnerProduct (killingBilin D) θ v v := by
  have k : ∀ u, |killingBilin D u u| ≤ cartanInnerProduct (killingBilin D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.sq_le_mul_self u u).trans_eq (pow_two _).symm) (C.nonneg8 u) |> abs_le.2
  have e := C.inv2 x v ⁅x, v⁆
  rw [IsZeroWeightSupported.mk_eq_of_eventuallyEq, (all_domains D).exceptionRateNNReal, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.weightedProductSum x v]

variable (D) in
def BoundedSubdatumReduction (x : Vec2 D.n ℝ) (P : IntGL D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (coordinateVector2 P i) (coordinateVector2 P i) ≤ T
theorem BoundedSubdatumReduction.squareThickening (s : BoundedSubdatumReduction D x P T) {Z : ℕ} (l : T ≤ Z) : IsReduced2 D Z x := ⟨s.1, fun a a0 => by
  have C := height_bound_of_offdiag s.1
  obtain ⟨i, k⟩ : ∃ i, killingBilin D (coordinateVector2 P i) (frameZeroSet a) ≠ 0 := not_forall.1 fun z => a0 (castIntVec_injective ((C.auxNode fun u =>
    LinearMap.congr_fun ((coordinateVector2 P).ext (f₁ := (killingBilin D).flip (frameZeroSet a)) (f₂ := 0) z) u).trans (map_zero (castIntVecHom _)).symm))
  exact (one_le_sq_of_int_ne_zero2 (killing_pairing_int_on_lattice (basis_mem_lattice i) (castIntVec_mem_lattice a)) k).trans ((C.sq_le_mul_self _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.nonneg8 _)).trans_eq (congrArg _ (mk_eq_of_eventuallyEq _ _ _))))⟩
theorem one_le_quadForm_of_lattice {Z : ℕ} (s : IsReduced2 D Z x) (a : u ∈ integralLattice3 D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (mk_eq_of_eventuallyEq _ _ _).symm)
theorem BoundedSubdatumReduction.mono (s : BoundedSubdatumReduction D x P T) {T' : ℝ} (l : T ≤ T') : BoundedSubdatumReduction D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem quadratic_bound (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (coordinateVector2 P).repr v i ^ 2 * 𝐐[D, x] (coordinateVector2 P i) (coordinateVector2 P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (height_bound_of_offdiag h).cartanForm_sum_le_card_sq (s := Finset.univ) fun i _ => (cartanForm_smul _ _).trans_le (k i)
  rwa [(coordinateVector2 P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def hIdem4 (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem BoundedSubdatumReduction.dualValuation (s : BoundedSubdatumReduction D x P T) (l : D.n ≤ n) : killingDet D ^ 2 ≤ T ^ hIdem4 n ∧ ∀ i, 𝐐[D, x] (hDist7 P i) (hDist7 P i) ≤ T ^ hIdem4 n := by
  have C := height_bound_of_offdiag s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (hgZero2 ℝ P)ᵀ * killingMatrix2 D.L ℝ * hgZero2 ℝ P := ⟨_, rfl⟩
  have hMulVecEq : ∀ c j, (K *ᵥ c) j = killingBilin D (coordinateVector2 P j) (hgZero2 ℝ P *ᵥ c) := fun c j => by
    show _ = coordinateVector2 P j ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ _
    rw [basis_eq_mulVec_single, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have hEntryBound : ∀ i j, |K i j| ≤ T := fun i j => by
    have := hMulVecEq (Pi.single j 1) i
    rw [← basis_eq_mulVec_single, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.sq_le_mul_self _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.nonneg8 _) (by linarith)).trans_eq (pow_two _).symm
  have hDetEq : K.det = killingDet D := by
    have : (hgZero2 ℝ P).det * (hgZero2 ℝ P).det = 1 := by
      rw [show (hgZero2 ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, killing_det_eq, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact mul_le_pow_add5 t a a (abs_nonneg _)
  refine ⟨(sq _ (hDetEq ▸ abs_det_le_pow l t hEntryBound)).trans (pow_le_pow_of_le6 t (by rw [hIdem4]; omega)), fun i => ?_⟩
  have hMulVecSingle : K *ᵥ hgZero2 ℝ P⁻¹ *ᵥ hDist7 P i = killingDet D • Pi.single i 1 := funext fun j => by
    rw [hMulVecEq, mulVec_mulVec, (cast_integral_matrix_inv_products P).1, one_mulVec, killing_pairing_dual_vector, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace hMulVecSingle := congrArg (K.adjugate *ᵥ ·) hMulVecSingle
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, hDetEq, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at hMulVecSingle
  replace hMulVecSingle := smul_right_injective _ killing_det_ne_zero4 hMulVecSingle
  refine (quadratic_bound s.1 (P := P) fun j => mul_le_pow_add5 t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.nonneg8 _)).trans
    ((mul_le_pow_add5 t ((pow_two _).trans_le (mul_le_pow_add5 t (natCast_le_pow2 l t) (natCast_le_pow2 l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (pow_le_pow_of_le6 t (by rw [hIdem4]; omega)))
  rw [basis_repr_eq_inv_mulVec, hMulVecSingle, col_apply, adjugate_apply]
  refine abs_det_le_pow l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, hEntryBound a b]
theorem projective_chart_result_of_embedding (h : x ∈ D.X) (v : Vec2 D.n ℝ) (i : Fin D.n) : (coordinateVector2 P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (hDist7 P i) (hDist7 P i) := by
  refine le_trans ?_ ((height_bound_of_offdiag h).sq_le_mul_self _ _)
  rw [killing_pairing_dual_vector, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_sq_of_int_ne_zero2 ⟨_, rfl⟩ killing_det_ne_zero4)

def optionExtend (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem reduce_integer_eq (a : Option (Fin D.n) → ℤ) (b : ℤ) : project2 (filtrationSubspace P (a ∘ some) b) = weightFiltration6 (coordinateVector2 P) a b :=
  le_antisymm (realSpan_le_iff.2 ((Submodule.span_le (p := N.NilpotentOrbitDegeneration.hbStep (weightFiltration6 (coordinateVector2 P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (basis_eq_cast_transpose_row (P := P) i ▸ weightSubmodule_antitone l (basis_mem_weightSubmodule_self i) : frameZeroSet (P.1ᵀ i) ∈ weightFiltration6 (coordinateVector2 P) a b))))
    (weightSubmodule_le_of_basis_mem fun i l => (basis_eq_cast_transpose_row (P := P) i).symm ▸ cast_mem_realSpan (Submodule.subset_span ⟨i, l, rfl⟩))
theorem rational_functional_pairing (φ : ℝ →ₗ[ℚ] ℚ) (x : Vec2 D.n ℝ) (z : Vec2 D.n ℚ) : (φ ∘ x) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z = φ (killingBilin D (countable_algebraicClosure_rat z) x) := by
  have : killingMatrix2 D.L ℝ = realMatrix (killingMatrix2 D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (countable_algebraicClosure_rat z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x)
  rw [killing_symm, ← functional_comp_realMatrix_mulVec, this]
  simp only [dotProduct, map_sum, countable_algebraicClosure_rat, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem filtration_iff {W : ℤ → RationalSubspace D.n} {V : ℤ → Submodule ℝ (Vec2 D.n ℝ)} (e : ∀ b, project2 (W b) = V b) :
    N.Filtration2 D W ↔ TriBits V ∧ Dual (killingBilin D) V := by
  obtain rfl := funext e
  have z : project2 (⊥ : RationalSubspace D.n) = ⊥ := le_bot_iff.1 (realSpan_le_iff.2 fun x (k : x = 0) => funext fun i => by simp [k, countable_algebraicClosure_rat])
  have k : ∀ (S : RationalSubspace D.n) x, (∀ u ∈ project2 S, killingBilin D u x = 0) ↔ ∀ u ∈ S, killingBilin D (countable_algebraicClosure_rat u) x = 0 := fun S x =>
    realSpan_le_iff (W := LinearMap.ker ((killingBilin D).flip x))
  have k' : ∀ u x, killingBilin D (countable_algebraicClosure_rat u) (countable_algebraicClosure_rat x) = 0 ↔ x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show killingBilin D (countable_algebraicClosure_rat u) (countable_algebraicClosure_rat x) = _ from PrimeFiltrationFamily.killing_pairing_rat_cast_real u x, Rat.cast_eq_zero, killing_symm]
  refine ⟨fun F => ⟨⟨fun _ _ l => realSpan_le_realSpan_iff.2 (F.anti l), F.extremes.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => mem_realSpan_top⟩, fun b c => bracket_mem_of_generators fun x m x' m' => cast_mem_realSpan (F.monoElt b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => realSpan_le_iff (W := LinearMap.ker (killingBilin D (countable_algebraicClosure_rat u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => mem_real_span_iff_rho_add_central.2 fun φ => (F.dual b _).2 fun u m => by
        rw [rational_functional_pairing, a _ (cast_mem_realSpan m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => realSpan_le_realSpan_iff.1 (F.anti l), F.extremes.imp fun b a =>
    ⟨le_bot_iff.1 (realSpan_le_realSpan_iff.1 (a.1.le.trans bot_le)), top_le_iff.1 (realSpan_le_realSpan_iff.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => cast_mem_realSpan_iff.1 ((congrArg (· ∈ project2 (W (b + c))) (ad_cast_mulVec_cast x x')).mp (F.monoElt b c _ (cast_mem_realSpan m) _ (cast_mem_realSpan m'))), fun b x =>
      cast_mem_realSpan_iff.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem exists_reduction_data2 {T C : ℕ} (s : CellAssignment D T C y x h) : ∃ P a ψ, SizeAtMost2 (killingBilin D) (twistTerm D x) (coordinateVector2 P) a ψ h (C * Real.log T) ∧ BoundedSubdatumReduction D x P T ∧
    y = expAdLinear D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, project2 (filtrationSubspace P a b) = weightFiltration6 (coordinateVector2 P) (optionExtend a) b := reduce_integer_eq (optionExtend a)
  have r : ∀ i, optionExtend a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨hLeft, hRight⟩ := (filtration_iff w).1 F
  simp only [w, ← basis_eq_cast_transpose_row, domainPairMatrix_eq_quadForm] at k
  exact ⟨P, optionExtend a, ψ, ⟨height_bound_of_offdiag m.1, hLeft, hRight, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem cartan_involution_fixed_after_flow (p : twistTerm D x h = -h) (e : ⁅u, h⁆ = 0) : twistTerm D (expAdLinear D u x) h = -h := by
  have k := (all_domains D).norm_charpoly_root_le u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (all_domains D).theta_exp_equivariant u x h
variable (S : SizeAtMost2 (killingBilin D) (twistTerm D x) (coordinateVector2 P) a ψ h γ)
include S
theorem modularAction (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : SizeAtMost2 (killingBilin D) (twistTerm D (expAdLinear D u x)) (coordinateVector2 P) a ψ h γ :=
  ⟨height_bound_of_offdiag ((all_domains D).mem _ _ m), S.F, S.D, cartan_involution_fixed_after_flow S.p e, S.degree_blockSum_ge, S.z, S.gap_le_of_lt⟩
theorem down2 {b : ℤ} (m : v ∈ weightFiltration6 (coordinateVector2 P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, expAdLinear D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (all_domains D).cartanForm_exp_invariant h x (expAdLinear D (-h) v) (expAdLinear D (-h) v)
  rw [(all_domains D).inv] at e
  refine e.trans_le (N.A.norm_apply_le_of_eigen_bound S.C S.F S.D (N.A.degree_mem_image S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (all_domains D).norm_charpoly_root_le _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem eq_of_points (i : Option (Fin D.n)) (m : v ∈ weightFiltration6 (coordinateVector2 P) a (a i)) :
    𝐐[D, expAdLinear D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := down2 S m fun _ => S.mono
theorem subgroup_bound_of_coset_cover (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : Vec2 D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, expAdLinear D h x] v v := by
  have S' := modularAction S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.extremes
  refine ((all_domains D).cartanForm_exp_invariant h x v v).ge.trans (N.A.norm_apply_le_of_eigen_bound S'.C S.F S.D (N.A.degree_mem_image S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (all_domains D).norm_charpoly_root_le _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem dual_vector_mem_filtration (i : Fin D.n) : hDist7 P i ∈ weightFiltration6 (coordinateVector2 P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [killing_pairing_dual_vector, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (mem_weightSubmodule_iff.1 m i z) (by omega))

end PureShimura2.SubdataAndModularForms.U
