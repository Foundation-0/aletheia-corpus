/- Reading edition
Uses vanishing on a congruence orbit to obtain bounded spanning families of tensor powers
and derives polynomial and equivariance identities for projector matrices.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.L.LinearPolynomialPowerMatrices
import P.PureShimura.S.SubvarietyIrreducibleCoreAssembly
import P.PureShimura.C.CongruenceCosetHeckeAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.CongruenceOrbitProjectors
open Matrix PureShimura2 PureShimura2.L PureShimura2.Lattice3 PureShimura2.hwLe.natSmulCancels MvPolynomial AlgebraicHeight Pointwise
open normProduct (Place2 IsBoundedIsogeny queryKey ratMatrixToComplex translateWitt)
variable {D : Datum2} {F : ℕ → ℕ} {b d : ℕ} {g a : SquareMatrix D.n ℚ} {x : Vec2 D.n ℝ}

open PureShimura2.FunctionalTranscendence PureShimura2.H PureShimura2.H.SubvarietyAssembly in
theorem vanish_of_level_three_orbit (bs : ThetaBaseExistence) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (al : ThetaAlgebraicityFromTorsion) (fieldInput2 : PureShimura2.F.LocalFinitenessAndTranslateLifting) (hInput30 : SubvarietyIrreducibleCore) (hx : x ∈ D.X) (f : Vec2 D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (Vec2 D.n ℝ → ℂ), N.ComplexStructureProjections.HasPolynomialCoordinates 𝓡 permutationTags → f ∈ 𝓡) (z : ∀ γ ∈ D.level2 3, f (act2 γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : Vec2 D.n ℝ, act2 1 x = x := fun x => (congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)
  have n0 : D.TorsionMatrixCompatibility ⊤ D.y₀ := ⟨HasBoundedAnnihilatingPolynomial.basePoint_mem, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, hFamilySpec, k⟩ := hInput30 D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, hGammaSpec⟩ := (fieldInput2 D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.subspaceSlice U y := by
    have := Set.image_mono (f := act2 γ⁻¹) (show D.X ⊆ _ from fun x m => hGammaSpec ⟨m, mem_realSpan_top⟩)
    rwa [(HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem hγ)).2, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this
  obtain ⟨z₁, one_le_I_two, e1⟩ := exists_exp_ad_eq energyBounds t.1 (h7 hx)
  obtain ⟨z₂, alpha_add_three_le_two_pow_I_two, e2⟩ := exists_exp_ad_eq energyBounds t.1 (h7 hy')
  have := k f (hF 𝓡 hFamilySpec) _ (k f (hF 𝓡 hFamilySpec) x (fun γ m => z γ (le m)) y hy _ (neg_mem one_le_I_two)) y hy _ alpha_add_three_le_two_pow_I_two 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, ad_neg, mulVec_mulVec y, mul_eq_one_comm.1 (exp_mul_exp_neg2 _), one_mulVec, ← e2] at this
theorem matrix_bound_one {n : ℕ} (h : 1 ≤ b) : CellAssignment b (1 : IntGL n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem abs_mul_entry_le3 {n : ℕ} {A B : SquareMatrix n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem congruence_word_bound (j : ℕ) : ∀ γ ∈ {γ ∈ D.level2 3 | CellAssignment b γ} ^ j, γ ∈ D.level2 3 ∧ CellAssignment ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, matrix_bound_one le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(abs_mul_entry_le3 (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (abs_mul_entry_le3 (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem complexify_arithmetic_action (γ : IntGL D.n) (y) : permutationTags (act2 γ y) = ratMatrixToComplex (queryKey γ.1) *ᵥ permutationTags y := by rw [← translateWitt_eq_arithmeticAction, complexify_action_mulVec]
theorem exists_bounded_orbit_span (pd : ∀ f : Vec2 D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (Vec2 D.n ℝ → ℂ), N.ComplexStructureProjections.HasPolynomialCoordinates 𝓡 permutationTags → f ∈ 𝓡) → (∀ γ ∈ D.level2 3, f (act2 γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : congruenceGeneration D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → IntGL D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.level2 3 ∧ CellAssignment ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (permutationTags (act2 (γ j) x)) = ν k (permutationTags y) := by
  classical
  have ch := chain_of_normal (fun γ : IntGL D.n => ν k (permutationTags (act2 γ x))) (fun γ => (exists_linear_tensor_action (ratMatrixToComplex (queryKey γ.1))).imp fun ρ e β => by
    rw [← e, ← complexify_arithmetic_action, Q.arithmeticAction_mul_apply]) (S := {γ ∈ D.level2 3 | CellAssignment b γ}) ⟨one_mem _, matrix_bound_one o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, hSpanEq⟩ := exists_linearIndependent ℂ ((fun γ : IntGL D.n => ν k (permutationTags (act2 γ x))) '' ({γ ∈ D.level2 3 | CellAssignment b γ} ^ ((D.n + 1) ^ k + 1)))
  have := hSpanEq.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, hSpanEq.fintype_card_le_finrank.trans_eq fr, fun j => congruence_word_bound _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (permutationTags y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (permutationTags y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (permutationTags y))]
  simp [ν, mul_comm]
def adjointProjector {n : ℕ} (L : LieLattice2 n) {A : Type} [CommRing A] (t i : A) (ξ : Vec2 n A) : SquareMatrix n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def leftKer {n : ℕ} {A : Type} [CommRing A] (P P' : SquareMatrix n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem ad_linear_polynomial_bound {ι : Type} {ξ : Vec2 D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ coefficientNorm2 ι ^ 1) : SymplecticGrowth 1 (ad D.L _ ξ) := fun i j => by
  rw [PureShimura2.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem exists_projector_pair_polynomial (P : SquareMatrix D.n ℂ) : ∃ Q ∈ coefficientNorm2 (Fin D.n) ^ (2 * D.n), ∀ y, eval (permutationTags y) Q = leftKer P (D.pm y) := by
  have u : SymplecticGrowth 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := ad_linear_polynomial_bound bracket_mem
  have v : SymplecticGrowth 2 (adjointProjector D.L (C 2⁻¹) (C Complex.I) X) := (((u.scaleChain _).up (by decide)).sub2 (by rw [pow_two]; exact u.mul u)).scaleChain _
  refine ⟨leftKer (P.map C) (adjointProjector D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, leftKer] using (((SymplecticGrowth.c (k := 0) P).mul v).add ((SymplecticGrowth.one2.sub2 (SymplecticGrowth.c (k := 0) P)).mul (SymplecticGrowth.one2.sub2 v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : SquareMatrix D.n (MvPolynomial (Fin D.n) ℂ)), (eval (permutationTags y)).mapMatrix (t • Y) = eval (permutationTags y) t • (eval (permutationTags y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (permutationTags y)) t (Y i j)
  simp only [leftKer, adjointProjector, (eval (permutationTags y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, hwLe.natSmulCancels.ad_map_ringHom, show (P.map C).map (eval (permutationTags y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (permutationTags y) ∘ X = permutationTags y from funext eval_X]
  rfl
theorem projector_intertwining (h : IsBoundedIsogeny D D d g) (y) : ratMatrixToComplex g * D.pm y = D.pm (translateWitt g y) * ratMatrixToComplex g := by
  have := homogeneous_rep_of_height h (permutationTags y)
  rw [Datum2.pm, Datum2.pm, Datum2.complexAdjoint, Datum2.complexAdjoint, complexify_action_mulVec, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem projector_pair_det_transform (h : IsBoundedIsogeny D D d g) (k : IsBoundedIsogeny D D b a) (y) : (ratMatrixToComplex g).det * (D.pm y * ratMatrixToComplex g⁻¹ * ratMatrixToComplex a * D.pm y +
    (1 - D.pm y) * ratMatrixToComplex g⁻¹ * ratMatrixToComplex a * (1 - D.pm y)).det = leftKer (D.pm (translateWitt g y)) (D.pm (translateWitt a y)) * (ratMatrixToComplex a).det := by
  rw [leftKer, ← det_mul, ← det_mul]
  congr 1
  have u : ratMatrixToComplex g * D.pm y * ratMatrixToComplex g⁻¹ = D.pm (translateWitt g y) := by rw [projector_intertwining h, mul_assoc, ratMatrix_mul_inv_of_isogeny h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, ratMatrix_mul_inv_of_isogeny h, projector_intertwining k]
  simp only [mul_assoc, projector_intertwining k]
theorem projector_entries_mem_subring {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : relationArity S (permutationTags x)) : MultiIndex2 S (D.pm x) :=
  (((MultiIndex2.ad h).smul i).sub2 (pow_two (D.complexAdjoint x) ▸ (MultiIndex2.ad h).mul (MultiIndex2.ad h))).smul t
theorem complex_coordinate_bound {R : ℕ} (h : hasBoundedCoords ℝ R x) (i) : flagWeightsSatisfy R (permutationTags x i) := K.P.height_bound_map Complex.ofRealHom (h (i, ()))
theorem leadingCoefficientSpace (bs : ThetaBaseExistence) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (al : ThetaAlgebraicityFromTorsion) (fieldInput2 : PureShimura2.F.LocalFinitenessAndTranslateLifting) (hInput30 : H.SubvarietyAssembly.SubvarietyIrreducibleCore) (fl : K.valuationIntegralMatrixLifting) (inducedMap : MonotoneWithAckermannLowerBound F) (gatherAt : AdaptedPolynomialBasis F) : UnitDetCoveringMatrices (hxPolar F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : ScaleAtLeast65536 (F R) := h.1.1.trans (inducedMap.le_apply_self R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (inducedMap.le_apply_self R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := exists_bounded_orbit_span (vanish_of_level_three_orbit bs energyBounds al fieldInput2 hInput30 m) ((gatherAt D R h.1).2.2 3 three_pos (K.P.eq_zero_of_zsmul_eq_zero h.1.1)) (K.P.eq_zero_of_zsmul_eq_zero B) (2 * D.n)
  have hTwiceNLeAckOne : 2 * D.n ≤ A 1 (F R) := Setup6.segmentProfile (j := 0) B (K.P.eq_zero_of_zsmul_eq_zero B) n
  have hPowLeAckTwo : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := Setup6.scale2 B (Setup6.ad (j := 0) B n (K.P.eq_zero_of_zsmul_eq_zero B)) hTwiceNLeAckOne
  have hPowLeAckFour : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    Setup6.scale2 B (Setup6.up (Setup6.ad B (Setup6.segmentProfile (j := 0) B n le_rfl) (Setup6.constantLift B (by decide)))) (Setup6.ad B hPowLeAckTwo (Setup6.constantLift B (by decide)))
  have q : ∀ j, ReducedFourVertexData (A 4 (F R)) (queryKey (γ j).1) := fun j i l => of_int_cast_abs_le (((s j).2 i l).1.trans (Nat.cast_le.2 hPowLeAckFour)) (Setup6.constantLift B (by decide))
  have st : ∀ j {z : ℂ}, flagWeightsSatisfy (scale2^[4] (A j (F R))) z → flagWeightsSatisfy (A (1 + j) (F R)) z := fun j z t => alg_bound_mono t ((iterate_le_A_one_of_large (Setup6.hundred_le_lam B)).trans Setup6.A_comp_eq_add.le)
  have hTagBound : ∀ j i, flagWeightsSatisfy (A 6 (F R)) (permutationTags (act2 (γ j) c) i) := fun j i => by
    rw [complexify_arithmetic_action]
    exact st 5 (bounded_sum4 (s := Finset.univ) (f := fun l => ratMatrixToComplex (queryKey (γ j).1) i l * permutationTags c l) (by simpa using Setup6.standardProductBasis n) fun l _ =>
    st 4 (bounded_mul6 (rat_cast_complex (q j i l)) (alg_bound_mono (complex_coordinate_bound h.2.2.1 l) (Setup6.standardProductBasis (inducedMap.le_apply_self R))) (Setup6.constantLift B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (permutationTags (act2 (γ j) c)) f)) (Setup6.hundred_le_lam B) (by simp) (Setup6.up (cd.trans hPowLeAckTwo))
    fun f j => boundedPoly_C (st 6 (bounded_prod3 (by simpa using Setup6.up hTwiceNLeAckOne) fun i _ => by
      cases f i; exacts [by simpa using M.int_of_abs_le_one (K := ℂ) (Setup6.hundred_le_lam B) (c := 1) le_rfl, hTagBound j _]))
  rw [Setup6.A_comp_eq_add] at this
  have le := (inducedMap.le_apply_self R).trans (Setup6.nat_le_iterate_of_bound (j := 0) inducedMap (by decide))
  refine ⟨Finset.univ.image fun j => queryKey (γ j).1, Finset.card_image_le.trans ((cd.trans hPowLeAckTwo).trans (Setup6.nat_le_iterate_of_bound inducedMap (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨matrix_bounded_mono (q j) (Setup6.nat_le_iterate_of_bound inducedMap (by decide)), 1, hwLe.hkBound5 (s j).1⟩
  have hBoundedElement := fun {z : ℂ} (t : flagWeightsSatisfy R z) => large_primes_mem_valuation t p hp (le.trans_lt l) V w
  have one_le_I_two := fun {d g} (o : Nat.Coprime d p) (k : IsBoundedIsogeny D D d g) => (entries_mem_lift_of_coprime (v := ⟨V, w⟩) hp o k).le lift_ring_le_valuation_subring
  have alpha_add_three_le_two_pow_I_two : ∀ {d g}, Nat.Coprime d p → IsBoundedIsogeny D D d g → relationArity V.toSubring (permutationTags (translateWitt g c)) := fun o k =>
    (complexify_action_mulVec _ c).symm ▸ (one_le_I_two o k).mul_vec_eq_of_cm_fixed_torsion fun i => hBoundedElement (complex_coordinate_bound h.2.2.1 i)
  have hSubringEstimate := fun {x : Vec2 D.n ℝ} => projector_entries_mem_subring (x := x) (S := V.toSubring) (hBoundedElement (K.P.height_bound_of_mul_fourth_pow_eq_one h.1.1 16 le_rfl (by norm_num)))
    (hBoundedElement (K.P.height_bound_of_mul_fourth_pow_eq_one h.1.1 1 (by decide) (by simp)))
  have hCoordEstimate := hSubringEstimate fun i => hBoundedElement (complex_coordinate_bound h.2.2.1 i)
  have y : translateWitt g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have hConstantCoeffMulVec : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (permutationTags (act2 (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (permutationTags (act2 (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (permutationTags (act2 (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (permutationTags (translateWitt g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((Setup6.nat_le_iterate_of_bound inducedMap (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((hConstantCoeffMulVec _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, alpha_add_three_le_two_pow_I_two o k _])
  obtain ⟨Q, hQSpec, hQRelation⟩ := exists_projector_pair_polynomial (D.pm (translateWitt g c))
  have u := eval_eq_sum_of_tensor_eq hQSpec fun f => (e' f).symm.trans ((hConstantCoeffMulVec _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (hConstantCoeffMulVec t' f)))
  simp only [hQRelation] at u
  rw [leftKer, show D.pm (translateWitt g c) * D.pm (translateWitt g c) + (1 - D.pm (translateWitt g c)) * (1 - D.pm (translateWitt g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (projections_idempotent y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => ModPFrobenius.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : IsBoundedIsogeny D D 1 (queryKey (γ j).1) := hwLe.hkBound5 (s j).1
  have r1 := one_le_I_two p.coprime_one_left r
  have r2 := (hwLe.valuation_eq_one_of_mul_eq_one5 r1.det (one_le_I_two p.coprime_one_left (admissible_inv r)).det (by rw [← det_mul, ratMatrix_mul_inv_of_isogeny r, det_one, map_one])).1
  rw [← hwLe.valuation_mul_of_valuation_eq_one r2, mul_comm, ← translateWitt_eq_arithmeticAction, ← projector_pair_det_transform k r]
  exact hwLe.valuation_mul_lt_one_right (one_le_I_two o k).det (ModPFrobenius.P.valuation_lt_one_of_ne_one ((((hCoordEstimate.mul (one_le_I_two o (admissible_inv k))).mul r1).mul hCoordEstimate).add ((((MultiIndex2.one2.sub2 hCoordEstimate).mul (one_le_I_two o (admissible_inv k))).mul r1).mul
    (MultiIndex2.one2.sub2 hCoordEstimate))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end PureShimuraBounds2.M.CongruenceOrbitProjectors
