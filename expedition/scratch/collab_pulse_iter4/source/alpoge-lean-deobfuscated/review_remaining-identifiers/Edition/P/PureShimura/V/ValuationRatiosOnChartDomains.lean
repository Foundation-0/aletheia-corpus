/- Reading edition
Studies valuation ratios of chart coordinates under Hecke-type translations, showing
positivity, attainment and comparison of these ratios, together with constancy of bounded
holomorphic functions and unit valuations below p.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.S.SlashActionAndCosetFiniteness
import P.PureShimura.N.NonarchimedeanLiouvilleBounds
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.S.SpecialPointsInProductDomains
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.centralizerSet
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology
open Transfer4 (RulePiece digitIndex)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open W (IsBoundedAlgebraic ExplicitAbc AdmissibleExtension)
open AlgebraicIdempotentExists.Q (le_of_mem_set valuation_le_sup_pow val_le_one_of_isIntegral le_finrank_mul_of_valuation_le)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d k : ℕ} {α β : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} {x y y' : Vec2 D.n ℝ} {v v' : RulePiece p}

theorem exists_height_bound2 {a : ℂ} (h : IsIntegral ℤ a) : ∃ B, IsBoundedAlgebraic B a := by
  obtain ⟨P, m, e⟩ := id h
  obtain ⟨b, hb⟩ := ((P.rootSet_finite ℂ).image norm).bddAbove
  exact ⟨b, h, fun σ => (hb ⟨_, (Polynomial.mem_rootSet_of_ne m.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a P).trans
    ((congrArg σ e).trans (map_zero σ))), rfl⟩).trans (by linarith [_root_.Real.add_one_le_exp b])⟩
theorem curve_valuation_ratio_cases (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (C : D.ThetaFamilyData) : AlgebraicIdempotentExists.HasBoundedAnnihilatingPolynomial C := by
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (frameworkInput D).2.2 ⊤ D.y₀ ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩⟩
  have n := (C.base 3 three_pos dvd_rfl).1.model.ne y cm.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  choose a a0 ha using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1
    (LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C three_pos dvd_rfl cm i j))).exists_integral_multiple
  choose B hB using fun i => exists_height_bound2 (a := (∏ i, a i : ℤ) / C.θ 3 y j * C.θ 3 y i) (by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    convert (ha i).zsmul c using 1
    rw [e, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  exact ⟨y, cm.1, b, n, _, div_ne_zero (Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => a0 i)) hj,
    fun i => W.CramerKernelSpan.mono (hB i) (hb ⟨i, rfl⟩)⟩
theorem valuation_eq_one3 (v : RulePiece p) (d0 : 0 < d) (h : d < p) : v.ν d = 1 := by
  have i : ∀ a : ℤ, v.ν a ≤ 1 := fun a => val_le_one_of_isIntegral v isIntegral_algebraMap
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_of_lt_prime d0.ne' h v.hp.1))
  have := v.add7 (a * p) (b * d)
  rw [show (a * p + b * d : ℂ) = 1 by exact_mod_cast e, map_one, map_mul, map_mul, v.hp.2] at this
  refine (i d).antisymm ((le_max_iff.1 this).elim (fun q => absurd q (mul_lt_one_of_nonneg_of_lt_one_right (i a) (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt))).not_ge) fun q => q.trans (mul_le_of_le_one_left (v.ν.nonneg _) (i b)))
theorem liouvilleBound (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (v : RulePiece p) (h : D.IsHolomorphicAtIdentity f) {A : ℝ} (b : ∀ y ∈ D.X, v.ν (f y) ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) : f y = f y' := by
  obtain ⟨β, hβ⟩ := (hBridge3 D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex hBridge3 hβ
  rcases (c.hAnalytic2 h).is_constant_or_isOpen c.intCast_mulVec_eq.isPreconnected with ⟨w, e⟩ | o
  · rw [← (c.inv y m).2, ← (c.inv y' m').2]; exact (e _ (c.inv y m).1).trans (e _ (c.inv y' m').1).symm
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ)⁻¹) (by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ p1)).const_add (f y)
  obtain ⟨n, ⟨z, hZMem, hZImageEq⟩, q⟩ := ((t.eventually ((o _ le_rfl c.op).mem_nhds ⟨_, (c.inv y m).1, by
    simp only [(c.inv y m).2, add_zero]⟩)).and ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_gt_atTop (A + A))).exists
  have := v.ν.sub_le_add (f (ModelValuationsAndHeights.point2 D β z)) (f y)
  rw [show f _ = _ from hZImageEq, add_sub_cancel_left, map_pow, map_inv₀, v.hp.2, inv_inv, ← show f _ = _ from hZImageEq] at this
  exact absurd (this.trans (add_le_add (b _ (c.mem z hZMem).1) (b y m))) q.not_ge
theorem constantLift (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (h : D.IsHolomorphicAtIdentity f) {A : ℝ} {n : ℕ} (b : ∀ y ∈ D.X, v.ν (f y) * digitIndex C v y ^ n ≤ A) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    v.ν (f y) * digitIndex C v y ^ n ≤ v.ν (f y') * digitIndex C v y' ^ n := by
  obtain ⟨-, i, e⟩ := pos_valuation (C := C) v m
  have l : ∀ y, v.ν (f y * C.θ 3 y i ^ n) ≤ v.ν (f y) * digitIndex C v y ^ n := fun y => by
    rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.ν.nonneg _) (theta_val_le_max v y i) _) (v.ν.nonneg _)
  rw [e, ← map_pow, ← map_mul, liouvilleBound hBridge3 v (f := fun y => f y * C.θ 3 y i ^ n) ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).mul_mem h ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem
    ((C.base 3 three_pos dvd_rfl).1.holomorphic i).1 n)) (fun y q => (l y).trans (b y q)) m m']
  exact l y'
theorem sq_mul_le_of_two_sided_bound (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (h : D.IsHolomorphicAtIdentity f) {R : Vec2 D.n ℝ → ℝ} {A δ : ℝ} {e e' : ℕ} (δ0 : 0 < δ) (b : ∀ y ∈ D.X, 0 < R y ∧ R y ≤ A ∧ 1 ≤ A * R y ∧
    δ * (v.ν (f y) * R y * digitIndex C v y ^ e) ≤ digitIndex C v y ^ e' ∧ δ * digitIndex C v y ^ e' ≤ v.ν (f y) * R y * digitIndex C v y ^ e) (m : y ∈ D.X) (m' : y' ∈ D.X) :
    δ ^ 2 * R y ≤ R y' := by
  have n := fun y q (l : ℕ) => pow_pos (pos_valuation (C := C) (x := y) v q).1 l
  have hYBound := (b y m).1.trans_le (b y m).2.1
  have r := (b y m).1
  have r' := (b y' m').1
  have can : ∀ {a b c : ℝ}, 0 < c → a * c ≤ b * c → a ≤ b := fun h k => le_of_mul_le_mul_right k h
  rcases le_total e' e with i | i <;> obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le i <;> simp only [pow_add] at b
  · have c : ∀ y ∈ D.X, δ * (v.ν (f y) * digitIndex C v y ^ l * R y) ≤ 1 ∧ δ ≤ v.ν (f y) * digitIndex C v y ^ l * R y := fun y q =>
      ⟨can (n y q e') (by linarith [(b y q).2.2.2.1]),
        can (n y q e') (by linarith [(b y q).2.2.2.2])⟩
    have k := constantLift hBridge3 h (A := A / δ) (fun y q => (le_div_iff₀ δ0).2 (by
      nlinarith [mul_le_mul_of_nonneg_left (c y q).1 hYBound.le, mul_le_mul_of_nonneg_left (b y q).2.2.1
        (mul_nonneg (mul_nonneg (v.ν.nonneg (f y)) (n y q l).le) δ0.le)])) m' m
    nlinarith [mul_le_mul_of_nonneg_left ((c y' m').2.trans (mul_le_mul_of_nonneg_right k r'.le)) (mul_pos δ0 r).le,
      mul_le_mul_of_nonneg_right (c y m).1 r'.le]
  · have hFNeZeroOnX : ∀ y ∈ D.X, f y ≠ 0 := fun y q z => by
      have := (b y q).2.2.2.2
      rw [z, map_zero, zero_mul, zero_mul] at this
      exact this.not_gt (mul_pos δ0 (mul_pos (n y q _) (n y q _)))
    have c : ∀ y ∈ D.X, δ * R y ≤ v.ν (f y)⁻¹ * digitIndex C v y ^ l ∧ δ * (v.ν (f y)⁻¹ * digitIndex C v y ^ l) ≤ R y := fun y q => by
      have := v.ν.pos (hFNeZeroOnX y q)
      rw [map_inv₀, le_inv_mul_iff₀ this, mul_left_comm δ, inv_mul_le_iff₀ this]
      exact ⟨can (n y q e) (by linarith [(b y q).2.2.2.1]),
        can (n y q e) (by linarith [(b y q).2.2.2.2])⟩
    obtain ⟨β, hβ⟩ := (hBridge3 D).1
    obtain ⟨cd, o⟩ := ModelValuationsAndHeights.K.ex hBridge3 hβ
    have k := constantLift hBridge3 (f := fun y => (f y)⁻¹) (o.holomorphic.2 ((o.holomorphic.1 h).inv fun z q => hFNeZeroOnX _ (o.mem z q).1)) (A := A / δ)
      (fun y q => (le_div_iff₀' δ0).2 ((c y q).2.trans (b y q).2.1)) m m'
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((c y m).1.trans k) δ0.le).trans (c y' m').2

variable (C v k α y) in
def translationRatio : ℝ := digitIndex C v (translateWitt α y) / (v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k * digitIndex C v y)
variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance)
include cn
theorem factorial_mul_prod_pos (h : IsBoundedIsogeny D D d α) (m : y ∈ D.X) : 0 < v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k * digitIndex C v y :=
  mul_pos (pow_pos (v.ν.pos (factor_ne_zero_and_cocycle cn h m).1) k) (pos_valuation v m).1
theorem coord_ratio_le_and_attained (h : IsBoundedIsogeny D D d α) (m : y ∈ D.X) : (∀ i, v.ν (Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) y) / digitIndex C v y ≤ translationRatio C k α y v) ∧
    ∃ i, translationRatio C k α y v = v.ν (Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) y) / digitIndex C v y := by
  simp only [Q.exists_lattice_matrix_factorization, map_div₀, map_pow, div_div, translationRatio]
  exact ⟨fun i => div_le_div_of_nonneg_right (theta_val_le_max v _ i) (factorial_mul_prod_pos cn h m).le,
    (pos_valuation v (x := translateWitt α y) (h.2.1.2 y m)).2.imp fun i e => by rw [e]⟩
theorem coord_ratio_pos (h : IsBoundedIsogeny D D d α) (m : y ∈ D.X) : 0 < translationRatio C k α y v := div_pos (pos_valuation v (h.2.1.2 y m)).1 (factorial_mul_prod_pos cn h m)
theorem translationRatio_le_of_valuation_eq (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d β) (m : y ∈ D.X) (m' : x ∈ D.X) (e : ∀ i j, v.ν (Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) y / C.θ 3 y j) =
    v'.ν (Q.exists_lattice_matrix_factorization k β (C.θ 3 · i) x / C.θ 3 x j)) : translationRatio C k α y v ≤ translationRatio C k β x v' := by
  simp only [map_div₀] at e
  obtain ⟨i, a⟩ := (coord_ratio_le_and_attained (C := C) (k := k) (v := v) cn h m).2
  obtain ⟨b, i', a'⟩ := coord_ratio_le_and_attained (C := C) (k := k) (v := v') cn h' m'
  obtain ⟨-, j, c⟩ := pos_valuation (C := C) v' m'
  have := coord_ratio_pos (C := C) (k := k) (v := v') cn h' m'
  rw [a', c, ← e] at this
  rw [a]
  refine le_trans (div_le_div_of_nonneg_left (v.ν.nonneg _) ((v.ν.nonneg _).lt_of_ne fun z => ?_) (theta_val_le_max v y j)) (e i j ▸ c ▸ b i)
  rw [← z, div_zero] at this; exact this.false
theorem rowSchedule (sl : LinearGroup.SL) (hProd5 : ThetaCoordinateCompatibility) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (h : IsBoundedIsogeny D D d α) : ∃ A, ∀ y ∈ D.X, translationRatio C k α y v ≤ A ∧ 1 ≤ A * translationRatio C k α y v := by
  have u : ∀ α, IsBoundedIsogeny D D d α → ∃ A, ∀ y ∈ D.X, translationRatio C k α y v ≤ A := fun α h => by
    obtain ⟨M, m, s⟩ := (sl D _ (hom_of_projective_height h)).1 3 three_pos
    choose c c0 hc using fun i => ((hProd5 D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (Q.exists_lattice_matrix_factorization k α (C.θ 3 · i))).2
      (by rw [mul_one]; exact homogeneous_of_dvd_level (s k _ (homogeneousCoefficients_component w i)) (dvd_mul_right _ _))
    obtain ⟨A, a⟩ := (Set.finite_range fun i => (v.ν (c i))⁻¹).bddAbove
    refine ⟨A, fun y q => (coord_ratio_le_and_attained cn h q).2.elim fun i e => e.trans_le (le_trans ?_ (a ⟨i, rfl⟩))⟩
    rw [div_le_iff₀ (pos_valuation v q).1, le_inv_mul_iff₀ (v.ν.pos (c0 i)), ← map_mul, ← pow_one (digitIndex C v y)]
    exact (hc i).2.1 y q
  obtain ⟨A, a⟩ := u α h
  obtain ⟨B, b⟩ := u _ (admissible_inv h)
  refine ⟨max A B, fun y q => ⟨(a y q).trans (le_max_left _ _), le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((b (translateWitt α y) (h.2.1.2 y q)).trans (le_max_right _ _)) (coord_ratio_pos cn h q).le)⟩⟩
  have c := congrArg (v.ν · ^ k) ((factor_ne_zero_and_cocycle cn h q).2 α⁻¹)
  simp only [admissible_inv_mul h, rat_cast_single_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn q, map_one, one_pow, map_mul, mul_pow] at c
  rw [translationRatio, translationRatio, ← rational_action_mul, admissible_inv_mul h, rational_action_one, div_mul_div_comm, mul_mul_mul_comm, ← c, one_mul, mul_comm,
    div_self (mul_pos (pos_valuation v (x := translateWitt α y) (h.2.1.2 y q)).1 (pos_valuation v q).1).ne']
omit cn in
theorem hIgnore (fn : GaloisTransportOfHomomorphisms) {τ x' u u' B} (h : IsBoundedIsogeny D D d β) (b : Transfer4.queryKey B = (d : ℚ) • β) (m : C.GaloisCompatibleData τ y x u) (m' : C.GaloisCompatibleData τ (translateWitt β y) x' u') :
    ∃ α A, IsBoundedIsogeny D D d α ∧ IsRationallyIntertwined u u' β α ∧ Transfer4.queryKey A = (d : ℚ) • α ∧ ∀ N, 0 < N → sameValueAt N (u' N * B) (A * u N) := by
  have co : ∀ {τ y x u}, C.GaloisCompatibleData τ y x u → LinearGroup.IsCoherentSeq u := fun m => (C.wf _ _ _ _ m).2.2.2.1
  have hExistsRightInverse : ∀ {y x u}, C.GaloisCompatibleData τ y x u → ∃ w, LinearGroup.IsCoherentSeq w ∧ LinearGroup.smooth_hypersurfaces_result u * LinearGroup.smooth_hypersurfaces_result w = 1 := fun m => (C.inv _ _ _ _ m).imp fun w k =>
    ⟨co k.1, mul_eq_one_comm.1 ((LinearGroup.limMatrix_mul _ _).symm.trans ((LinearGroup.limMatrix_eq_of_congr k.2).trans LinearGroup.limMatrix_const_one))⟩
  have it : ∀ {y x u y' x' u' α β B}, C.GaloisCompatibleData τ y x u → C.GaloisCompatibleData τ y' x' u' → LinearGroup.smooth_hypersurfaces_result u' * LinearGroup.ratMatrixToAlgebra β = LinearGroup.ratMatrixToAlgebra α * LinearGroup.smooth_hypersurfaces_result u → Transfer4.queryKey B = (d : ℚ) • β →
      ∃ A, Transfer4.queryKey A = (d : ℚ) • α := fun {_ _ _ _ _ _ _ _ B} m m' l b => by
    obtain ⟨w, hWAdmissible, periodVector3⟩ := hExistsRightInverse m
    exact (LinearGroup.exists_int_of_limMatrix_eq_rat (((co m').mul (.const B)).mul hWAdmissible) (by
      rw [LinearGroup.limMatrix_mul, LinearGroup.limMatrix_mul, LinearGroup.preservesLie_complexify, show LinearGroup.queryKey B = _ from b, map_smul, map_smul, mul_smul_comm, l, smul_mul_assoc, mul_assoc, periodVector3,
        mul_one])).imp fun _ => Eq.symm
  obtain ⟨α, a1, a2, -⟩ := fn D D C C τ β y x x' u u' h.2.1 m m'
  obtain ⟨α', c1, c2, -⟩ := fn D D C C τ β⁻¹ (translateWitt β y) x' x u' u (admissible_inv h).2.1 m' (show C.GaloisCompatibleData τ (translateWitt β⁻¹ (translateWitt β y)) x u by
    rwa [← rational_action_mul, admissible_inv_mul h, rational_action_one])
  have l := (LinearGroup.ratCongr_iff_limMatrix_intertwines (co m) (co m')).1 a2
  have l' := (LinearGroup.ratCongr_iff_limMatrix_intertwines (co m') (co m)).1 c2
  obtain ⟨w, -, periodVector3⟩ := hExistsRightInverse m'
  have e : α * α' = 1 := LinearGroup.injective_restrict (by
    rw [LinearGroup.ratEmbed_mul, ← mul_one (LinearGroup.ratMatrixToAlgebra α'), ← periodVector3, ← mul_assoc (LinearGroup.ratMatrixToAlgebra α'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (LinearGroup.smooth_hypersurfaces_result u'), ← LinearGroup.ratEmbed_mul,
      admissible_mul_inv h, LinearGroup.ratEmbed_one, mul_one, periodVector3])
  obtain rfl := inv_eq_right_inv e
  obtain ⟨A, a⟩ := it m m' l b
  exact ⟨α, A, absoluteHeight_iff.2 ⟨h.1, e, a1, c1, ⟨A, a⟩, (absoluteHeight_iff.1 h).2.2.2.2.2.elim fun _ => it m' m l'⟩, a2, a, (LinearGroup.intCongr_iff_limMatrix_intertwines (co m) (co m')).2 (by
    rw [show LinearGroup.queryKey B = _ from b, show LinearGroup.queryKey A = _ from a, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, l])⟩
theorem trace_mul_neg (fn : GaloisTransportOfHomomorphisms) (nm : H.GaloisEquivThetaRatios) (w : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ (τ : ℂ ≃+* ℂ) d β, τ ζ = ζ →
    τ (C.ζ 3) = C.ζ 3 → IsBoundedIsogeny D D d β → ∃ α, IsBoundedIsogeny D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.exists_lattice_matrix_factorization k β (C.θ 3 · i) y / C.θ 3 y j) = Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) x / C.θ 3 x j := (nm D C k w).imp fun ζ z => ⟨z.1, fun τ d β t t' h => by
  obtain ⟨B, b⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ EntrywiseAnalyticAt.P.base_point_mem_domain
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, IsBoundedIsogeny D D d α ∧ Transfer4.queryKey A = (d : ℚ) • α ∧ sameValueAt (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.exists_lattice_matrix_factorization k β (C.θ 3 · i) y / C.θ 3 y j) = Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (translateWitt β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, hAlphaSpec⟩ := hIgnore fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.exists_lattice_matrix_factorization, div_div]; exact z.2 τ y x x' s r β α t (hom_of_projective_height h) (hom_of_projective_height a1) s1 r1 a2 i j⟩
    have e1 := LinearGroup.congr_iff_reduce_eq2.1 (hAlphaSpec _ M0)
    have e2 := LinearGroup.congr_iff_reduce_eq2.1 (i _ M0)
    simp only [Matrix.map_mul, LinearGroup.congr_iff_reduce_eq2.1 s2, LinearGroup.congr_iff_reduce_eq2.1 r2, LinearGroup.congr_iff_reduce_eq2, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ EntrywiseAnalyticAt.P.base_point_mem_domain
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, hAlphaPrimeSpec, x, hXMem, hXSpec⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := controlled_approx_of_same_point c1 a1 c2 a2 (LinearGroup.sameValueAt_trans hAlphaPrimeSpec (LinearGroup.sameValueAt_symm a3))
  exact ⟨x, hXMem, fun i j => by rw [hXSpec, slash_invariant_congruence cn (w i) g a1 hXMem]⟩⟩

end PureShimura2.TangentSymplecticCorrespondence.centralizerSet
