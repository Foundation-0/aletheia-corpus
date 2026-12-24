/- Reading edition
Bounds heights of subvectors whose ratios lie in a number field, builds common field
extensions of controlled degree, and converts height bounds into integral size bounds for
theta values.
-/

import P.MixedShimura.A.AugmentedThetaGaloisShift

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility GlobalSections2)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem bounded_annihilating_of_ratios (h0 : GlobalSections2) {κ : Type} [Fintype κ] {k : Special2.ComplexSubfield} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : firstRadius k x) (ne : x ≠ 0) :
    HasBoundedAnnihilatingPolynomial (coordinateRatio x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem subvector_height_bound (h0 : GlobalSections2) (h1 : HeightAxioms) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : Special2.ComplexSubfield} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : firstRadius k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    HasBoundedAnnihilatingPolynomial y ∧ projectiveHeight y ≤ projectiveHeight (coordinateRatio x) ∧ firstRadius k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = coordinateRatio x (f a, f b) := fun a b => by rw [coordinateRatio, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (le_zero_of_root_unity_multiples fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (bounded_annihilating_of_ratios h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem exists_common_field_extension4 {I : Type} [Fintype I] (k : Special2.ComplexSubfield) [FiniteDimensional ℚ k] {P : I → Special2.ComplexSubfield → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : Special2.ComplexSubfield, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : Special2.ComplexSubfield, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : Special2.ComplexSubfield, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, routing_lower_bound, hLSpec⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (hLSpec i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul routing_lower_bound (d a)

theorem integral_size_of_height (h0 : GlobalSections2) (hCombined3 : ThetaMatrixArithmetic.IntegralScalingHeightBound) {M : ℕ} {k : Special2.ComplexSubfield} {τ : CoordinateFamily g} (hk : Support2 M k τ) (ne : thetaConstantAtLevel M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : projectiveHeight (thetaConstantAtLevel M τ) ≤ X) : HasIntegralHeightBound M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have hRatioFunNeZero : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := hCombined3 k _ _ hRatioFunNeZero
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, hRatioFunNeZero, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / thetaConstantAtLevel M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem exists_translate_norm_lower_bound {M : ℕ} (M0 : 0 < M) {τ : CoordinateFamily g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ C) (P x) :
    ∃ a, ‖ThetaAndLieBounds.realOrder τ x‖ ≤ Real.exp (C + t) * ‖valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖eval2 M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [genericFiber_eq_valClosure] at a1 a2
  rw [valClosure, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : SymplecticIndex g → ℤ) = 0 from rfl, shift_survives_zero_eq_self] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem mulVec_diagonal_basis_eq_row (v : MixedShimura2.IsPowerProductForm g r ℝ) (j : Fin r) : (v *ᵥ fun i => (pairIndicator (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [pairIndicator, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem row_spans_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : SpannedByBounded U X) (le : X ≤ Y) : SpannedByBounded U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem arithmetic_bound_assembly : VectorBoundsFromBaseData := by
  intro ⟨f, hCombined3, _, hFSpec, _, b, _⟩ h0 h1 n1 hInputBound matrixBlock pt dg progression2 hBeta20 gp c1 g c c0
  refine frobeniusData_mono (frobeniusData_and2 (frobeniusData_and2 (hBeta20 g c c0) (gp g)) (frobeniusData_and2 (b.2.2.1 g c c0) (f.hSetup g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, hBeta20⟩, C, gp⟩, ⟨C₀, C0, lo⟩, hAuxBound, -⟩ r
  obtain ⟨m, e₂, matrixBlock⟩ := matrixBlock (SymplecticIndex g)
  obtain ⟨e₃, dg⟩ := dg (SymplecticIndex g)
  obtain ⟨e₄, progression2⟩ := progression2 (SymplecticIndex g) M (m * r) hAuxBound M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (SymplecticIndex g) M hAuxBound M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (SymplecticIndex g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : IsPolynomiallyBounded fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst hZDef hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, hV, _⟩ ⟨_, hKSpec, hXSpec, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace hZDef := congrFun hZDef X
  replace he := he X
  beta_reduce at hp hδ hβ hZDef he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have hTwoDvdM : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ hAuxBound
  have d := frame_distance_estimate f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N hPos13 neg_one_zpow_mul_self3 y => genericFiber_eq_valClosure N _ y ▸ (b.1 g N hPos13 neg_one_zpow_mul_self3 _ hr.1).1 y
  simp only [genericFiber_eq_valClosure] at co
  have z0 : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, v *ᵥ augmentedCoords 0 = 0 := fun v => by simp [show augmentedCoords (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have hMulVecSingle : ∀ (v : MixedShimura2.IsPowerProductForm g r ℝ) j, v *ᵥ augmentedCoords (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, augmentedCoords, Pi.single_apply]
  have nu : thetaConstantAtLevel M (tau2 T) = valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder (tau2 T)) M 0 := funext fun a => by
    rw [theta_level_eq_shifted (frame_distance_estimate f) hr.1]
    simp [valClosure, twistedTranslate, logDeriv2, expTwoPiI_zero]
  have s0 := subvector_height_bound h0 h1 rk (ne M M0 hTwoDvdM 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have hDiagCoeff := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [mulVec_diagonal_basis_eq_row] at hDiagCoeff
  have s1 := fun j => subvector_height_bound h0 h1 rk (ne M M0 hTwoDvdM ((lowerUnit T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (GaloisActionOnDomainPoints.ex_ne_zero _) (hDiagCoeff j)
  clear co hDiagCoeff b hFSpec hT rk
  generalize tau2 T = τ at *
  generalize lowerUnit T = v at *
  have hk : Support2 M k τ := ⟨hr.1, hKSpec, hXSpec, fun a b => by rw [valueRatio, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨hScaledNOneLe, hTagCapacity, hFirstIndexCardLe, 𝔩, hl, hConstructionCostLe⟩ := hBeta20 τ k _ hr hk (integral_size_of_height h0 hCombined3 hk (nu ▸ ne M M0 hTwoDvdM 0) dX (nu ▸ s0.2.1.trans hX))
  clear hBeta20
  have hFinrankPowLeP : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := matrixBlock _ _ p T'.right_base_of_compatible_forms d.1 (Nat.cast_nonneg _) (small_mono4 hFirstIndexCardLe hFinrankPowLeP)
  clear matrixBlock
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have hDLeDelta : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : arithmeticSubgroup (ThetaAndLieBounds.realOrder τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [ThetaMatrixArithmetic.cellsFromWires, survives]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (hInputBound.2 g τ hr.1) (a1 l).1 M0 hTwoDvdM
  have hPos13 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, routing_lower_bound, d2, r2⟩ := exists_common_field_extension4 k₁ (b := β) (P := fun (i : Fin (m * r)) K => firstRadius K (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (intToRat (upperRightBlock (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (hPos13 i.divNat)
    obtain ⟨K₁, _, u1, hUpper33, hKOneSpec⟩ := exists_field_with_root_of_unity k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := hPos13 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, hKOneLeKTwo, hKTwoDegreeBound, y2⟩ := dg _ _ _ K₁ _ _ T' (hPos13 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, hKTwoLeKThree, hKThreeDegreeBound, hBound38⟩ := dg _ _ _ K₂ _ _ T' (hPos13 _) fun σ hσ => G K₂ (u1.trans hKOneLeKTwo) σ hσ 0
    rw [hMulVecSingle] at y2
    rw [z0] at hBound38
    refine ⟨K₃, inferInstance, hKThreeDegreeBound.trans ((Nat.mul_le_mul_right _ (hKTwoDegreeBound.trans (Nat.mul_le_mul_right _ hKOneSpec))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (hKTwoLeKThree (hKOneLeKTwo hUpper33)) (fun a b => hKTwoLeKThree (y2 a b)) hBound38 a b)⟩
    have := hDLeDelta i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, neg_one_zpow_mul_self3, -, hFamilySpec⟩ := n1 _ _ _ g T' (ThetaAndLieBounds.two_pow_d_le_D g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ projectiveHeight (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (projectiveHeight (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have hCastLeZ : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := progression2 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (intToRat (upperRightBlock (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (ThetaAndLieBounds.two_pow_d_le_D g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => hCastLeZ p (by omega) ((abs_neg _).trans_le ((hScaledNOneLe i j).trans hFinrankPowLeP))) s0.1 (hCastLeZ X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have hSingleDivisor := (hFamilySpec _ ((neg_one_zpow_mul_self3 _).2 (s1 i.modNat).1)).1 _ (hPos13 i.divNat) (dvd_mul_left _ _)
      have hZeroDivisor := (hFamilySpec _ ((neg_one_zpow_mul_self3 _).2 s0.1)).1 _ (hPos13 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 hSingleDivisor.1 hZeroDivisor.1).imp_right fun h => hCastLeZ (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (SymplecticIndex g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (SymplecticIndex g))
      push_cast
      linarith [hSingleDivisor.2, hZeroDivisor.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (exists_translate_norm_lower_bound M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (hCastLeZ (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (hTagCapacity.trans hFinrankPowLeP) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ routing_lower_bound r2)
  obtain ⟨q, v₀, U, q0, hUpper33, y2, hBound38, hUSpec⟩ := c1 τ hr.1 v (fun l => upperRightBlock (A l)) D ((Z + 2) ^ e₄ + δ) hV (fun l => ⟨(a1 l).1.1,
    (hDLeDelta l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have hPLePow : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, small_mono4 hConstructionCostLe (hFinrankPowLeP.trans hPLePow), small_mono4 hFirstIndexCardLe (hFinrankPowLeP.trans hPLePow), q0, hUpper33.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), row_spans_mono hBound38 he, hUSpec⟩

end MixedShimura2.MixedArithmeticBounds
