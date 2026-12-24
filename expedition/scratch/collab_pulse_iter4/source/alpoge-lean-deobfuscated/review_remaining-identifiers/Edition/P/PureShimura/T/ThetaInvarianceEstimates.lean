/- Reading edition
Derives several statements from projective theta image invariance and special linear
hypotheses, including norm control of isogeny degrees and closure of congruence sets under
integral group multiplication.
-/

import P.PureShimura.S.SlashActionAndCosetFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix hiding inv_zpow
open PureShimura2.LatticeModel PureShimura2.LatticeModel.K Filter
open MvPolynomial hiding funext
open Transfer4 (RulePiece Eqv queryKey CoordDual digitIndex IsAdaptedPoint)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open EntrywiseAnalyticAt.P (relMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d M k κ j : ℕ} {α β : SquareMatrix D.n ℚ} {f : Vec2 D.n ℝ → ℂ} {x : Vec2 D.n ℝ}

theorem height_degree_relation (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (algRoot : CharacterizationStatement) : ThetaCoordinateCompatibility := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', hKPrimeSpec, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.IsAutomorphicForm M (k * κ) f → ∀ᶠ j : ℕ in atTop, CoordDual C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (boundedStepPoints v cn sl hyPolar w m a).mono fun j h => (coordDual_iff_homogeneous_and_bound v (homogeneousCoefficients_component w) h3).2 ⟨⟨(relMatrix D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((coordDual_iff_homogeneous_and_bound v (homogeneousCoefficients_component w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.IsAutomorphicForm M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (homogeneousCoefficients_mul2 (homogeneousCoefficients_pow2 (homogeneousCoefficients_component ⟨hKPrimeSpec, w'⟩ i) k.pred) (homogeneousCoefficients_component ⟨hKPrimeSpec, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (algRoot D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ homogeneousCoefficients_pow2 ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := pos_valuation (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (pos_valuation v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := homogeneous_of_dvd_level (homogeneousCoefficients_component w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hKPrimeSpec.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.IsAutomorphicForm M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (homogeneousCoefficients_mul2 ((coordDual_iff_homogeneous_and_bound v (homogeneousCoefficients_component w) h3).1 a).1 (homogeneousCoefficients_pow2 t (κ * l))))
  obtain ⟨Q, hBoundedPreds, hQSpec⟩ := (w' (k * κ) _).1 ((congrArg (D.IsAutomorphicForm M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (homogeneousCoefficients_pow2 t (κ + κ * l)))
  exact ⟨_, P, Q, p1, hBoundedPreds, (hQSpec y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← hQSpec y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem hNonneg6 (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) : HeckeFinitenessAssembly := fun hBase cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := IsBoundedIsogeny D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (exists_lattice_matrix_factorization k β (C.θ 3 · i) y) ≤ p ^ a * digitIndex C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (hom_of_projective_height b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((hBase D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (exists_lattice_matrix_factorization k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact homogeneous_of_dvd_level (s k _ (homogeneousCoefficients_component w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (pos_valuation v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (digitIndex C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, IsBoundedIsogeny D D (p ^ j) α → ∀ y ∈ D.X, digitIndex C v (translateWitt α y) ≤ p ^ a * digitIndex C v y * v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : IsBoundedIsogeny D D (p ^ j) β := by
      have := isogeny_trans (height_of_mem_congruence (inv_mem g)) b
      rwa [e, ← mul_assoc, show castMap2 γ⁻¹ * castMap2 γ = 1 from (L.cast_integral_matrix_inv_products γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := pos_valuation (C := C) v (x := translateWitt α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← slash_invariant_congruence cn (homogeneousCoefficients_component w i) g b' z, ← e, exists_lattice_matrix_factorization, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (factor_ne_zero_and_cocycle cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, homogeneousCoefficients_component w, fun α b y z y' z' => ?_⟩
  have hPointBound := u _ (admissible_inv b) (translateWitt α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((factor_ne_zero_and_cocycle cn b z').2 α⁻¹)
  simp only [admissible_inv_mul b, rat_cast_single_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← rational_action_mul, admissible_inv_mul b, rational_action_one] at hPointBound
  have n1 := (pos_valuation (C := C) v z).1
  have hBound62 := (pos_valuation (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left hPointBound (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (digitIndex C v (translateWitt α y') * (v.ν (D.idx5 (ratMatrixToComplex α) y) ^ k * digitIndex C v y))) * c⟩

theorem densityProperty_complexify_of_height (hp : p.Prime) (h : IsBoundedIsogeny D D (p ^ j) α) {q} : densityProperty q 1 (auxWidth p α) := by
  simpa only [Nat.cast_pow, norm_pow, hNormLeR hp, one_pow, inv_one] using entry_bound_of_admissible (q := q) h
theorem mul_mem_diagonalEqualizer_of_congruence (hp : p.Prime) {γ δ : IntGL D.n} {k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h : α ∈ diagonalEqualizer D j M k) (g : γ ∈ D.level2 M) (g' : δ ∈ D.level2 M) :
    castMap2 γ * α * castMap2 δ ∈ diagonalEqualizer D j M k :=
  ⟨by simpa only [one_mul, mul_one] using isogeny_trans (isogeny_trans (height_of_mem_congruence g) h.1) (height_of_mem_congruence g'), congruentMod_iff_entry_bounds.2 fun q => by
    simpa only [one_mul, mul_one, adelic_map_mul] using ((congruentMod_iff_entry_bounds.1 (congruent_one_of_mem_congruence g hp) q).computable_nat_mul (congruentMod_iff_entry_bounds.1 h.2 q) (norm_nonneg _) (entry_bound_one_castInt γ)
      ((congruentMod_iff_entry_bounds.1 h.2 q).symm.entry_bound_one_of_close (norm_natCast_le_one5 q M) (densityProperty_complexify_of_height hp h.1))).computable_nat_mul (congruentMod_iff_entry_bounds.1 (congruent_one_of_mem_congruence g' hp) q) (norm_nonneg _)
        ((entry_bound_one_castInt γ).densityOne_mul (densityProperty_complexify_of_height hp h.1)) one_entries_norm_le_one⟩

theorem pairing5 (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) : BlockDiagonalFactorization := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, hTSpec⟩ := (finite_coset_representatives D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (coordDual_iff_homogeneous_and_bound v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hNormLeR := fun x q => (pos_valuation (C := C) v (x := x) q).1
  have hXInvariant : ∀ β ∈ diagonalEqualizer D j M u, ∀ y ∈ D.X, translateWitt β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℝ, ∀ β y, R β y = digitIndex C v (translateWitt β y) / (v.ν (D.idx5 (ratMatrixToComplex β) y) ^ k * digitIndex C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ diagonalEqualizer D j M u, ∀ y ∈ D.X, 0 < v.ν (D.idx5 (ratMatrixToComplex β) y) ^ k * digitIndex C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (factor_ne_zero_and_cocycle cn b.1 q).1) k) (hNormLeR y q)
  have sc : ∀ β ∈ diagonalEqualizer D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ hBaseMemX⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, hBound62⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (hNormLeR _ (hXInvariant β b _ hBaseMemX)) (dp β b _ hBaseMemX)).trans_le (u _ hBaseMemX)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ hBound62), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, hBaseMemX, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using hTSpec
  have s0 : ∀ y ∈ D.X, 0 ≤ budget C v κ f y ∧ budget C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (hNormLeR y q) κ).le, (div_le_one (pow_pos (hNormLeR y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ diagonalEqualizer D j M u, ∀ y ∈ D.X, exists_lattice_matrix_factorization (k * κ) (ρ β) f y = exists_lattice_matrix_factorization (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← slash_invariant_congruence cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ diagonalEqualizer D j M u, ∀ y ∈ D.X, budget C v κ f (translateWitt (ρ β) y) = budget C v κ f (translateWitt β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := hXInvariant _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (complexCast_castInt γ ▸ (factor_ne_zero_and_cocycle cn (height_of_mem_congruence g) z).1)).ne'
    rw [congrArg (translateWitt · y) e, rational_action_mul, mulVec_castInt_eq, budget, budget, f1.2 γ g _ z, show digitIndex C v (act2 γ _) = _ * digitIndex C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (roundedWeight_le_scaled h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have hTermInSpace : ∀ β ∈ T, (fun y => c β ^ κ * exists_lattice_matrix_factorization (k * κ) β f y) ∈ relMatrix D := fun β b =>
    (relMatrix D).smul_mem (((sl D _ (hom_of_projective_height (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, budget C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * exists_lattice_matrix_factorization (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * budget C v κ f (translateWitt β y) := fun y q => by
    rw [budget, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (hNormLeR _ (hXInvariant β (t2 b) y q)).ne'
    simp only [hR, exists_lattice_matrix_factorization, budget, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ budget C v κ f (translateWitt β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (hXInvariant β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (hXInvariant β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (hXInvariant β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * exists_lattice_matrix_factorization (k * κ) β f y, ne.card_pos, t1, (coordDual_iff_homogeneous_and_bound v w h3).2 ⟨⟨(congrArg (· ∈ relMatrix D)
    (Finset.prod_fn T _)).mp ((relMatrix D).prod_mem hTermInSpace), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (hNormLeR y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (hXInvariant _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * castMap2 γ ∈ diagonalEqualizer D j M u := fun β b => by
      simpa only [show castMap2 (1 : IntGL D.n) = 1 from L.cast_integral_matrix_one, one_mul] using mul_mem_diagonalEqualizer_of_congruence v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * castMap2 γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show castMap2 1 = 1 from L.cast_integral_matrix_one, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := SquareMatrix D.n ℚ) _ (L.cast_integral_matrix_inv_products γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← castGL_mul, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← mulVec_castInt_eq, slash_cocycle cn (height_of_mem_congruence g) q, Finset.prod_mul_distrib, Finset.prod_const, complexCast_castInt]
    rw [Finset.prod_nbij (f := fun β => exists_lattice_matrix_factorization (k * κ) (β * castMap2 γ) f y) (g := fun β => exists_lattice_matrix_factorization (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have hContinuous := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.idx5 (ratMatrixToComplex β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * exists_lattice_matrix_factorization (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((hContinuous _ ((ho D).1 _)).pow _) (pow_ne_zero _ (factor_ne_zero_and_cocycle cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        hContinuous _ (hTermInSpace β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (hXInvariant β b))).trans ((((LinearMap.toContinuousLinearMap (realMatrix β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (realMatrix β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [exists_lattice_matrix_factorization, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => budget C v κ f (translateWitt β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (hXInvariant β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (hXInvariant β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end PureShimura2.TangentSymplecticCorrespondence.Q
