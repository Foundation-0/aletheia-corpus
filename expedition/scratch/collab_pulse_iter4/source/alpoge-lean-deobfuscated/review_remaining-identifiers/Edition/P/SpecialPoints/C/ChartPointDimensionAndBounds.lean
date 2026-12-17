/- Reading edition
Bounds the number of chart directions by the ambient dimension using linear independence
and controls the complexity of the associated point map.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.C.CuspNeighborhoodBounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods
open PureShimura2 Matrix Complex Filter K PureShimura2.L PureShimura2.Z.Lattice5
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
variable {D : Datum2} {a : D.NilpotentConeData} {R b : ℕ}

instance rankDistanceChartPoint {s : Sc} {i j k l : ℕ} {α : Type} [FiniteCoords ℝ α] [levelPowerOperator s a.m k] [levelPowerOperator s D.n j] [∀ x y, levelPowerOperator s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : polyQbar ℝ s f i] : Place2 ℝ s (fun p => a.coordVal (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (inferInstance : Place2 ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem hMBound9 (a : D.NilpotentConeData) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem cusp_bound_of_bounded_coords (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywise : EntrywiseAnalyticAt.SideFactorFamily) (h : isBoundedDatum D R) (l : A 300 R ≤ b) (c : ValuationMatrixBounds.smallCols R a) : natSmulCancels R b a := by
  have B := h.1
  have := everyAtom.real_equivalence_extension.hcLe3 B
  have : DomainSizeBound (hcLe3 B) D 0 := ⟨h⟩
  have : levelPowerOperator (hcLe3 B) a.m 0 := ⟨(hMBound9 a).trans h.2.1.1⟩
  have : ∀ x y, levelPowerOperator (hcLe3 B) (a.N x y).natAbs 0 := fun x y => .abs2 (c.N x y)
  obtain ⟨ρ, hRhoBound, e⟩ := c.K
  have : levelPowerOperator (hcLe3 B) ρ 0 := ⟨hRhoBound⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, hPiAux, hPiSpec⟩ := c.inducedMap
  have : ∀ i, K.smallCols ℚ (hcLe3 B) (π i) 0 := fun i => .exists_lattice_matrix_factorization (p0 i)
  have hOneLeR : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (Setup6.A_comp_eq_add.trans_le (Setup6.ack_iterate_mono_index (by omega))).trans l
  have sq : ∀ {α : SquareMatrix D.n ℚ}, hasBoundedCoords ℚ ((hcLe3 B).affineLineGrading 20) α → ReducedFourVertexData b α := fun q => rational_matrix_bound_mono2 (fun i j => q (i, j, ())) ((Setup6.ack_iterate_mono_index (by decide)).trans l)
  have iso := hPiSpec R (Nat.cast_pos.2 hOneLeR)
  have hPiAtR := top a p1 hPiAux R
  have sα : K.smallCols ℚ (hcLe3 B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 hOneLeR).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact degreeBlock _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso hPiAtR sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖realMatrix α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, hasFamilySizeWithAdvice D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine real_eventual_of_bound (Setup6.hundred_le_lam B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖realMatrix α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, hasFamilySizeWithAdvice D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact predicate_bound_of_prod_unit (hcLe3 B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, hUSpec, hU⟩ := profile_norm_linear_bound a
    obtain ⟨V, hVSpec, hV⟩ := exists_cusp_parameter_bound cn a
    obtain ⟨W, hW⟩ := center2 a (by positivity) hPiAtR
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hOneLeR
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add exists_singleton_norm_lower_bound ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.hCompact2.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le hVSpec (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : IsAut2 D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (realAut_inv_of_intAut g) fun j => exists_coord_ge_one_of_ne_zero γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z hOneLeZ2 => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := real_eventual_of_bound (Setup6.hundred_le_lam B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.IsAdjointDomainShift (a.coordVal z) x y)
      (by simp only [mk]; exact predicate_bound_of_prod_unit (hcLe3 B) 150) (by
        obtain ⟨η, hEtaSpec, O, -, o, k, -⟩ := hEntrywise D 1 a a.K one_pos a.hCompact2.1 a.hCompact2.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z hOneLeZ2
        refine k x (a.hCompact2.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (hOneLeZ2 j)) ((inv_pos.2 hEtaSpec).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ hEtaSpec).1 l]) (b := (hcLe3 B).affineLineGrading 151) Setup6.A_comp_eq_add.le
    have dvd_of_hat_eq_zero : ∀ j, -1 ≤ ((hcLe3 B).affineLineGrading 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((Setup6.ack_iterate_mono_index (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (hOneLeZ2 j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z dvd_of_hat_eq_zero
    exact ⟨y, q, real_eventual_pair_of_bound (Setup6.hundred_le_lam B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((hcLe3 B).affineLineGrading 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.IsAdjointDomainShift (a.coordVal z) x y → ‖y‖ ≤ p.2 ∧ ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.idx5 (D.e2 (a.coordVal z)) x‖)
      (by simp only [mk]; exact predicate_bound_at_level (hcLe3 B) 200) (translateWitt cn a E) (fun t t' u _ l k x hx z hOneLeZ2 dvd_of_hat_eq_zero => k x hx z hOneLeZ2 (dvd_of_hat_eq_zero.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z dvd_of_hat_eq_zero le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := exists_coord_ge_one_of_ne_zero 1 (a.ind.ne_zero j)
      rwa [show hgZero2 ℝ (1 : IntGL D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [act2, mulVec_mulVec, (cast_integral_matrix_inv_products γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.smallCols ℚ (hcLe3 B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(shift2 a ν rfl).1, sq (degreeBlock _ 20)⟩, (shift2 a ν rfl).2⟩

theorem dist_sq_le_of_segment (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywise : EntrywiseAnalyticAt.SideFactorFamily) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : scaleFactor5 (hxPolar F) :=
  fun _ R _ h l _ c => cusp_bound_of_bounded_coords cn hEntrywise h ((aLeM g (by decide) R).trans l) c

end PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods
