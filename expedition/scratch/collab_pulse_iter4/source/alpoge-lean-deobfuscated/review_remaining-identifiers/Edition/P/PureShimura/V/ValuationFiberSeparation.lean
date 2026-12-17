/- Reading edition
Shows that when slot values of a finite level structure agree modulo a valuation coprime
to the level, the corresponding fiber indices coincide, then derives the explicit
stabilizer constants.
-/

import P.SpecialPoints.A.AlgebraicPointsAndHeightTransfer
import P.PureShimura.S.SpecializationSeparationBounds
import P.Siegel.M.ModelCoordinateIntegralityBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.H.SpecializationSeparation
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H.HeightBoundedAlgebraics PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness
open Siegel2.F (embed2)
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
open PureShimuraBounds2.EffectiveResidueSeparation (Place2)
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem valuation_separates_slots (hm : SlotPermutationRigidity) (bound_of_combined_polynomial_families : PureShimuraBounds2.EffectiveResidueSeparation.PolynomialGrowthBound2) (hz : zFamily C ζ) (m : ℕ) (G : ControlAssignment (Option (Option (Fin (C.r 3))))) {Z : ℕ} (hSpecialLinear8 : GrowthBounds.ScaleAtLeast65536 Z)
    (l1 : G.n ≤ Z) (routing_lower_bound : G.M ≤ Z) (exists_singleton_norm_lower_bound : m ≤ Z) (hRLeZ3 : C.r 3 ≤ Z) (int : ∀ i, PureShimuraBounds2.EffectiveResidueSeparation.Condition G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = zetaThetaCoord C ζ c₀ x o) : ∀ Y (Λ : Σ l, BoxOutputIndex C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ GrowthBounds.E 1 (GrowthBounds.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : integralClosureSubring G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = zetaThetaCoord C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← map_aeval8, e, map_zero]
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds2.EffectiveResidueSeparation.exists_common_annihilator_family hSpecialLinear8 ((Fintype.card_fin _).trans_le hRLeZ3) fun c => int (some (some c))
  replace bound_of_combined_polynomial_families := bound_of_combined_polynomial_families G.n Z hSpecialLinear8 l1
  have hEMono : GrowthBounds.E 1 Z ≤ GrowthBounds.E 2 Z := GrowthBounds.up le_rfl
  have hTowerLower : G.n ^ G.n + (m + 2) ≤ GrowthBounds.E 1 Z := PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hSpecialLinear8
  have hEStep := GrowthBounds.le_E 1 Z
  replace hSpecialLinear8 := hSpecialLinear8.E 2
  generalize GrowthBounds.E 2 Z = c2 at bound_of_combined_polynomial_families hEMono hSpecialLinear8 ⊢
  generalize GrowthBounds.E 1 Z = c1 at hq hEMono hTowerLower hEStep
  have y := ((Place2.id2 (X := c2)).add (Place2.const c1)).add (Place2.const G.M)
  have he := ((Place2.const (X := c2) G.M).add ((Place2.id2.mul Place2.id2).mul ((((Place2.const (X := c2) (m + 2)).add (y.mem_roots_map_of_eval_eq_zero.mem_roots_map_of_eval_eq_zero.add (Place2.const 1))).add
    ((((((Place2.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex hSpecialLinear8
  clear hEMono hTowerLower hEStep l1 routing_lower_bound exists_singleton_norm_lower_bound hRLeZ3
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := exists_bounded_poly_lift Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := exists_finset_bounding_root_diffs G.bas (Y := Y + c1 + G.M) (small_mono31 hq' (by omega)) (small_mono31 hq (by omega)) G.pos
    (le_two_pow_of_le_of_exponent_le Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(diagonalEqualizer.coord3 i).mono (by omega) (one_le_two_pow_real _), var_mem_adjoin _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ scaledRootBound Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have hVMem : ∀ a, V a ∈ integralClosureSubring G.x := fun a => mem_of_natCast_mul_mem2 (pow_pos G.pos (scaledRootBound Y')) (rational_hull_of_integral (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : integralClosureSubring G.x →+* ℂ) a b, val φ (G.M ^ scaledRootBound Y' * (V a - V b)) = G.M ^ scaledRootBound Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [val_mul52 φ (pow_mem (natCast_mem _ _) _) (sub_mem (hVMem a) (hVMem b)), valuation_pow2 φ (natCast_mem _ _), val_natCast2,
      val_sub19 φ (hVMem a) (hVMem b)]
  have sp := fun x a b => spec (x := x) (A := integralClosureSubring G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (scaledRootBound (scaledRootBound Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (integralHull G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ scaledRootBound Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : integralHull G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (bound_of_combined_polynomial_families G.K G.x (Fin m) (fun a => G.M ^ scaledRootBound Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => boundedAlgebraic_mono ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrank_adjoin_le_orbit_card_pow G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have hEvalZero : ∀ (φ : integralClosureSubring G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← val_aeval6 φ G.mem_adjoin, e, val_zero2]
    obtain ⟨s, hs⟩ := exists_ringEquiv_of_minpoly_root hz.1 (b := val φ (G.ξ (some none))) (by
      have := hEvalZero φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [map_aeval8, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_comp φ s.toRingHom _).trans hs) (hEvalZero _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.mem_adjoin _) hVMem c
    by_contra! z
    refine ne (g.1.injective (eq_of_forall_U_eq Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_comp, val_comp, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 neg_one_zpow_mul_self3 using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 Nat.lt_two_pow_self.le (prod_le_two_pow_card_mul n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.mem_adjoin _) hVMem c
  have hDvdUp := isUnit_of_dvd2 (dvd_mul_right _ _) u
  have hValMemO : ∀ y : integralHull G.x, val φ y ∈ O := fun y => mem_integral_hull_iff.1 (val_mem_adjoin_of_mem φ (var_mem_rational_hull _) (rational_hull_of_integral y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.right_base_of_compatible_forms i
    refine mem_of_unit_mul_mem4 hDvdUp ?_
    rw [← val_natCast2 φ, ← val_mul52 φ (natCast_mem _ _) (var_mem_rational_hull _ i), ← hf]
    exact (val_aeval6 φ G.mem_adjoin f).symm ▸ aeval_mem O d f
  let ψ : integralHull G.x →+* O := (φ.comp (Subring.inclusion fun _ => rational_hull_of_integral)).codRestrict O fun y => val_of_cleared_denominator φ (rational_hull_of_integral y.2) ▸ hValMemO y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [val_of_cleared_denominator φ (rational_hull_of_integral y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (neg_one_zpow_mul_self3 (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, hDvdUp, one_pow, one_mul, hg, hg]
    simpa [BoxOutputIndex.slotDegree] using h i))
  rw [SubringClass.coe_natCast, val_natCast2] at this
  exact this.ne (isUnit_of_dvd2 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem effective_stabilizer_bounds_assembly : PureShimuraBounds2.EffectiveResidueSeparation.residueSeparationFromInputs := by
  intro hFactorEq _ hHeightGap bound_of_combined_polynomial_families eqn hm D C ζ hz m R hCentralizer hAux l Y Λ hY x a c₀ b
  classical
  have hSpecialLinear8 : GrowthBounds.ScaleAtLeast65536 R := hCentralizer.1
  have hCentralizerProp := hCentralizer.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ GrowthBounds.E 1 (GrowthBounds.E 2 (GrowthBounds.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, embed2 (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, embed2 (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, embed2 (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, hTraceBound, hTopGram, -, g⟩ := hHeightGap _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, embed2 (C.θ 3) c₀ x c)⁻¹ (zetaThetaCoord C ζ c₀ x)) 0 R hSpecialLinear8
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact hCentralizerProp)
    obtain ⟨p, p1, p2, hp⟩ := PureShimuraBounds2.EffectiveResidueSeparation.exists_point_matching_specialization hCentralizer hTraceBound g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((HasPermutationExpansion.X none).mul (Siegel2.uniformHeightOrSubspace.I.boundedPoly_prod T fun c => some (some c))).sub2 (HasPermutationExpansion.one2.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, neg_one_zpow_mul_self3⟩ := valuation_separates_slots (c₀ := c₀) hm bound_of_combined_polynomial_families hz m G (hSpecialLinear8.mono hTraceBound) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, embed2 (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [map_aeval8, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = zetaThetaCoord C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, le_two_pow_of_le_of_exponent_le n1 (Nat.pow_le_pow_right (by omega) (GrowthBounds.E_mono 1 (GrowthBounds.E_mono 2 hTopGram))), fun O u d t2 =>
      neg_one_zpow_mul_self3 x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (mem_all_valuation_iff_integral (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 neg_one_zpow_mul_self3 using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, le_two_pow_of_le_of_exponent_le (prod_le_two_pow_card_mul n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    neg_one_zpow_mul_self3 ⟨T, t1⟩ O (isUnit_of_dvd2 (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [GrowthBounds.E_comp, GrowthBounds.E_comp]
  have := GrowthBounds.le_E (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le (hSpecialLinear8.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((GrowthBounds.E_comp ..).le.trans (hFactorEq _ R hSpecialLinear8 (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hSpecialLinear8)))
end PureShimura2.H.SpecializationSeparation
