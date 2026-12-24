/- Reading edition
Establishes models for complex points, lifts algebraic numbers of bounded height through
field embeddings, and transfers polynomial vanishing from specialized values back to
generic coordinates under height and independence hypotheses.
-/

import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.Siegel.E.ExplicitExponentsForModelExistence

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.EffectiveResidueSeparation
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H PureShimura2.H.HeightBoundedAlgebraics
open GrowthBounds hiding permutation_expansion_mono
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness polyEval2 rat_poly_eval_eq_aeval polyEval_mem_of_gens_mem
attribute [local irreducible] GrowthBounds.E

theorem exists_model_for_points : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), GrowthBounds.ScaleAtLeast65536 P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      ImportedModel S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := exists_bounded_exponent_reduction PolynomialCoefficientEstimates.weight_polynomial_matrix_bound everyAtom.shear_to_monic_leading_term BoxAuxIndex.projective_height_properties everyAtom.denominator_clearing_bound3
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 BoxAuxIndex.projective_height_properties S (Z := E k P) (show 2 ≤ P by have := nine_le_of_large hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, le_E _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 BoxAuxIndex.projective_height_properties S (show 2 ≤ P by have := nine_le_of_large hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, le_E _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, hfSpec⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ hfSpec hf e0
    obtain ⟨r, X, L, _, _, _, T, combined, ev, N, slotIndex, hDegLe, hEvSpec, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono hDegLe
    obtain ⟨newSystem, ξ, N', M'⟩ := st _ L T combined ev N X _ (by have := nine_le_of_large hX; omega) (le_trans (tower_bound_of_le (hP.E k)) hDegLe) M
    have heLeX : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := tower_bound_of_le hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((le_E k P).trans (le_E 1 _)).trans (hDegLe.trans newSystem),
      l.trans ((E_mono 1 hEvSpec).trans ?_), {M' with indep := indep_mono3 M'.indep ((E_mono k l).trans_eq (E_comp _ _ _))}⟩
    simp only [E_comp]
    exact E_mono_index (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem algebraic_height_mono (h : flagWeightsSatisfy X z) (l : X ≤ Y) : flagWeightsSatisfy Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem exists_int_multiple_integral (T : σ → L) (hX : GrowthBounds.ScaleAtLeast65536 X) (h : flagWeightsSatisfy X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ Condition T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact polynomial_bound_of_small_coeffs (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem monomial_one_bound {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : Height3.productCoeff (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow_real _))
variable [CharZero L] [IsAlgClosed L]
theorem exists_algebraic_preimage (j : L →+* ℂ) {z : ℂ} (h : flagWeightsSatisfy X z) : ∃ y, j y = z ∧ flagWeightsSatisfy X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem hInfStep {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : integralClosureSubring T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (Siegel2.F.complex_extensions_and_independence ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := copyIndex hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.left_independent_input_proof hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ integralClosureSubring T := fun a => mem_rational_hull_iff.2 fun O _ q =>
    (mem_all_valuation_iff_integral (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (Siegel2.F.complex_extensions_and_independence (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (val_of_cleared_denominator pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : integralClosureSubring T →+* ℂ}
theorem eq_zero_of_independent_values (hDataZ : GrowthBounds.ScaleAtLeast65536 Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : Condition T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, hFMem, hFDvd, hFSpec⟩ := exists_common_denominator8 (T := T) hDataZ {a} (le_trans (by simp) (nine_le_of_large hDataZ)) (by simpa using h)
    exact hFMem (ind F hFDvd (by rw [← val_aeval6 ev (var_mem_rational_hull T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (val_mul52 ev (rational_hull_of_integral (hFSpec   a (Finset.mem_singleton_self a)).mem_of_mem_polyImage) (rational_hull_of_integral h.mem_of_mem_polyImage)).trans (by rw [z, mul_zero])))
theorem change_support_weight_bound (hDataZ : GrowthBounds.ScaleAtLeast65536 Z) (gp : ∀ a, Condition T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, Condition T (ν * w i) Z) (g : Height3.productCoeff f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem2 b (rational_hull_of_integral (d i).mem_of_mem_polyImage)
  exact (mul_eq_zero.1 (gp _ (bounded_algebraic_relation _ τ L T w _ _ ν hDataZ a b c d (integral_of_bounded_poly hDataZ g)) (by
    rw [val_mul52 ev (pow_mem (natCast_mem _ _) _) (aeval_mem _ q f), val_aeval6 ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem support_card_le_of_total_degree_le6 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem factorial_multiple_integral (hX : GrowthBounds.ScaleAtLeast65536 X) {N : ℕ} (hPos13 : 0 < N) (hFactorialLe6 : N * X.factorial ≤ E 1 X) (h : flagWeightsSatisfy X z) :
    Condition T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := exists_int_multiple_integral T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.ratio_scalar_descends (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos hPos13 X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) hFactorialLe6) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem eval_eq_zero_of_specialization_eq_zero (hX : GrowthBounds.ScaleAtLeast65536 X) {κ : Type} [Fintype κ] (hCardLe59 : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (hPos13 : 0 < N) (hNPos4 : N ≤ X)
    (int : ∀ i, Condition T (N * ξ i) X) (gp : ∀ a, Condition T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : productCoeff X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have hFactorialLe6 : N * X.factorial ≤ E 1 X := tower_bound_of_le hX
  have f1 : X.factorial ≤ E 1 X := tower_bound_of_le hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := tower_bound_of_le hX
  have l1 := le_E 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := tower_bound_of_le (hX.E 1)
  have hStep := le_E 1 (E 1 (E 1 X))
  have cs := support_card_le_of_total_degree_le6 hP.1
  choose y theta_mem_projective_cone y2 hTagged using fun μ => exists_algebraic_preimage j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, Height3.productCoeff f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), poly_bound_sum_monomials (fun μ _ =>
      boundedPoly_mul (poly_bound_X _) (rename_bound _ (monomial_one_bound ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := change_support_weight_bound (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos hPos13 X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (nat_cast_bound2 (hX.E 1) f1)).up 1, fun μ => factorial_multiple_integral hX hPos13 hFactorialLe6 (y2 μ)⟩) (permutation_expansion_mono f2 (c2.trans hStep))
    ((v _ fun μ => (hj _ (hTagged μ)).symm.trans (theta_mem_projective_cone μ)).trans z)
  rw [← v j theta_mem_projective_cone, ← SpecializationSeparation.map_aeval8, this, map_zero]
end

theorem int_cast_bound_of_abs_le_one {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : flagWeightsSatisfy Y (c : ℂ) := algebraic_height_mono ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem rename_preserves_bound {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : productCoeff Y P) (l : 1 ≤ Y) : productCoeff Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using int_cast_bound_of_abs_le_one (c := 0) (by simp) l⟩
variable {D : PureShimura2.Datum2} {𝒞 : D.ThetaFamilyData} {ζ : ℂ} {R Z : ℕ}
theorem residueSeparationBound.mono {m c c' : ℕ} (h : residueSeparationBound 𝒞 ζ m c) (l : c ≤ c') : residueSeparationBound 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem exists_point_matching_specialization (h : BoundedInputData 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : ControlAssignment κ} {pt} (g : BoundedSpecialization2 s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (Siegel2.F.embed2 (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (Siegel2.F.embed2 (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have hOneLeY : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.ratIndicator x hx
  have t : ∀ c ∈ U, Siegel2.F.embed2 (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, val_zero2]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (rename_preserves_bound (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => algebraic_height_mono ((p1 P m).2 μ) l⟩ hOneLeY) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using hOneLeY), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using algebraic_height_mono z l
    · simpa using int_cast_bound_of_abs_le_one (c := -1) (by simp) hOneLeY
    · simpa using int_cast_bound_of_abs_le_one (c := 0) (by simp) hOneLeY⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end PureShimuraBounds2.EffectiveResidueSeparation
