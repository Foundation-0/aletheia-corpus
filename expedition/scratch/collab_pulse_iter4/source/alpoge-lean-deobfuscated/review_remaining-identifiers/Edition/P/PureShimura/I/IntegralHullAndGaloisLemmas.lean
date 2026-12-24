/- Reading edition
Collects lemmas on integral hulls, rescaled monic roots, algebraicity, coefficient bounds
under imported models, automorphisms matching polynomial relations, and Galois actions on
theta coordinates.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.Siegel.T.TranscendenceInputAssembly
import P.Siegel.M.ModelCoordinateIntegralityBounds
import P.Siegel.E.ExplicitCostBoundsArithmetic
import P.Siegel.G.GaloisMovedCoordinateTrichotomy
import P.Siegel.G.GaloisActionOnThetaValues
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.Siegel.G.GaloisFixedThetaValues

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem mem_of_mem_adjoin2 [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem left_independent_input_proof [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (baseKernel T) L := b.isAlgebraic_field
  have hFieldCountable : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem pow_mul_aeval_mem2 (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem monic_rescaled_root {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (intPolyEval x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (intPolyEval x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem integral_hull_scaled_mem {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ integralHull T) {a : L} (ha : a ∈ integralHull x) : ∃ k, N ^ k * a ∈ integralHull T := by
  obtain ⟨p, hp, e⟩ := mem_integral_hull_iff_integral.1 ha
  obtain ⟨q, hQCond, hQAux, hQBound, hQConclusion⟩ := monic_rescaled_root hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, mem_ic_of_monic_root hQCond (fun k => ?_) hQBound⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [hQConclusion k c]
    exact mul_mem (pow_mul_aeval_mem2 _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (hQAux ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [hQCond.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem integral_hull_le_of_mem {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ integralClosureSubring T) : integralHull x ≤ integralClosureSubring T :=
  fun _ ha => mem_rational_hull_iff.2 fun O h1 h2 => mem_integral_hull_iff.1 ha O fun i => mem_rational_hull_iff.1 (h i) O h1 h2
theorem is_algebraic_of_mem_hull [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ integralHull x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((mem_all_valuation_iff_integral (algebraMap ℚ L)).2 fun O c => mem_integral_hull_iff.1 ha O fun i => (mem_all_valuation_iff_integral _).1 (h i).isIntegral O c)
theorem hMulEvalBound [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : integralClosureSubring T →+* ℂ}
    (h : ImportedModel S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : HasPermutationExpansion f Y (2 ^ Y)) :
    diagonalEqualizer T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨pow_mul_aeval_mem2 _ (fun c => (h.hs (e c)).1) (PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => Siegel2.uniformHeightOrSubspace.I.coord_mem_integralClosure h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => Siegel2.uniformHeightOrSubspace.I.norm_eval_coord_le h φ h1 h2 (e c)
  rw [val_mul52 φ (pow_mem (natCast_mem _ N) _) (aeval_mem _ a1 f), valuation_pow2 φ (natCast_mem _ N), val_aeval6 φ a1, val_natCast2,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem exists_automorphism_matching_relations [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[baseKernel T] L) (E : IntermediateField (baseKernel T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (baseKernel T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (intPolyEval x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (intPolyEval x))
  have hKerLiftInjective := RingHom.kerLift_injective (intPolyEval x)
  have hOtherLiftInjective := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (intPolyEval x)) (f := intPolyEval x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift hKerLiftInjective, fun P => IsFractionRing.lift_algebraMap hKerLiftInjective _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift hOtherLiftInjective, fun P => IsFractionRing.lift_algebraMap hOtherLiftInjective _⟩
  have hK : ∀ y : baseKernel T, (y : L) ∈ α.fieldRange := fun y => mem_of_mem_adjoin2 _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := BoxAuxIndex.ext F L L α β (fun a => (mem_all_valuation_iff_integral α).2 fun O c => (mem_all_valuation_iff_integral (algebraMap (baseKernel T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have hPsiAeval : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => mem_of_mem_adjoin2 (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨hPsiAeval P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((hPsiAeval P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (intPolyEval x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ l Y : ℕ} {I : BoundedIndexData C m} {Λ : BoxOutputIndex C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : BoundedRepresentation Λ L} {ξ : Fin m → L}
theorem galois_fix_level_three_root (z : zFamily C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  mem_of_mem_adjoin2 ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem exists_root_of_pow_eq (ok : G.withinBounds I ξ) : ∃ p, IsBoundedMonic p Y ∧ ∀ j a, p.eval₂ (intPolyEval fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := ok.1.2 j
  have e : G.j.comp (intPolyEval fun c => ξ (I.u j c)) = intPolyEval (embed2 (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [intPolyEval] using cubic_constant_bound_le_n c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 scaled_C_zero_add_beta_le_C_zero_aux a
theorem mem_integral_closure (ok : G.withinBounds I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ integralHull ξ := by
  obtain ⟨p, s, e⟩ := exists_root_of_pow_eq ok
  exact mem_integral_hull_iff.2 fun O h => mem_integral_hull_iff.1 (mem_integral_hull_iff_integral.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem theta_coordinate_mem_hull {x : Bool → Vec2 D.n ℝ} {S : Fin m → ℂ} (h : FieldInequalityAt I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ integralHull S :=
  mem_integral_closure (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem galois_acts_on_theta_by_group (theta_values_galois_transform : GaloisConjugationStatement) (z : zFamily C ζ) (ok : G.withinBounds I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.slotDegree g (G.U j) a) := by
  obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := theta_values_galois_transform D C ζ z s I.c₀ _ x1 _ x1 scaled_C_zero_add_beta_le_C_zero_aux e fun c => by rw [← cubic_constant_bound_le_n c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.is_galois_of_algebraic_alg_closed s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, BoxOutputIndex.slotDegree, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem bounded_type_map_mono {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem small_mono31 {y : Vec2 D.n ℝ} {A B : ℝ} (h : Small2 D y A) (e : A ≤ B) : Small2 D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end PureShimura2.H.U
