/- Reading edition
Transfers strict logarithmic Jacobian inequalities from algebraic extensions to the base
field and combines them with valuation hypotheses to obtain unit bounds at integral
parameters.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.J.JacobianBoundsAtAllValuations
import P.AdditionalResults.L.LogJacobianApproximationProof
import P.AdditionalResults.L.LogJacobianTriangularFormula
set_option autoImplicit false

namespace PartialHomomorphisms.LogJacobianBoundDescent
open MvPolynomial IntermediateField Set DerivationHeights.Frame2.J DerivationHeights.Val BoundContext UniformBounds2 UniformBounds2.ValuationDescent2
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem strict_log_jacobian_bound_extension (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (hStepAux5 : g ≠ 0)
    {ι : Type} [Fintype ι] {τ : ι → K} (G : ∀ O, IsDiscreteValuationRingOver k O → ∃ i, HasLogJacobianValuationBound D O m g (O.valuation (τ i))) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (hLabel D' u) ^ m * maxValuation2 U (algebraMap K L ∘ τ) := by
  obtain ⟨R, hFinDim, huMem⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, huMem i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : FinitelyGeneratedExtension k R := fg_top_iff.2 (.comp k K R)
  have e := LogJacobianValuations.valuation_comap_is_equiv (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := LogJacobianValuations.indicator2 (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨relativeDimensionGain, -, -, -, j, -⟩ := hAdaptedBasisProps k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (hDualDerivations k R fg _ v tb).1.exists
  obtain ⟨i, w, hW, h⟩ := G _ ⟨GT.RationalFieldVanishing.isDiscreteValuationRing_of_uniformizer (K := K) _ relativeDimensionGain.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ relativeDimensionGain.2 c⟩
  rw [← map_pow, ← map_mul] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (τ i * map_log_jacobian_det D w ^ m)) := (e _ _).1 ((LogJacobianValuations.valuation_comap_is_equiv (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (map_log_jacobian_det E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 hW)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (map_log_jacobian_det D w)) = U.valuation (hLabel D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (map_log_jacobian_det E (algebraMap K R ∘ w) * v 0)) := by
    rw [(jacobian_algebraMap c w).symm.trans (jacobian_comp_eq_mul d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), LogJacobianValuations.jacobian_eq_prod_mul_log_jacobian (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_mul, map_mul, map_pow, map_pow, t] at h'
  have z0 := ((valuation_pos ((map_ne_zero _).2 hStepAux5)).trans_le h').ne'
  exact h'.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    (right_ne_zero_of_mul z0)))) l) zero_le m0.ne') (zero_lt_iff.2 (left_ne_zero_of_mul z0))).trans_le
      ((mul_comm _ _).trans_le (mul_le_mul' le_rfl (UniformBounds2.valuation_le_maxValuation U (algebraMap K L ∘ τ) i))))

theorem unit_bound_of_coarsening_bounds (hAdaptedBasisProps : adaptedBasisProperties) (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (hLocalJacobian : localJacobianBoundProperties) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) (m0 : 0 < m) (O : ValuationSubring K) (o : Over k O)
    (G : ∀ V, O ≤ V → IsDiscreteValuationRingOver k V → HasLogJacobianValuationBound D V m g 1) (st : g ≠ 0 → ∀ V, O ≤ V → V ≠ ⊤ → ∃ h, V.valuation g < V.valuation (hLabel D h ^ m)) : HasLogJacobianValuationBound D O m g 1 := by
  by_cases hStepAux5 : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [hStepAux5]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show map_log_jacobian_det D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := exists_top f.tb o ne
  obtain ⟨V, le, hVCoarse, hVBoundary⟩ := t.exists_coarsening_top
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * hLabel D h) ^ m from h.elim fun a h => h.elim fun h l => LogJacobianValuations.agreeOn hVBoundary m0 hStepAux5 l.1 l.2
  by_cases c : ∃ π, IsValuationUniformizer V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have relativeDimensionGain : IsDiscreteValuationRingOver k V := ⟨LogJacobianValuations.isDiscreteValuationRing_of_uniformizer V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((hVBoundary π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        LogJacobianValuations.scale2 V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((valuation_le_comparison V fun e => x0 (Subtype.ext e)).2 (le ((valuation_le_comparison O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, coordWeight, un⟩ := hJacobianOrBasis k K f.fg _ z D f V relativeDimensionGain
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, hu, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (valuation_pos p0)] at h
      rw [LogJacobianValuations.jacobian_eq_prod_mul_log_jacobian (LogJacobianValuations.ne_zero_of_logJacobian_ne_zero3 ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => hu i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((hLocalJacobian k K f.fg _ z D f V relativeDimensionGain).2.1 u i m g 1 coordWeight un).1 (G V le relativeDimensionGain)
      rw [one_mul, LogJacobianValuations.jacobian_eq_prod_mul_log_jacobian coordWeight.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le coordWeight.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (hAdaptedBasisProps k K f.fg _ V u i coordWeight).2.1 j))
  · obtain ⟨h, l⟩ := st hStepAux5 V le hVCoarse
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := LogJacobianValuations.has_dense_range_of_ne_zero V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero hStepAux5 ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem descend_strict_log_jacobian_bound [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {D' : Fin n → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (h : ∀ U : ValuationSubring L, (U.valuation.comap (algebraMap K L)).IsEquiv O.valuation → Over k U → U ≠ ⊤ →
      ∃ ζ, hLabel D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (hLabel D' ζ) ^ m) (o : Over k O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (hLabel D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := exists_valuationSubring_extending (algebraMap K L) O.valuation
  have hValIff : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (hValIff _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U e o' fun t => ne (eq_top_iff.2 fun x _ => (hValIff x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := hermitianDomain2 (O := U) (T := (univ : Set K)) (fun a => natDegree_target_le D' (algebraMap K L a)) (natDegree_target_le D' ∘ ζ) (fun i => pairModel_property (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

theorem strict_bound_after_dividing_by_max {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K} (f : UniformBounds2.TranscendenceBasisWithDualDerivations z D) (m0 : 0 < m) {ι : Type} [Fintype ι] (τ : ι → K)
    (r : ∀ D' : Fin (n + 1) → Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ b a, D' b (algebraMap K _ a) = algebraMap K _ (D b a)) →
      ∀ U u, DerivationHeights.LogJacobianApprox k U u → U.valuation (algebraMap K _ g) < U.valuation (hLabel D' u) ^ m * maxValuation2 U (algebraMap K _ ∘ τ))
    {O : ValuationSubring K} (o : Over k O) (ne : O ≠ ⊤) {b : K} (hb : ∀ i, O.valuation (τ i) ≤ O.valuation b) :
    ∃ h, O.valuation (g / b) < O.valuation (hLabel D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose D' c using fun b => exists_derivation_extension6 (L := AlgebraicClosure K) (D b)
  obtain ⟨l, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine descend_strict_log_jacobian_bound c (fun U e hU hE => ?_) o ne
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) g) m0
  have cr : DerivationHeights.DualTranscendenceBasis k D' (algebraMap K _ ∘ z) := ⟨f.tb.algebraMap_comp, fun a b => (c a _).trans (by rw [f.dual]; split_ifs <;> simp)⟩
  obtain ⟨ζ, hz, w⟩ := DerivationHeights.LogJacobianApprox.logJacobian_approx_holds k _ n D' _ cr γ m l (algebraMap K _ ∘ τ ∘ ε.symm) m0 (fun W u a => by
    rw [← map_pow, hγ, logJacobian_eq_transpose]
    exact (r D' c W u a).trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ => by simpa using UniformBounds2.valuation_le_maxValuation W (algebraMap K _ ∘ τ ∘ ε.symm) (ε i)))) U hU hE
  have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
  refine ⟨ζ, (logJacobian_eq_inv_prod_of_triangular cr hz).trans_ne (inv_ne_zero p), ?_⟩
  replace w : _ < U.valuation (algebraMap K _ b) := w.trans_le (Finset.sup_le fun i _ => (e _ _).2 (hb _))
  rw [map_mul, mul_pow, ← map_pow, hγ] at w
  rwa [logJacobian_eq_inv_prod_of_triangular cr hz, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_pos p) m), map_div₀, map_div₀, div_mul_eq_mul_div, div_lt_one₀ (zero_le.trans_lt w)]

theorem unit_bound_at_integral_parameters (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) : PartialHomomorphisms.UnitBoundAtIntegralParameters := by
  intro k K _ _ _ _ n z D cd m m0 ι _ s c g G O o hO
  have f : UniformBounds2.TranscendenceBasisWithDualDerivations z D := ⟨cd.1, cd.2.1, fun a b => (congrFun₂ cd.2.2 a b).trans Matrix.one_apply⟩
  refine unit_bound_of_coarsening_bounds hAdaptedBasisProps hJacobianOrBasis hLocalJacobian f m0 O o (fun V le d => (G V d).mono (pow_le_one' (ht_le_of_forall_valuation_le le_rfl fun i => (V.valuation_le_one_iff _).2 (le (hO i))) c)) fun hStepAux5 V le ne => ?_
  have o' : Over k V := fun c => le (o c)
  cases n with
  | zero => exact (ne (eq_top_iff.2 fun x _ => LogJacobianValuations.isAlgebraic_adjoin_of_isTranscendenceBasis V o' ((f.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
  | succ n =>
    rw [← div_one g]
    refine strict_bound_after_dividing_by_max f m0 (fun i : Option ι => i.elim 1 s ^ c) (fun D' e U u a => strict_log_jacobian_bound_extension hDualDerivations hAdaptedBasisProps f e m0 hStepAux5 (fun W d => ?_) U u a.2.1 a.2.2.1 a.2.2.2) o' ne fun i => ?_
    · obtain ⟨β, h, -, e⟩ := exists_mem_valuation_eq_height s W
      obtain ⟨i, rfl⟩ : ∃ i : Option ι, i.elim 1 s = β := h.elim (fun h => ⟨none, h.symm⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
      exact ⟨i, (G W d).mono (by rw [map_pow, e])⟩
    · rw [map_one, V.valuation_le_one_iff]
      exact pow_mem (by cases i; exacts [one_mem V, le (hO _)]) c

end PartialHomomorphisms.LogJacobianBoundDescent
