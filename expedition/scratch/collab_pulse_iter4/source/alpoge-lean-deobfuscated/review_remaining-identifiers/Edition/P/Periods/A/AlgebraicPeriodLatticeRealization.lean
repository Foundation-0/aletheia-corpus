/- Reading edition
Constructs an abelian variety over a number field in each dimension and exhibits a
period lattice for it. The construction chooses the period matrix Ω and the integer N.
-/

import P.Periods.A.AlgebraicThetaPointsInGenusOne
import P.Periods.N.NormalizedExponentialExistence
import P.AdditionalResults.T.TorusAlgebraizationTheorem
import P.AdditionalResults.T.TorusEmbeddingAutomorphismAction
import P.AdditionalResults.U.UniformizationAndExpComparison
import P.AdditionalResults.P.ProjectiveTorusTorsionDensity
import P.AdditionalResults.L.LevelFourThetaParametrization

namespace PeriodLatticeRealization

open MvPolynomial Matrix Transcendence.K Torsion5

open AbelianVarietyGalois in
def ExistsPeriodLatticeRealization : Prop := ∀ g, ∃ (K : ComplexSubfield) (_ : NumberField K) (X : AbelianVariety3 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dim X) → _) (u : _ →+ CoordinateFamily X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ IsNormalizedExponential (U := U) t u ∧ CellAssignment Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : AbelianVarietyArithmetic.AlgNumbers →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem exists_finite_set_controlling_conjugates (h : ThetaCoordinateProperties e Λ f) : ∃ s : Finset AbelianVarietyArithmetic.AlgNumbers, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, IsAutConjugate f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι AbelianVarietyArithmetic.AlgNumbers)
    {p : MvPolynomial ι AbelianVarietyArithmetic.AlgNumbers | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => ThetaArithmetic.T.IsProjectiveTorusParametrization.closure_subset2 ⟨h.diff, h.ne, h.inj, h.hFderivInj, h.hCompact2, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _ _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem triple_product_preserves_family (h : ThetaCoordinateProperties e Λ f) :
    ThetaCoordinateProperties e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j, f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.hCompact2
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.hFderivInj (T z) (T t) c ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem exists_number_field_realization (h : ThetaCoordinateProperties e Λ f) :
    ∃ (K : AbelianVarietyArithmetic.ComplexSubfield) (_ : NumberField K) (A : AbelianVarietyArithmetic.AbelianVariety3 K) (c u : _), ProjectiveUniformization e A c Λ f u := by
  obtain ⟨s, hs⟩ := exists_finite_set_controlling_conjugates (triple_product_preserves_family h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set AbelianVarietyArithmetic.AlgNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.exists_abelian_variety_uniformization _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', IsAutConjugate f σ z w ∧ IsAutConjugate f σ z' w' ∧ IsAutConjugate f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (prod_proportional_iff_each (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine exists_aut_action_of_add_rel h (Q := IsAutConjugate f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [aut_conjugate_iff_sub_mem h k, add_sub_add_comm]
  exact add_mem ((aut_conjugate_iff_sub_mem h a').1 a) ((aut_conjugate_iff_sub_mem h b').1 b)

theorem exists_preimage_of_isAlgebraic (e : AbelianVarietyArithmetic.AlgNumbers →+* ℂ) {x : ℂ} (hx : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ AbelianVarietyArithmetic.AlgNumbers ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact minpoly.mem_range_of_degree_eq_one _ x
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral.tower_top))

theorem exists_period_lattice_realization : ExistsPeriodLatticeRealization := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := exists_tau_avoiding_finite_set Set.finite_empty
  have h := siegel_scalar_diagonal (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AbelianVarietyArithmetic.AlgNumbers →+* ℂ := (IsAlgClosed.lift : AbelianVarietyArithmetic.AlgNumbers →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := ThetaArithmetic.T.exists_level_four_parametrization h
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have tor : ThetaCoordinateProperties e Λ (thetaLevel 4 _) := ⟨k.diff, k.ne, k.inj, k.hFderivInj, k.hCompact2, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := theta_height_at_division_points g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => exists_preimage_of_isAlgebraic e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : scaledShiftPoint (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show trivialAbelianVariety 4 _ _ = Transcendence.K.scaledTranslatedThetaChar 4 _ a from funext fun b => theta_const_eq_translate h _ b, h.shifted_eq_exp_smul,
      ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := exists_number_field_realization tor
  obtain rfl : AbelianVarietyGalois.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := exists_normalized_exponential ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _, LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (localShiftPoint (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end PeriodLatticeRealization
