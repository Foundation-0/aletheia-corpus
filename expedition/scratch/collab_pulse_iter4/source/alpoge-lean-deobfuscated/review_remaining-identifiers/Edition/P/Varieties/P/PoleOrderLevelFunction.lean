/- Reading edition
Defines a level function on valuation subrings that equals one where the given generators
are integral and otherwise takes the least nonzero multiplicity over embeddings, and shows
it agrees with μ at relevant places.
-/

import P.AdditionalResults.A.AdaptedProfileSchemeAssembly

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.K.PoleOrderLevel
open IntermediateField BoundContext UniformBounds2 GT Set DerivationHeights.Frame2.J PartialHomomorphisms PartialHomomorphisms.AdaptedProfileReduction Classical
open Fintype (card)
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n q : ℕ}
theorem exists_uniformizer_bound_of_conductor [CharZero Ω] (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (hOrderBound9 : localJacobianBoundProperties) {z : Fin n → R} {D : Fin n → Derivation Ω R R} (homogeneous_coefficients : TranscendenceBasisWithDualDerivations z D) {O : ValuationSubring R} (o : IsDiscreteValuationRingOver Ω O) {m a : ℕ} (m0 : 0 < m) (am : a ≤ m) {g : R}
    (h : ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound D O m (g * π ^ (m - a)) 1) : ∃ (π : R) (u : Fin n → R), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g / π ^ a) ≤ O.valuation ((map_log_jacobian_det D u / ∏ j, u j) ^ m) := by
  rcases hJacobianOrBasis Ω R homogeneous_coefficients.fg _ z D homogeneous_coefficients O o with d | ⟨u, i, d, un⟩
  · have := o.1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨β, -, hBetaSpec, e⟩ := exists_mem_valuation_eq_height (fun _ : Unit => g / π ^ a) O
    obtain ⟨u, hu, l⟩ := d β
    rw [one_mul, pow_one, e] at l
    have l1 := (one_le_height7 _ O).trans l
    have u0 : ∏ j, u j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ z => by
      rw [map_log_jacobian_det, Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [z]] at l1
      simp at l1
    have hValuationLe : O.valuation (map_log_jacobian_det D u) ≤ O.valuation (map_log_jacobian_det D u / ∏ j, u j) := by
      rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 u0)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hu j))
    refine ⟨π, u, by simpa using hπ.ne_zero, (O.valuation_lt_one_iff π).1 hπ.not_isUnit, ((valuation_le_inv_height (fun _ : Unit => g / π ^ a) O ()).trans (l.trans hValuationLe)).trans ?_⟩
    rw [map_pow]
    exact le_self_pow₀ (l1.trans hValuationLe) m0.ne'
  · have l := ((hOrderBound9 Ω R homogeneous_coefficients.fg _ z D homogeneous_coefficients O o).2.1 u i m _ 1 d un).1 (h _ un)
    have e : O.valuation (∏ j, u j) = O.valuation (u i) := by
      rw [map_prod, Finset.prod_eq_single i (fun j _ n => by simpa using d.2.2 (.X j) (MvPolynomial.X_ne_zero j) (by simpa using n.symm)) (by simp)]
    refine ⟨u i, u, un.1, un.2.1, ?_⟩
    rw [map_pow, map_div₀ _ (map_log_jacobian_det D u), e, div_pow, le_div_iff₀ (pow_pos (O.valuation.pos_iff.2 un.1) m), ← map_pow, ← map_mul]
    rw [one_mul] at l
    convert l using 2
    rw [pow_sub₀ _ un.1 am]; ring
variable (Ω) in
def poleOrderLevel (y : Fin q → R) (μ : ValuationSubring R → ℕ) : MultiplicityFunction Ω R := fun _ L _ _ e O => if ∀ i j, e i (y j) ∈ O then 1 else
  sInf {c | c ≠ 0 ∧ ∃ i, IsDiscreteValuationRingOver Ω (O.comap (e i : R →+* L)) ∧ (¬ ∀ j, e i (y j) ∈ O) ∧ μ (O.comap (e i : R →+* L)) = c}
variable {y : Fin q → R} {μ : ValuationSubring R → ℕ}
theorem level_one_eq_mu_of_integral (h : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (O : ValuationSubring R) (o : IsDiscreteValuationRingOver Ω O) : (poleOrderLevel Ω y μ).one2 O = μ O := by
  by_cases a : ∀ j, y j ∈ O
  · rw [h O a]; exact if_pos fun _ => a
  refine (if_neg fun b => a (b ())).trans ?_
  change sInf {c | c ≠ 0 ∧ ∃ _ : Unit, IsDiscreteValuationRingOver Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = _
  by_cases z : μ O = 0
  · rw [z, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun c ⟨c0, _, _, _, e⟩ => c0 e.symm)
  · rw [show {c | c ≠ 0 ∧ ∃ _ : Unit, IsDiscreteValuationRingOver Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = {μ O} from
      subset_antisymm (fun c ⟨_, _, _, _, e⟩ => e.symm) (by rintro _ rfl; exact ⟨z, (), o, a, rfl⟩), csInf_singleton]
theorem integral_iff_forall_mem (O : ValuationSubring R) : IsAdapted {none} O.valuation (Option.elim · 1 y) ↔ ∀ j, y j ∈ O := by
  simp [IsAdapted, Option.forall, O.valuation_le_one_iff]
theorem model_of_poleOrder (finite_log_jacobian_witnesses : FiniteLogJacobianWitnesses) (hDualDerivations : DualDerivationsAndJacobianChange) (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : adaptedBasisProperties) (hOrderBound9 : localJacobianBoundProperties) (hDerivSetup : ControlAssignmentProperties) [Algebra Coordinates4.Qbar Ω] [Algebra Coordinates4.Qbar R] [IsScalarTower Coordinates4.Qbar Ω R] {d : ℕ} {t : Fin d → Ω} {z : Fin n → R}
    {D : Fin n → Derivation Ω R R} (tb : IsTranscendenceBasis Coordinates4.Qbar t) (co : TranscendenceBasisWithDualDerivations z D) (h1 : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (hRegular43 : HasAdaptedMultipliers D μ) : Scheme2 Coordinates4.Qbar (poleOrderLevel Ω y μ) t z D := by
  have := charZero_of_algebra Coordinates4.Qbar Ω
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ⟨q, y, fun O _ h => if_pos fun _ => h⟩, fun l x => ?_, fun m m0 r g hg => ?_⟩
  · refine @if_congr ℕ _ _ (propDecidable _) (propDecidable _) _ _ _ _ (e.surjective.forall (p := fun i => ∀ j, e' i (y j) ∈ O.comap (α : L →+* L'))).symm rfl (congrArg sInf (Set.ext fun c => and_congr_right' ?_))
    exact (e.surjective.exists (p := fun i => IsDiscreteValuationRingOver Ω ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) ∧ (¬ ∀ j, e' i (y j) ∈ O.comap (α : L →+* L')) ∧
      μ ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) = c)).symm
  · obtain ⟨m, m0, g, hGSpec, h⟩ := hRegular43 l x
    exact ⟨m, m0, g, hGSpec, fun a ha => ⟨fun O o => by rw [level_one_eq_mu_of_integral h1 O o]; exact (h a ha).1 O o, (h a ha).2⟩⟩
  choose U T h using fun i => finite_log_jacobian_witnesses Ω R n z D ⟨co.fg, co.tb, Matrix.ext fun a b => (co.dual a b).trans (by simp [Matrix.one_apply])⟩ _ {none} (Option.elim · 1 y) ⟨none, rfl, one_ne_zero⟩ m m0 (g i)
    (((hDerivSetup Ω R co.fg _ z D co _ m _).2.2 _ (hg i).1).2.1 _ _ fun O => ⟨le_rfl, by
      by_cases a : ∀ j, y j ∈ O
      · have e1 : (poleOrderLevel Ω y μ).one2 O = 1 := if_pos fun _ => a
        have e2 : (segmentProfile Ω {none} (Option.elim · 1 y)).one2 O = 1 := if_pos fun _ => (integral_iff_forall_mem O).2 a
        omega
      · exact .inl (if_neg fun b => a ((integral_iff_forall_mem O).1 (b ())))⟩) (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin d) * m + m, fun L _ _ _ _ e _ K D' homogeneous_coefficients O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := exists_mem_valuation_eq_height (algebraMap Ω L ∘ b) O
  have H1 := one_le_height7 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds2.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact valuation_le_inv_height (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds2.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (homogeneous_coefficients.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have cr := fun (u : I → Fin n → R) (g : I → L) => height_conductor_bound_prod hDualDerivations hJacobianOrBasis hAdaptedBasisProps homogeneous_coefficients o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (map_log_jacobian_det D (u i))) g
    (by have hDetProd := (UniformBounds2.WronskianHeightBounds.det_sum_elim_eq_mul_prod tb co e homogeneous_coefficients.dual).2.2 t u; rwa [dg, Matrix.det_one, one_mul] at hDetProd) fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩
  have hg' : ∀ i, O.valuation (e i (g (K i))) ≤ UniformBounds2.ht (algebraMap Ω L ∘ b) O * O.valuation (e i (map_log_jacobian_det D (u i)) / ∏ b, e i (u i b)) ^ m := fun i => by
    have r := AdaptedProfileReduction.translateWitt (e i) O H1 (hT _) (hu i)
    rwa [log_jacobian_eq_det_div_prod, map_div₀, map_prod] at r
  obtain ⟨a, a'⟩ := cr u (fun i => e i (g (K i))) hg'
  have k : HasLogJacobianValuationBound D' O m (_ * π ^ (m - m ⌈/⌉ (if ∀ i j, e i (y j) ∈ O then 1 else 0 : ℕ))) _ := eq_zero_of_zsmul_eq_zero p hβ H1 a fun h1 of => a' h1 fun i c => valuation_map_eq_one_of_comap2 (e i : R →+* L) O (hu' i (fun c m =>
    (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))) ((integral_iff_forall_mem _).2 (of i)) c)
  by_cases c1 : ∀ i j, e i (y j) ∈ O
  · rw [if_pos c1] at k
    rwa [show poleOrderLevel Ω y μ I L e O = 1 from if_pos c1]
  rw [if_neg c1] at k
  by_cases c2 : poleOrderLevel Ω y μ I L e O = 0
  · rwa [c2]
  obtain ⟨i, hPrimeSpec, e0⟩ : ∃ i, IsDiscreteValuationRingOver Ω (O.comap (e i : R →+* L)) ∧ μ (O.comap (e i : R →+* L)) = poleOrderLevel Ω y μ I L e O := by
    rw [poleOrderLevel, if_neg c1] at c2 ⊢
    obtain ⟨-, i, a, -, b⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c2))
    exact ⟨i, a, b⟩
  have am : m ⌈/⌉ poleOrderLevel Ω y μ I L e O ≤ m := (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero c2)).2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c2))
  obtain ⟨ϖ, w, hVarpiSpec, hVarpiNotLe, hw⟩ := exists_uniformizer_bound_of_conductor hJacobianOrBasis hOrderBound9 co hPrimeSpec m0 am (g := g (K i)) (by rw [← e0, ← level_one_eq_mu_of_integral h1 _ hPrimeSpec]; exact (hg _).1 _ hPrimeSpec)
  generalize m ⌈/⌉ poleOrderLevel Ω y μ I L e O = s at am hw
  have hBoundUpdate := (cr (Function.update u i w) (Function.update (fun i => e i (g (K i))) i (e i (g (K i) / ϖ ^ s))) fun j => by
    by_cases hJEq10 : j = i
    · subst hJEq10
      rw [AdaptedProfileReduction.comap_valuation_le_iff3, map_pow, map_pow, map_div₀ _ (map_log_jacobian_det D w), map_prod] at hw
      simp only [Function.update_self]
      exact hw.trans (le_mul_of_one_le_left' H1)
    · simp only [Function.update_of_ne hJEq10]
      exact hg' j).1
  have hVarpiLePi : O.valuation (e i ϖ) ≤ O.valuation π := p.2.2 _ (not_le.1 fun l => hVarpiNotLe.not_ge (by
    rw [← map_one (O.comap (e i : R →+* L)).valuation, AdaptedProfileReduction.comap_valuation_le_iff3, map_one, map_one]; exact l))
  have hSmulBound := hBoundUpdate.smul (g' := (e i ϖ / π) ^ s) (γ' := UniformBounds2.ht (algebraMap Ω L ∘ b) O ^ (card I + card (Fin d) * m + m)) ((mul_le_of_le_one_left' (by
    rw [map_pow, map_div₀]; exact pow_le_one' (div_le_one_of_le₀ hVarpiLePi zero_le) _)).trans (pow_le_pow_right' H1 (Nat.le_add_right _ _)))
  convert hSmulBound using 1
  have := (map_ne_zero (e i)).2 hVarpiSpec
  have := p.1
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, pow_sub₀ _ p.1 am, map_div₀, map_pow, div_pow]
  field_simp
end ProjectiveVarieties2.K.PoleOrderLevel
