/- Reading edition
Characterizes scalar extensions of normalized spans by linear equations and develops
derivation expansions and field preservation results for logarithmic form evaluations.
-/

module
public import P.Consequences.D.DerivationAlgebraicSizeBounds
public import P.Consequences.A.AlgebraicityBoundsForLogFormValues
public import P.Consequences.A.AlgebraicityOfPivotNormalizedBases
public import P.Consequences.R.RestrictLogDerivativesToCoordinateFields
public import P.Consequences.T.TranscendenceBasisExchange
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.B.BoundedChartArithmetic
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace DifferentialBasisReduction

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def spanEquationCoeff (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem span_equations_iff_mem (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, spanEquationCoeff e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have hSpanCoeff : ∀ i, ∑ a, spanEquationCoeff e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [spanEquationCoeff, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hSpanCoeff, sub_eq_zero]
  constructor
  · intro h
    have hWitness : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [hWitness]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hWitness
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hWitness
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem derivation_finset_sum_apply {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem mem_adjoin_of_mem_gen_with_constant (S : ProductCompatibility) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem pivot_expansion_of_mem_span {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (hWitness : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem derivation_eq_sum_of_dual_basis {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := FieldDerivations.derivation_zero_of_algebraic_adjoin (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem alg_of_size_of_idempotent {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : AlgOfSize2 n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((bounded_X _).mul (bounded_X _)).sub2 ((bounded_X _).mono (by norm_num))).mono (by omega)

variable (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem point_value_eq_chart_linear_map (hP : P.Has2 ξ) (ho : S.ω.InChart2 o ξ) (D : Derivation S.E Ω Ω) :
    S.logDerivative D P = ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ D := by
  funext a
  rw [ProductCompatibility.logDerivative, importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ hP ho]
  rfl

theorem log_form_range_pivot_expansion (hP : P.Has2 ξ) (ho : S.ω.InChart2 o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hSpanExpansion : ∀ v ∈ LinearMap.range (ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    PreservesFormImage (fun D : Derivation S.E Ω Ω => S.logDerivative D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.logDerivative D P) = ⇑(ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ) :=
    funext fun D => point_value_eq_chart_linear_map S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine ExactFormsToStableDerivations.pivot_basis_constant_of_stable_range he hδ hSpanExpansion D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := ExactFormsToStableDerivations.derivative_mem_of_basis_constant he hSpanExpansion D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem preserves_range_of_constant_value (hP : P.Has2 ξ) (ho : S.ω.InChart2 o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (hWitness : S.logDerivative D P = fun a => algebraMap S.E Ω (v a)) :
    PreservesFormImage (fun D : Derivation S.E Ω Ω => S.logDerivative D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.logDerivative D P) = ⇑(ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ) :=
    funext fun D => point_value_eq_chart_linear_map S hP ho D
  rw [hw, ExactFormsToStableDerivations.preserves_range_iff_value_derivatives S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← point_value_eq_chart_linear_map S hP ho, hWitness, map_zero]
  simp

theorem derivation_mem_adjoin_of_generators (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end DifferentialBasisReduction

open DifferentialBasisReduction in
theorem bounded_data_of_derivation_field : DifferentialBasisReduction := by
  classical
  intro hCK G G' hGBound hGood S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, hSBounds, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hSBounds.2.2.2.1
  have hGenusLe : S.ω.g ≤ g := hSBounds.2.2.2.2.2.1
  have hL : Size2.BoxEstimates G := hGood.1
  have hG : Good G := hGBound.1
  have hLift : Lift G G' := hGBound.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => hLift.le hx.le hk
  have hLeIter : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.add_le_iterate 1 g).trans (hG.iterate_growth_le_tower hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_growth_iterate k g
  obtain ⟨hch, hHas, -, hRest⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hTransBasis : IsTranscendenceBasis ℚ (fun t : T => ξ t) := isTranscendenceBasis_rat_of_algebraic hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := hTransBasis.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have hThetaMem : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hXiMem : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.add_two_le_growth g; omega
  obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize2 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine deriv_mem_and_algOfSize hL hy₁ (g := G g) (hLeIter 1 le_rfl (by omega)) K0 (fun s => hXiMem s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (hXiMem l) ((hRest l).mono (hG.lowerTail g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize2 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ hg3 (mul_zero 0)⟩
  let logFormMap := ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o ξ
  have hLogDerivEq : ∀ D, S.logDerivative D P = logFormMap D := point_value_eq_chart_linear_map S hHas hch
  have hV₁ : ∀ (t : T) a, S.logDerivative (b t) P a ∈ K0 ∧
      AlgOfSize2 (G^[2] (G (G g))) (fun t : T => ξ t) (S.logDerivative (b t) P a) := by
    intro t a
    have h := log_form_value_mem_and_alg_of_size hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 hThetaMem o ξ
      (fun l => ⟨hXiMem l, (hRest l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [hLogDerivEq]
    exact h
  have hDerivExpand : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => derivation_eq_sum_of_dual_basis hT (fun t => b t) hb D
  have hrange : LinearMap.range logFormMap = Submodule.span Ω (Set.range fun (t : T) a => S.logDerivative (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [hDerivExpand D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hLogDerivEq]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [hLogDerivEq]⟩
  obtain ⟨q, e, σ, he, hδ, hCoordBasis⟩ := FieldDerivations.exists_coordinate_basis (LinearMap.range logFormMap)
  obtain ⟨hc, hY⟩ := pivot_basis_mem_and_alg_of_size hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.logDerivative (b t) P a) (hLeIter 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v hWitness => hCoordBasis v (by rw [hrange]; exact hWitness))
  obtain ⟨A, T', hSplit, hcard, hB, halg⟩ :=
    exists_transcendenceBasis_exchange (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T hTransBasis
  let a := A.card
  let selectedEntries : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen selectedEntries = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range selectedEntries) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have hAlgebraic : ∀ s a', IsAlgebraic (gen selectedEntries) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have hDerivZero : ∀ D : Derivation S.E Ω Ω, (∀ i, D (selectedEntries i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin (D.restrictScalars ℚ) (S := Set.range selectedEntries)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (hAlgebraic s a')
  have hKerIff : ∀ D : Derivation S.E Ω Ω,
      PreservesFormImage (fun D : Derivation S.E Ω Ω => S.logDerivative D P) D ↔ ∀ i, D (selectedEntries i) = 0 := by
    intro D
    rw [log_form_range_pivot_expansion S hHas hch e σ he hδ hCoordBasis D]
    exact ⟨fun h i => h _ _, hDerivZero D⟩
  have hAlgClosure : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen selectedEntries) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen selectedEntries) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen selectedEntries) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen selectedEntries) Ω).toSubfield.toIntermediateField hAlgClosure
  have hMemC : ∀ x, x ∈ C ↔ IsAlgebraic (gen selectedEntries) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨selectedEntries i, (hMemC _).2 (isAlgebraic_algebraMap
    (⟨selectedEntries i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen selectedEntries))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim selectedEntries fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim selectedEntries fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have hCardSum : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have hCardSumLe3 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hXiAlg : ∀ l, AlgOfSize2 (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : Size2.HasTranscendenceBound G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨hLeIter 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact hLeIter 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (hRest l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (hRest t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := ℚ) (K := Ω) hB'
  have hBetaZero : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    FieldDerivations.derivation_eq_zero_of_isAlgebraic (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := S.E) (K := Ω) (β j) (hBetaZero j)
  have hDerivationExpansion : ∀ D : Derivation S.E Ω Ω, (∀ i, D (selectedEntries i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := derivation_eq_sum_of_dual_basis hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have hDualBasisEval : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have hBasisMem6 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact hXiMem _
  let n₂ := G (G^[7] g)
  have hgLeN : g ≤ n₂ := hgk 8
  have hThreeLeN : 3 ≤ n₂ := hg3.trans (hG.iterate_growth_le_tower (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ AlgOfSize2 (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine deriv_mem_and_algOfSize hL hy₂ (g := n₂) (hCardSumLe3.trans (by omega)) K0 hBasisMem6 (β (Sum.inr t))
      (fun j => ?_) (hXiMem l) (hXiAlg l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ hThreeLeN (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ hThreeLeN (mul_zero 0)⟩
  have hUpper22 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at hCardSumLe3
    omega
  have hV₂ : ∀ (t : T') a, S.logDerivative (b₂ (Sum.inr t)) P a ∈ K0 ∧
      AlgOfSize2 (G^[2] (G n₂)) y₂ (S.logDerivative (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := log_form_value_mem_and_alg_of_size hL hG S hS hy₂ (m := G n₂) (hgLeN.trans (hG.lowerTail _).le) K0 hThetaMem o ξ
      (fun l => ⟨hXiMem l, (hXiAlg l).mono (hG.lowerTail _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [hLogDerivEq]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have hFieldIncl2 : ∀ x ∈ K0, x ∈ K' := fun x hx => mem_adjoin_of_mem_gen_with_constant S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => derivation_mem_adjoin_of_generators S D (fun l => hFieldIncl2 _ (h l)) hx
  obtain ⟨hLogDeriv, f, hfv, hfSpec⟩ := log_derivative_mem_constant_span hCK S hch hHas e σ (fun s => by
      obtain ⟨c, hcProp, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [derivation_finset_sum_apply]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (hcProp t) (hd t l).1
      · rw [hLogDerivEq, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [hLogDerivEq])
    (fun D => by rw [hLogDerivEq]; exact hCoordBasis _ (LinearMap.mem_range_self _ _))
  have hDerivEntriesZero : ∀ (t : T') i, b₂ (Sum.inr t) (selectedEntries i) = 0 := by
    intro t i
    have := hDualBasisEval (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have hLogDerivMem3 : ∀ t : T', S.logDerivative (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => hfSpec _ (hpres _ fun l => (hd₂ t l).1) (hDerivZero _ (hDerivEntriesZero t))
  let Vec2 : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.logDerivative D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [hLogDerivEq, map_add, ← hLogDerivEq, ← hLogDerivEq, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [hLogDerivEq, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [hLogDerivEq, map_smul, ← hLogDerivEq, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', hEDef, hSigma, hSpanPrime⟩ := FieldDerivations.exists_coordinate_basis Vec2
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.logDerivative D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (selectedEntries i) = 0 :=
    fun D v hWitness => (hKerIff D).1 (preserves_range_of_constant_value S hHas hch D v hWitness)
  have hMappedRowMem : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.logDerivative (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := hEDef s
    rw [← hD, hDerivationExpansion D (hconst D _ hD), hLogDerivEq, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hLogDerivEq]⟩)
  have hDelta : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [hSigma]
    split_ifs <;> simp
  have hSpanF : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v hWitness => pivot_expansion_of_mem_span f e' σ' (fun j => hSpanPrime (f j) (hfv j)) hWitness
  have hSpanLog : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.logDerivative (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v hWitness =>
    hSpanF v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact hLogDerivMem3 t) hWitness)
  obtain ⟨-, hKZeroAlg⟩ := pivot_basis_mem_and_alg_of_size hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.logDerivative (b₂ (Sum.inr t)) P a) (hUpper22.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' hMappedRowMem hDelta hSpanLog
  have hSigmaInj : Function.Injective σ' := by
    intro s s' h
    by_contra hNonzero
    have := hSigma s s'
    rw [← h, hSigma s s, if_pos rfl, if_neg hNonzero] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' hSigmaInj
  let m₃ := G^[3] (G^[2] (G n₂))
  have hgAddLe : g + 14 ≤ m₃ := hG.add_le_iterate 14 g
  let coeffPoly2 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have hCoeffPolyBounded : ∀ i c, Bounded2 m₃ (coeffPoly2 i c) := by
    intro i c
    have h1 := Bounded2.sum2 Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [bounded_X _, bounded_zero 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : Bounded2 (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      bounded_C _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.sub2 h1).mono (by omega)
  have hCoeffMap2 : ∀ i c, algebraMap S.E Ω (spanEquationCoeff e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (coeffPoly2 i c) := by
    intro i c
    simp [coeffPoly2, spanEquationCoeff, apply_ite, mul_ite]
  have hCoeffMem16 : ∀ i c, algebraMap S.E Ω (spanEquationCoeff e' σ' i c) ∈ K0 := by
    intro i c
    rw [hCoeffMap2]
    exact aeval_mem_intermediateField2 K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (hKZeroAlg p.1 p.2).1) (coeffPoly2 i c)
  have hCoeffAlgSize : ∀ i c, AlgOfSize2 (G m₃) y₂ (algebraMap S.E Ω (spanEquationCoeff e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : Size2.QuotientClosure G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (spanEquationCoeff e' σ' i c))
      (fun p => (hKZeroAlg p.1 p.2).2)
      ⟨coeffPoly2 i c, 1, hCoeffPolyBounded i c, bounded_one _, by simp, by rw [map_one, one_mul, hCoeffMap2]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, AlgOfSize2 m y (ξ l)) → ∀ j, AlgOfSize2 m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (ProductCompatibility.algOfSize_theta S hS y).mono hm
    · exact hξ l
  have hCardOpt : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, QuotOfSize2 (G (G^[7] g)) W (selectedEntries i) := fun i =>
    (hL.2.2.2.2.1 : Size2.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (selectedEntries i)
      ⟨hLeIter 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), hLeIter 7 (by norm_num) hCardOpt,
        hW _ _ (hgk 7) fun l => (hRest l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have hCardSumLe : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have hCoeffAlg : ∀ i c, Exceptional2 (G (G m₃)) (fun _ : Unit => spanEquationCoeff e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, hHBounded, hHVanish⟩ := (hL.2.2.1 : Size2.HasTranscendenceBound G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (spanEquationCoeff e' σ' i c))
      ⟨hCardSumLe, by simp; exact (hgk 15).trans' (by omega), fun _ => hCoeffAlgSize i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (spanEquationCoeff e' σ' i c))))
    refine ⟨H, hH, hHBounded, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← hHVanish, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hCoeffQuotSize : ∀ i c, QuotOfSize2 (G (G m₃)) W (algebraMap S.E Ω (spanEquationCoeff e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : Size2.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨hCardSumLe, hCardOpt.trans (((by omega : g + 1 ≤ g + 14).trans hgAddLe).trans (hG.lowerTail _).le), hW _ _ (hgk 15)
        fun l => (hXiAlg l).mono (hG.iterate_growth_le_tower (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (hCoeffAlgSize i c) (hCoeffMem16 i c)
  have hGIterLe : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have hGGLe : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have hSumLeG : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.val_add_le (i := 0) ha hGenusLe
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.val_add_le (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨ProductCompatibility.DifferentialBasisData.mk a u T' S.ω.g (spanEquationCoeff e' σ') hch hHas hSumLeG hB' ?_
    (fun l => (hXiAlg l).mono hGIterLe) (fun i => (hquot i).mono hGIterLe)
    (fun i b => ⟨(hCoeffAlg i b).mono hGGLe, (hCoeffQuotSize i b).mono hGGLe⟩) hKerIff ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (hMemC _).1 c.2
    · intro hx
      exact ⟨⟨x, (hMemC x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.logDerivative D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.logDerivative (b₂ (Sum.inr t)) P a) := by
        rw [hDerivationExpansion D hD, hLogDerivEq, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hLogDerivEq]⟩)
      have h2 : S.logDerivative D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [hSpanLog _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (span_equations_iff_mem e' σ' hSigma Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((span_equations_iff_mem e' σ' hSigma Ω (S.logDerivative D P)).1 h)
      choose basisDerivation hDs using fun s => (hEDef s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : logFormMap (D - ∑ s, c s • basisDerivation s) = 0 := by
        have h1 : logFormMap D = ∑ s, c s • logFormMap (basisDerivation s) := by
          rw [← hLogDerivEq D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hLogDerivEq (basisDerivation s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have hLogDerivZero : S.logDerivative (D - ∑ s, c s • basisDerivation s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [hLogDerivEq, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ hLogDerivZero i
      rw [Derivation.sub_apply, derivation_finset_sum_apply] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := span_equations_iff_mem e' σ' hSigma S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro hWitness
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hEDef s) : Submodule.span S.E (Set.range e') ≤ Vec2) hWitness
    · intro hWitness
      rw [hSpanPrime v hWitness]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end ArithmeticResults.LogCotangent2
