/- Reading edition
Defines a submodule through denominator-cleared representatives and uses filtration bounds
on admissible products to propagate vanishing from one chain stage to the next.
-/

import P.Arithmetic.F.ForwardChainInitialVanishing

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem arith_bounds {n N t T c baseBound13 : ℕ} (hT : 2 ≤ T) (hBaseLe11 : baseBound13 ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * baseBound13 + 1) ≤ c ∧ n * baseBound13 * N ≤ (n * N + 1) * baseBound13 + 1 ∧
    2 * ((n * N + 1) * baseBound13 + 1) + n * N * (2 * ((n * N + 1) * baseBound13 + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * baseBound13 + n * (2 * ((n * N + 1) * baseBound13 + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * baseBound13 + 1)) + n * baseBound13 ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * baseBound13 * N = n * N * baseBound13 := by ring
  have e2 : (n * baseBound13 + n * (2 * ((n * N + 1) * baseBound13 + 1) - 1)) * N ≤
      n * N * (baseBound13 + 2 * ((n * N + 1) * baseBound13 + 1)) := by
    generalize 2 * ((n * N + 1) * baseBound13 + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * baseBound13 + n * (x - 1)) * N ≤ (n * baseBound13 + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (baseBound13 + x) := by ring
  have hExpand : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [hExpand] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * baseBound13 + baseBound13 = (u + 1) * baseBound13 := by ring
  have hb : (u + 1) * baseBound13 ≤ (u + 1) * T := Nat.mul_le_mul_left _ hBaseLe11
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have hLeC : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have hTLeC : 2 * ((u + 1) * baseBound13 + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * baseBound13 + 1) + u * (2 * ((u + 1) * baseBound13 + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * baseBound13 + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 hTLeC).trans hcc
  · have h3 : baseBound13 + 2 * ((u + 1) * baseBound13 + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have hMulLe := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * baseBound13 + 1) + baseBound13 ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * baseBound13 + 1)) + n * baseBound13 = n * (2 * ((u + 1) * baseBound13 + 1) + baseBound13) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations ArithmeticCore.UniformSelection.IntegralCoefficientBound

private def liftSubmodule (j : ℕ) : Submodule (PrimeFieldClosure p) D.Field where
  carrier := {y | ∃ Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y ∧
    D.pullLeft Q ∈ (D.scaledGermValuation j ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem null_space_le_succ (j : ℕ) : D.scaledGermValuation j ≤ D.scaledGermValuation (j + 1) := by
  simp only [scaledGermValuation, wittNullSpace, ArithmeticCore.null]
  exact le_sup_left

private theorem null_space_le_next_triple (a : ℕ) : D.scaledGermValuation (3 * a) ≤ D.scaledGermValuation (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.null_space_le_succ _).trans ((D.null_space_le_succ _).trans (D.null_space_le_succ _))

private theorem span_pow_le {b : ℝ} (m : ℕ) : D.localizedEvalSpace b ^ m ≤ D.localizedEvalSpace (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.one_mem_filtration_zero2
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.filtration_mul_le_add _ _).trans (D.shift_span_mono ?_))
    push_cast
    linarith

private theorem chain_sup_relations_le_filtration (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.differenceChartEquations ≤ D.localizedEvalSpace ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.relation_space_le_filtration.trans (D.shift_span_mono (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.shift_span_mono (Nat.cast_le.2 (by nlinarith)))

private theorem relation_cost_add_k_le_step_bound : (D.N + 1) * D.k + D.k ≤ D.baseWeight := by
  unfold baseWeight
  nlinarith

private theorem chain_sup_mul_le_step_filtration (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k ≤ D.localizedEvalSpace D.baseWeight :=
  (mul_le_mul' (D.chain_sup_relations_le_filtration 𝒞 h𝒞 ha) le_rfl).trans ((D.filtration_mul_le_add _ _).trans
    (D.shift_span_mono (by exact_mod_cast D.relation_cost_add_k_le_step_bound)))

private theorem exists_lift_of_mem_span {y : D.Field} (hy : y ∈ D.localizedEvalSpace D.globalWeightBound) :
    ∃ Q ∈ weightAtMost p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.globalWeightBound : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y :=
  D.exists_bounded_numerator hy

private theorem exists_decomposition (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.differenceChartEquations) :
    ∃ (P R : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ weightAtMost p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧
          R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧
        D.graphEval2 (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ∧
      o ∈ D.localizedEvalSpace D.k ∧ v ∈ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k ∧ q = D.graphEval2 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.shift_span_mono (Nat.cast_nonneg D.k) D.one_mem_filtration_zero2)

private theorem lift_graph_pull_inl_eq_lift_base (F : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) : D.liftGraphVars (pull p (PrimeFieldClosure p) D.n .inl F) =
    D.pullLeft F := by
  have h1 : pull p (PrimeFieldClosure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PrimeFieldClosure p) _ (fun s => wittVariables p (fun _ : α ⊕ β => D.n) (PrimeFieldClosure p) (Sum.inl s)) F := rfl
  rw [liftGraphVars, pullLeft, h1, ArithmeticCore.UniformSelection.IsSplitGadget.pull_ev]
  simp only [ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations.map_pull_wittVariables]
  rfl

private theorem lift_den_power_mem_weight_at_most : D.pullLeft D.denominatorFrobeniusPower2 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.N := by
  have : CharP (PrimeFieldClosure p) p := inferInstance
  rw [← D.lift_graph_pull_inl_eq_lift_base, D.pull_denominator_frobenius_power]
  exact (D.split_gadget_property_all_levels (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.denominator_frobenius_power_weight_bound
          (β := β) D.nPos D.denLe)

private theorem lift_base_mem_weight_at_most {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n α}
    (hQ : Q ∈ weightAtMost p _ (PrimeFieldClosure p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.pullLeft Q ∈ weightAtMost p _ (PrimeFieldClosure p) ω b :=
  (D.split_gadget_property_all_levels (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem weight_bound_of_unit_weight {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) D.n ι} (h : Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) : Q ∈ weightAtMost p _ (PrimeFieldClosure p) ω (b * t) := by
  refine mem_weightAtMost_iff.2 fun m hm => (indexWeight_mono (ω' := fun _ => t) hω m).trans ?_
  have e : indexWeight p (fun _ : ι => t) m = indexWeight p 1 m * t := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 h m hm) ht

private theorem prod_mem_weightAtMost {ι : Type} (s : Finset ι) (f : ι → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) : ∏ i ∈ s, f i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost6 (p := p) (K := PrimeFieldClosure p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16
      (mul_mem_weightAtMost (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem natCast_le_one5 (m : ℕ) : (m : Submodule (PrimeFieldClosure p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem mul_le_filtration_add {A B : Submodule (PrimeFieldClosure p) D.Field} {x y : ℝ} (hA : A ≤ D.localizedEvalSpace x)
    (hB : B ≤ D.localizedEvalSpace y) :
    A * B ≤ D.localizedEvalSpace (x + y) :=
  (mul_le_mul' hA hB).trans (D.filtration_mul_le_add x y)

private def HasStageLift (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) (P : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β)) : Prop :=
  ∃ R : WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ weightAtMost p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧
    R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D.k ∧ D.graphEval2 (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k

private def admissibleEvalSpan (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Submodule (PrimeFieldClosure p) D.Field :=
  Submodule.span (PrimeFieldClosure p) (D.graphEval2 '' {P | D.HasStageLift 𝒞 a P})

private def admissibleProductSpan (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a j : ℕ) : Submodule (PrimeFieldClosure p) D.Field :=
  Submodule.span (PrimeFieldClosure p)
    {y | ∃ P : Fin j → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β), (∀ i, D.HasStageLift 𝒞 a (P i)) ∧ y =
        D.graphEval2 (∏ i, P i)}

private theorem admissible_span_le_filtration (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) :
    D.admissibleEvalSpan 𝒞 a ≤ D.localizedEvalSpace ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.graph_eval_mem_filtration hP)

private theorem admissible_span_pow_le_product_span (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a j : ℕ) :
    D.admissibleEvalSpan 𝒞 a ^ j ≤ D.admissibleProductSpan 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [admissibleEvalSpan, admissibleProductSpan, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem chain_power_mul_le_global_filtration (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ a) * D.localizedEvalSpace (D.spanLevel a) ≤ D.localizedEvalSpace D.globalWeightBound := by
  refine (D.mul_le_filtration_add ((pow_le_pow_left' (D.chain_sup_relations_le_filtration 𝒞 h𝒞 ha) _).trans (D.span_pow_le _))
    le_rfl).trans (D.shift_span_mono ?_)
  have h := D.stage_bound_add_power_cost_le_global ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.spanLevel a : ℕ) : ℝ) ≤ D.globalWeightBound := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.spanLevel a ≤ D.globalWeightBound)
  push_cast at h' ⊢
  linarith

private theorem chain_power_mul_le_vanishing_space (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (hPrevBound : D.CoverStage 𝒞 a) :
    (𝒞 a ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ a) * D.localizedEvalSpace (D.spanLevel a) ≤ D.liftSubmodule (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.exists_lift_of_mem_span (D.chain_power_mul_le_global_filtration 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, hPrevBound y hy Q hQ⟩

private theorem isGrowthFunction_mono {i j : ℕ} (h : D.scaledGermValuation i ≤ D.scaledGermValuation j) : D.liftSubmodule i ≤ D.liftSubmodule j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem admissible_prod_mul_mem_next_space (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ}
    (ha : a < D.len)
    (hPrevBound : D.CoverStage 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → WittCoordinatePolynomial (PrimeFieldClosure p) D.n (α ⊕ β))
    (hP : ∀ i, D.HasStageLift 𝒞 a (P i)) {z : D.Field} {height12 : ℕ} (hz : z ∈ D.localizedEvalSpace height12)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + height12 ≤ D.globalWeightBound) :
    D.graphEval2 (∏ i, P i) * z ∈ D.liftSubmodule (3 * (a + 1)) := by
  choose R hR using hP
  have hProdMem : ∏ i, P i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.prod_mem_weightAtMost Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.graph_eval_mem_filtration hProdMem
  have hy : D.graphEval2 (∏ i, P i) * z ∈ D.localizedEvalSpace D.globalWeightBound :=
    D.shift_span_mono (by exact_mod_cast hb) (D.filtration_mul_le_add _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.localizedEvalSpace D.globalWeightBound := D.shift_span_mono
      (by exact_mod_cast (show height12 ≤ D.globalWeightBound by omega)) hz
  obtain ⟨Q, hQAdm, hQ⟩ := D.exists_lift_of_mem_span hy
  obtain ⟨O, hOAdm, hO⟩ := D.exists_lift_of_mem_span hz'
  obtain ⟨clearedNum, hQAux2, hQEq⟩ := D.exists_bounded_numerator hgA
  refine ⟨Q, hQ, ?_⟩
  have hTwoLe : 2 ≤ D.globalWeightBound := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.baseWeight := Nat.mul_pos (by omega) (by omega)
    unfold globalWeightBound
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, hnLarge, hFifthPowBound, hPowSixLower, hSeventhNonzero⟩ := arith_bounds (t := D.t) hTwoLe
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.globalWeightBound by omega) D.transfer_bound_le_c
  set baseBound13 := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with hBaseLe11
  set b := (D.n * D.N + 1) * baseBound13 + 1 with hb'
  have hrel : clearedNum * O = D.denominatorFrobeniusPower2 ^ (D.n * baseBound13) * Q := by
    apply IsFractionRing.injective (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, hQEq, hO, hQ, show D.denominatorExponent3 = D.n * D.globalWeightBound from rfl]
    ring
  have hst : D.liftGraphVars (D.T (∏ i, P i)) ∈ D.scaledGermValuation (3 * a + 2) :=
    D.lift_transform_prod_mem_null_add_two 𝒞 h𝒞 ha hPrevBound P R hR
  have hTwoBLe : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.cubeLe)
  have hProdMemB : ∏ i, P i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ baseBound13 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : baseBound13 ≤ (D.n * D.N + 1) * baseBound13 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 hProdMem (by exact_mod_cast h3)
  have hNumMemB : clearedNum ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (b : ℝ) :=
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 hQAux2
        (by exact_mod_cast (show (D.n * D.N + 1) * baseBound13 ≤ b by omega))
  have hTransfer := D.transfer (by omega) hTwoBLe hn2 hProdMemB hNumMemB hQEq.symm
  have hProdEq : D.pullLeft clearedNum * D.pullLeft O = D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * baseBound13) * D.pullLeft Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have hPowEq : D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b) + D.n * baseBound13) * D.pullLeft Q =
      D.liftGraphVars (D.T (∏ i, P i)) * (D.pullLeft O * D.pullLeft
          D.denominatorFrobeniusPower2 ^ (D.n * baseBound13 + D.n * (2 * b - 1))) -
        (D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * baseBound13 + D.n * (2 * b - 1)) * D.liftGraphVars (D.T (∏ i, P i)) -
          D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)) * D.pullLeft clearedNum) * D.pullLeft O := by
    linear_combination (-(D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b)))) * hProdEq
  have hOMem : D.pullLeft O ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (((D.n * D.N + 1) * D.globalWeightBound : ℕ) : ℝ) :=
    D.lift_base_mem_weight_at_most (by rw [Pi.one_comp]; exact hOAdm)
  have hPowMem := mul_mem_weightAtMost hOMem (pow_mem_weight_le D.lift_den_power_mem_weight_at_most (D.n * baseBound13 + D.n * (2 * b - 1)))
  have hmem : D.pullLeft D.denominatorFrobeniusPower2 ^ (D.n * (2 * b) + D.n * baseBound13) * D.pullLeft Q ∈
      (D.scaledGermValuation (3 * a + 2) ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [hPowEq]
    refine sub_mem ?_ ?_
    · refine mem_mul_weightAtMost_mono le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) hPowMem)
      exact_mod_cast hnLarge
    · refine mem_mul_weightAtMost_mono le_sup_right ?_ (mul_mem_submodule_mul_weight_at_most6 hTransfer hOMem)
      exact_mod_cast hn3
  have hB : D.pullLeft Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (D.c : ℝ) :=
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 (D.lift_base_mem_weight_at_most (by rw [Pi.one_comp]; exact hQAdm))
      (by exact_mod_cast hPowSixLower)
  have hQMem : D.pullLeft Q ∈ weightAtMost p _ (PrimeFieldClosure p) D.τ (D.c : ℝ) :=
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.Denominators2.mem_weight_at_most_of_le16 (D.lift_base_mem_weight_at_most
      (D.weight_bound_of_unit_weight (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.tauBounds _).2) hQAdm)) (by exact_mod_cast hSeventhNonzero)
  have hcan := D.mem_scaledGerm_succ_of_mul_mem (j := 3 * a + 2) (by omega) hFifthPowBound le_rfl hB hQMem hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.pullLeft Q * 1 ∈ (D.scaledGermValuation (3 * a + 2 + 1) ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (one_mem_weightAtMost6 (by positivity))
  rwa [mul_one] at h1

theorem forward_chain_vanishing_succ (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞) {a : ℕ} (ha : a < D.len)
    (hPrevBound : D.CoverStage 𝒞 a) : D.CoverStage 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.liftSubmodule (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (WittCoordinatePolynomial (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have hGrowthStepLe : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.baseWeight + D.spanLevel (a + 1) ≤
      D.spanLevel a := by
    have h := D.stage_bound_succ_add_cost_le ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.baseWeight ≤
        D.baseWeight * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have hDeflateLe : D.spanLevel a ≤ D.globalWeightBound := by
    have := D.stage_bound_add_power_cost_le_global ha.le; omega
  have hKLe : (D.N + 1) * D.k + D.k ≤ D.baseWeight := D.relation_cost_add_k_le_step_bound
  have hSpanRefl : D.localizedEvalSpace D.k ≤ D.localizedEvalSpace D.k := le_rfl
  have hSpanMul : D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k ≤ D.localizedEvalSpace D.baseWeight :=
    (D.mul_le_filtration_add (D.admissible_span_le_filtration 𝒞 a) hSpanRefl).trans (D.shift_span_mono (by exact_mod_cast hKLe))
  have hSupMul : (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k ≤ D.localizedEvalSpace D.baseWeight := D.chain_sup_mul_le_step_filtration 𝒞 h𝒞 ha.le
  have hSubmodulePowLe : ∀ {Z : Submodule (PrimeFieldClosure p) D.Field} {x : ℕ}, Z ≤ D.localizedEvalSpace x → ∀ j : ℕ, Z ^ j ≤
      D.localizedEvalSpace (j * x : ℕ) :=
    fun hZLe j => (pow_le_pow_left' hZLe j).trans ((D.span_pow_le j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.differenceChartEquations ≤
      D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k ⊔ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, hvSpec, rfl⟩ := D.exists_decomposition 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, hvSpec, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.liftSubmodule (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have hJLeSum : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.natCast_le_one5 _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at hJLeSum hGrowthStepLe ⊢
  generalize hm : (D.H + 2) ^ a = m at hJLeSum hGrowthStepLe ⊢
  rcases le_or_gt j L with hjCase | hjCase
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k) ^ j *
        ((𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ^ (m + L - j) *
        D.localizedEvalSpace (D.spanLevel (a + 1)) = (𝒞 a ⊔ D.differenceChartEquations) ^ m * (D.localizedEvalSpace D.k ^ m *
          ((𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ^ r * (D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k) ^ j *
            D.localizedEvalSpace (D.spanLevel (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.differenceChartEquations) ^ m * D.localizedEvalSpace (D.spanLevel a) ≤ D.liftSubmodule (3 * a) by
      rw [← hm]; exact D.chain_power_mul_le_vanishing_space 𝒞 h𝒞 ha.le hPrevBound).trans
      (D.isGrowthFunction_mono (D.null_space_le_next_triple a)))
    refine (D.mul_le_filtration_add (D.mul_le_filtration_add (D.mul_le_filtration_add (hSubmodulePowLe hSpanRefl m) (hSubmodulePowLe hSupMul r)) (hSubmodulePowLe hSpanMul j))
        le_rfl).trans
      (D.shift_span_mono ?_)
    have : m * D.k + r * D.baseWeight + j * D.baseWeight + D.spanLevel (a + 1) ≤ D.spanLevel a := by
      have h1 : m * D.k ≤ m * D.baseWeight := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.baseWeight + j * D.baseWeight = L * D.baseWeight := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.baseWeight = m * D.baseWeight + L * D.baseWeight := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ^ (m + L - (L + s)) *
        D.localizedEvalSpace (D.spanLevel (a + 1)) = D.admissibleEvalSpan 𝒞 a ^ L * (D.localizedEvalSpace D.k ^ L *
          (D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k) ^ s * ((𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ^ (m - s) *
            D.localizedEvalSpace (D.spanLevel (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have hBoundSum : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.baseWeight + (m - s) * D.baseWeight + D.spanLevel (a + 1)) ≤ D.globalWeightBound := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.baseWeight := by
        have := Nat.mul_le_mul_left L hKLe
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.baseWeight + (m - s) * D.baseWeight = m * D.baseWeight := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.baseWeight = m * D.baseWeight + L * D.baseWeight := Nat.add_mul _ _ _
      omega
    have hProdLe : D.localizedEvalSpace D.k ^ L * (D.admissibleEvalSpan 𝒞 a * D.localizedEvalSpace D.k) ^ s *
        ((𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ^ (m - s) * D.localizedEvalSpace (D.spanLevel (a + 1)) ≤
          D.localizedEvalSpace (L * D.k + s * D.baseWeight + (m - s) * D.baseWeight + D.spanLevel (a + 1) : ℕ) :=
      (D.mul_le_filtration_add (D.mul_le_filtration_add (D.mul_le_filtration_add (hSubmodulePowLe hSpanRefl L) (hSubmodulePowLe hSpanMul s)) (hSubmodulePowLe hSupMul (m - s)))
          le_rfl).trans
        (D.shift_span_mono (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.admissible_span_pow_le_product_span 𝒞 a L) hProdLe).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.liftSubmodule (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.admissible_prod_mul_mem_next_space 𝒞 h𝒞 ha hPrevBound P hP hz hBoundSum
    · rw [zero_mul]; exact (D.liftSubmodule (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
