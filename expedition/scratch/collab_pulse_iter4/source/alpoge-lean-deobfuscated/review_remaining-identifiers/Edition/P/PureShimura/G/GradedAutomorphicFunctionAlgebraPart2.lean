/- Reading edition
Establishes closure properties of holomorphic, polynomial-growth and weighted automorphic
functions, then proves the generated strip algebra is a graded domain whose weight pieces
are independent and span everything.
-/

import Mathlib
import P.PureShimura.M.ModularJetAlgebraStatementFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial Classical
open GeometricPointStabilizers (isAutomorphicOfWeight GradingRep)

section AnalyticBounds3
variable {D : Datum2}

theorem isHolomorphicAtIdentity_add {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem isHolomorphicAtIdentity_mul {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem isHolomorphicAtIdentity_const (c : ℂ) : D.IsHolomorphicAtIdentity (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem isHolomorphicAtIdentity_congr {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (h : Set.EqOn f g D.X) : D.IsHolomorphicAtIdentity g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem polynomialGrowth_congr {f g : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) (h : Set.EqOn f g D.X) : g ∈ D.polynomialGrowthFunctions := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨isHolomorphicAtIdentity_congr h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem const_mem_polynomialGrowth (c : ℂ) : (fun _ => c : Vec2 D.n ℝ → ℂ) ∈ D.polynomialGrowthFunctions :=
  ⟨isHolomorphicAtIdentity_const c, ‖c‖, 0, fun y _ => by simp⟩

theorem add_mem_polynomialGrowth {f g : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) (hg : g ∈ D.polynomialGrowthFunctions) : f + g ∈ D.polynomialGrowthFunctions := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨isHolomorphicAtIdentity_add h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have hWeightNonneg13 : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have hWeightPrimeNonneg : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 hWeightNonneg13 (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 hWeightPrimeNonneg (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem mul_mem_polynomialGrowth {f g : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) (hg : g ∈ D.polynomialGrowthFunctions) : f * g ∈ D.polynomialGrowthFunctions := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨isHolomorphicAtIdentity_mul h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have hWeightNonneg13 : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have hWeightPrimeNonneg : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) hWeightNonneg13) (mul_le_mul_of_nonneg_right (le_abs_self C') hWeightPrimeNonneg)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem sum_mem_polynomialGrowth {ι : Type} (s : Finset ι) (g : ι → Vec2 D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.polynomialGrowthFunctions) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.polynomialGrowthFunctions := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const_mem_polynomialGrowth 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact add_mem_polynomialGrowth (h a) ih

variable (Γ : Subgroup (IntGL D.n))

theorem isAutomorphicOfWeight_zero (k : ℕ) : isAutomorphicOfWeight D Γ k 0 :=
  ⟨const_mem_polynomialGrowth 0, fun _ _ _ _ => by simp⟩

theorem isAutomorphicOfWeight_const_one : isAutomorphicOfWeight D Γ 0 (fun _ => 1) := ⟨const_mem_polynomialGrowth 1, fun _ _ _ _ => by simp⟩

theorem isAutomorphicOfWeight_add {k : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hf : isAutomorphicOfWeight D Γ k f) (hg : isAutomorphicOfWeight D Γ k g) : isAutomorphicOfWeight D Γ k (f + g) :=
  ⟨add_mem_polynomialGrowth hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem isAutomorphicOfWeight_smul {k : ℕ} (c : ℂ) {f : Vec2 D.n ℝ → ℂ} (hf : isAutomorphicOfWeight D Γ k f) : isAutomorphicOfWeight D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact mul_mem_polynomialGrowth (const_mem_polynomialGrowth c) hf.1

theorem isAutomorphicOfWeight_mul {a b : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hf : isAutomorphicOfWeight D Γ a f) (hg : isAutomorphicOfWeight D Γ b g) : isAutomorphicOfWeight D Γ (a + b) (f * g) :=
  ⟨mul_mem_polynomialGrowth hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem isAutomorphicOfWeight_of_le {Γ' : Subgroup (IntGL D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : Vec2 D.n ℝ → ℂ} (hf : isAutomorphicOfWeight D Γ k f) :
    isAutomorphicOfWeight D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem homogeneousCoefficients_iff_automorphic {M k : ℕ} {f : Vec2 D.n ℝ → ℂ} : D.IsAutomorphicForm M k f ↔ isAutomorphicOfWeight D (D.level2 M) k f := Iff.rfl

theorem arithmeticAction_one8 (y : Vec2 D.n ℝ) : act2 (1 : IntGL D.n) y = y := by
  simp [act2]

theorem arithmeticAction_mul10 (a b : IntGL D.n) (y : Vec2 D.n ℝ) : act2 (a * b) y = act2 a (act2 b y) := by
  simp only [act2, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem arithmeticAction_image_eq {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : act2 γ '' D.X = D.X := by
  unfold Datum2.level2 at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [arithmeticAction_one8]
  | mul a b _ _ ha hb =>
    rw [show act2 (a * b) = act2 a ∘ act2 b from funext (arithmeticAction_mul10 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc act2 a⁻¹ '' D.X = act2 a⁻¹ '' (act2 a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← arithmeticAction_mul10, arithmeticAction_one8]

theorem arithmeticAction_mem {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : act2 γ y ∈ D.X := by
  rw [← arithmeticAction_image_eq h]; exact ⟨y, hy, rfl⟩

end AnalyticBounds3

section QuantitativeTheory
variable {D : Datum2} {M w : ℕ}

def sliceAt (F : D.X × ℂ → ℂ) (t : ℂ) (y : Vec2 D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem subst_computed_inputs_eq_sliceAt (r : ModularFunctionAlgebra D M w) : evalAtOne3 r = sliceAt r.1 1 := rfl

def isFiniteGradedSum (D : Datum2) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → Vec2 D.n ℝ → ℂ),
  (∀ i, g i ∈ D.polynomialGrowthFunctions) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem isFiniteGradedSum_of_mem {F : D.X × ℂ → ℂ} (hF : F ∈ ModularFunctionAlgebra D M w) : isFiniteGradedSum D F := by
  unfold ModularFunctionAlgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => const_mem_polynomialGrowth c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => mul_mem_polynomialGrowth (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem sliceAt_mem_polynomialGrowth {F : D.X × ℂ → ℂ} (h : isFiniteGradedSum D F) (t : ℂ) : sliceAt F t ∈ D.polynomialGrowthFunctions := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.polynomialGrowthFunctions :=
    sum_mem_polynomialGrowth _ _ fun i => (mul_mem_polynomialGrowth (const_mem_polynomialGrowth (t ^ e i)) (hg i) :)
  exact polynomialGrowth_congr hs fun y hy => by simp [sliceAt, hy, hF]

theorem eq_zero_of_vanish_on_infinite {F : D.X × ℂ → ℂ} (h : isFiniteGradedSum D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem isDomain_boundedStrip (hI : D.IsAnalyticallyIrreducible D.X) : IsDomain (ModularFunctionAlgebra D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (ModularFunctionAlgebra D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : ModularFunctionAlgebra D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (ModularFunctionAlgebra D M w) := ⟨fun {a b} hab => by
    have ha := isFiniteGradedSum_of_mem a.2
    have hb := isFiniteGradedSum_of_mem b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (sliceAt_mem_polynomialGrowth ha t).1 (sliceAt_mem_polynomialGrowth hb t).1 (fun y hy => by
        have := congrArg (fun r : ModularFunctionAlgebra D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [sliceAt, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [sliceAt, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [sliceAt, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((eq_zero_of_vanish_on_infinite ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((eq_zero_of_vanish_on_infinite hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem reduceInteger_top (n : ℕ) : project2 (⊤ : RationalSubspace n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [countable_algebraicClosure_rat]; split_ifs <;> simp

theorem isAnalyticallyIrreducible_of_bounds (h5 : F.SpecialLieStructure) (D : Datum2) : D.IsAnalyticallyIrreducible D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hTopY : D.TorsionMatrixCompatibility ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [reduceInteger_top]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ hTopY).2.2.2.2.2.2.2.1
  have ws : D.subspaceSlice ⊤ D.y₀ = D.X := by
    ext y; simp [Datum2.subspaceSlice, reduceInteger_top]
  rwa [ws] at h

theorem mem_weightSpan_iff {Γ : Subgroup (IntGL D.n)} {k : ℕ} {r : ModularFunctionAlgebra D M w} :
    r ∈ Point3 M w Γ k ↔ ∃ f, isAutomorphicOfWeight D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold Point3 at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, isAutomorphicOfWeight_zero Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, hGEq⟩ := hy
      exact ⟨f + g, isAutomorphicOfWeight_add Γ hf hg, by funext p; simp [ex, hGEq, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, isAutomorphicOfWeight_smul Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem mul_mem_weightSpan2 {Γ : Subgroup (IntGL D.n)} {j k : ℕ} {a b : ModularFunctionAlgebra D M w} (ha : a ∈ Point3 M w Γ j)
    (hb : b ∈ Point3 M w Γ k) : a * b ∈ Point3 M w Γ (j + k) := by
  obtain ⟨f, hf, hFEq⟩ := mem_weightSpan_iff.1 ha
  obtain ⟨g, hg, hGEq2⟩ := mem_weightSpan_iff.1 hb
  refine mem_weightSpan_iff.2 ⟨f * g, by rw [mul_add]; exact isAutomorphicOfWeight_mul Γ hf hg, ?_⟩
  funext p; simp [hFEq, hGEq2, hat, pow_add]; try ring

theorem one_mem_weightSpan_zero (Γ : Subgroup (IntGL D.n)) : (1 : ModularFunctionAlgebra D M w) ∈ Point3 M w Γ 0 :=
  mem_weightSpan_iff.2 ⟨fun _ => 1, by rw [mul_zero]; exact isAutomorphicOfWeight_const_one Γ, by funext p; simp [hat]⟩

theorem hat_mem_boundedStrip {k : ℕ} {f : Vec2 D.n ℝ → ℂ} (hf : D.IsAutomorphicForm M (w * k) f) : hat D k f ∈ ModularFunctionAlgebra D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem iSup_weightSpan_eq_top : ⨆ k, Point3 M w (D.level2 M) k = ⊤ := by
  have mul : ∀ a b : ModularFunctionAlgebra D M w, a ∈ ⨆ k, Point3 M w (D.level2 M) k → b ∈ ⨆ k, Point3 M w (D.level2 M) k →
      a * b ∈ ⨆ k, Point3 M w (D.level2 M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, mul_mem_weightSpan2 hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ ModularFunctionAlgebra D M w), (⟨F, hF⟩ : ModularFunctionAlgebra D M w) ∈ ⨆ k, Point3 M w (D.level2 M) k := by
    intro F hF
    unfold ModularFunctionAlgebra at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (mem_weightSpan_iff.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, Point3 M w (D.level2 M) k) c
        (Submodule.mem_iSup_of_mem 0 (one_mem_weightSpan_zero (M := M) (w := w) (D.level2 M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem weightSpan_sum_eq_zero {Γ : Subgroup (IntGL D.n)} (s : Finset ℕ) (v : ℕ → ModularFunctionAlgebra D M w) (hWitness : ∀ k, v k ∈ Point3 M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf hEq6 using fun k => mem_weightSpan_iff.1 (hWitness k)
  intro k hk
  apply Subtype.ext
  rw [hEq6 k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : ModularFunctionAlgebra D M w => r.1 (p.1, t)) h0
    simpa [hEq6, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem mem_weightSpan_iff_of_le_level_three {Γ : Subgroup (IntGL D.n)} (hΓ : Γ ≤ D.level2 3) (k : ℕ) (r : ModularFunctionAlgebra D M w) :
    r ∈ Point3 M w Γ k ↔ isAutomorphicOfWeight D Γ (w * k) (evalAtOne3 r) ∧ r.1 = hat D k (evalAtOne3 r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := mem_weightSpan_iff.1 h
    have hExtEq : ∀ y ∈ D.X, evalAtOne3 r y = f y := fun y hy => by simp [evalAtOne3, hy, e, hat]
    refine ⟨⟨polynomialGrowth_congr hf.1 fun y hy => (hExtEq y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [hExtEq _ (arithmeticAction_mem (hΓ hγ) hy), hExtEq y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, hExtEq p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact mem_weightSpan_iff.2 ⟨evalAtOne3 r, h1, h2⟩

end QuantitativeTheory

theorem gradedModularAlgebraAxioms_holds (h5 : F.SpecialLieStructure) : gradedModularAlgebraAxioms := fun D M w =>
  ⟨isDomain_boundedStrip (isAnalyticallyIrreducible_of_bounds h5 D), fun r => sliceAt_mem_polynomialGrowth (isFiniteGradedSum_of_mem r.2) 1, iSup_weightSpan_eq_top, fun s v hWitness h0 => weightSpan_sum_eq_zero s v hWitness h0,
    fun Γ hΓ k r => mem_weightSpan_iff_of_le_level_three hΓ k r⟩

end PureShimura2.Auxiliary56
