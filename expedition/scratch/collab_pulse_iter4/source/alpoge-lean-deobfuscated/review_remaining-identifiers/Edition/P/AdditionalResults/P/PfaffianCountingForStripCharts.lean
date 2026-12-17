/- Reading edition
Identifies chart-compatible functions on coordinate charts with powers of a span of
generators. Composing strip parametrisations with modular generator functions then gives
smoothness, bounded partials and a tower-exponential zero-count bound.
-/

import Mathlib
import P.AdditionalResults.M.ModularStripChartGenerators

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.StripCoordinates

open Metric Set Module ChartCalculus AckermannDomination AdjointBasics FrameStability PfaffianCounting

theorem smooth_and_zero_bound_adjoin_inverses {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : LocalAlgebraicChart X} {b : ℕ → ℕ} (hC : IsCOneChart C) (h : HasZeroCountBound C b) (g : I → X → ℝ) (hg : ∀ i, ArithmeticCompatibleForms C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    IsCOneChart ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      HasZeroCountBound ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, IsCOneChart ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (cont_diff_on_of_chart_fn hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact zero_count_bound_of_fewer_generators (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := zero_count_bound_invert (hS T) (mono18 (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine zero_count_bound_mono (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (zero_count_bound_of_fewer_generators ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def listFrame (L : List (hasGraphSizeBound ι)) : LocalAlgebraicChart (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem one_mem_generator_span (L : List (hasGraphSizeBound ι)) : (1 : hasGraphSizeBound ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem mem_span_pow_mono (L : List (hasGraphSizeBound ι)) {d e : ℕ} (h : d ≤ e) {f : hasGraphSizeBound ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (one_mem_generator_span L)

theorem mem_span_pow_of_chart_fn {L : List (hasGraphSizeBound ι)} {d : ℕ} {f : hasGraphSizeBound ι} (h : ArithmeticCompatibleForms (listFrame L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact mem_span_pow_mono L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem chart_fn_of_mem_span_pow {L : List (hasGraphSizeBound ι)} (d : ℕ) : ∀ f ∈ W L ^ d, ArithmeticCompatibleForms (listFrame L) d f := by
  have h1 : ∀ f ∈ W L, ArithmeticCompatibleForms (listFrame L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact chart_fn_const_mul a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem split_coords_mem_upper_domain {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : splitCoords e₁ e₂ x n ∈ ModularUnlikelyIntersections.upperHalf :=
  lt_trans (by norm_num) (strip_param_mem_strip _ _).2

def EnumeratesGrowth {ν : Type} (e₁ e₂ : ν → ι) (L : List (hasGraphSizeBound ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ FiniteGrowthAlgebra, φ = fun x => h (splitCoords e₁ e₂ x n)

theorem chart_fn_split_coords_comp {ν : Type} {e₁ e₂ : ν → ι} {L : List (hasGraphSizeBound ι)} (hL : EnumeratesGrowth e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : ArithmeticCompatibleForms upperHalfFrame d f) : ArithmeticCompatibleForms (listFrame L) d (fun x => f (splitCoords e₁ e₂ x n)) :=
  chart_fn_pullback (C := upperHalfFrame) (D := listFrame L) (fun x => splitCoords e₁ e₂ x n) (fun x _ => split_coords_mem_upper_domain e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cont_diff_split_coords {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => splitCoords e₁ e₂ x n) :=
  (cont_diff_strip_param k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem scaleChain (hJCastNonneg : ModularDifferentialIdentities) {ν : Type} {e₁ e₂ : ν → ι} {L : List (hasGraphSizeBound ι)} (hL : EnumeratesGrowth e₁ e₂ L) {φ : hasGraphSizeBound ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (cont_diff_on_generator hJCastNonneg hh k).comp_contDiff (cont_diff_split_coords e₁ e₂ n k) fun x => split_coords_mem_upper_domain e₁ e₂ x n

theorem bounded_partials (hJCastNonneg : ModularDifferentialIdentities) {ν : Type} {e₁ e₂ : ν → ι} {L : List (hasGraphSizeBound ι)} (hL : EnumeratesGrowth e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : HasBoundedPartials S L := by
  intro φ hφ
  refine ⟨scaleChain hJCastNonneg hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have hOneSubReSqCompatible : ArithmeticCompatibleForms upperHalfFrame 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    chart_fn_add_smul (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine mem_span_pow_mono L (d := 8) (by omega) (mem_span_pow_of_chart_fn (.congr (fun x _ => ?_) (chart_fn_split_coords_comp hL n (.add
    (chart_fn_const_mul (.mul (.mul (.mul hOneSubReSqCompatible hOneSubReSqCompatible) chart_fn_re_weight) (chart_fn_fderiv_generator hJCastNonneg hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (chart_fn_const_mul (.mono (by omega) (.mul (.mul (.mul chart_fn_im_shift chart_fn_im_shift) chart_fn_im_weight) (chart_fn_fderiv_generator hJCastNonneg hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((coord_properties (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((scaled_profile_properties (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => splitCoords e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have hDifferentiableAt := ((((cont_diff_on_generator hJCastNonneg hh 1).differentiableOn (by simp)).differentiableAt
    (isOpen_upperHalf.mem_nhds (split_coords_mem_upper_domain e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => splitCoords e₁ e₂ x n) x _ = _
  rw [hDifferentiableAt]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (splitCoords e₁ e₂ x n).re = coord9 (x (e₁ n)) := strip_param_re _ _
  have r2 : (splitCoords e₁ e₂ x n).im - 3 / 4 = scaledProfile (x (e₂ n)) := by rw [splitCoords, strip_param_im]; ring
  simp only [reDecay, imDecay, r1, r2]
  ring

theorem slotDegree_eq_head_add (k x : ℕ) : PfaffianCounting.slotDegree k x = EffectiveZilberPink.slotDegree k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [EffectiveZilberPink.tower_succ2, ← ih]; rfl

theorem left_independent_input_proof (hJCastNonneg : ModularDifferentialIdentities) (hIndexJ : ModularStripCountingBound) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (hasGraphSizeBound ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : EnumeratesGrowth e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : UniformQuantitativeBounds (listFrame L) S (EffectiveZilberPink.slotDegree 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have hCardCombinedRange : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have hCardKappaEq : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← hCardCombinedRange]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ generatorList, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (modularStripChart N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (modularStripChart N).G := fun m f hf =>
    ⟨⟨m, f, mem_basic_function_list_iff.1 hf, Or.inl rfl⟩, ⟨m, f, mem_basic_function_list_iff.1 hf, Or.inr rfl⟩⟩
  have hBaseConditions : IsCOneChart (modularStripChart N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (modularStripChart N).U :=
        (cont_diff_on_basic_function hJCastNonneg (mem_basic_function_list_iff.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have hReCompatible : ∀ m, ArithmeticCompatibleForms (modularStripChart N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (mem_basic_function_list_iff.2 (Or.inl rfl))).1
  have hImSubCompatible : ∀ m, ArithmeticCompatibleForms (modularStripChart N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (mem_basic_function_list_iff.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : ArithmeticCompatibleForms (modularStripChart N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := smooth_and_zero_bound_adjoin_inverses hBaseConditions (hIndexJ N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (chart_fn_add_smul c1 (.mul (hReCompatible m) (hReCompatible m)) (-1))
      · exact .mono (by omega) (hImSubCompatible m)
      · exact .add c1 (.mul (hReCompatible m) (hReCompatible m))
      · exact .add c1 (.mul (hImSubCompatible m) (hImSubCompatible m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set extendedGenerators : LocalAlgebraicChart (Fin N → ℂ) := ⟨(modularStripChart N).U, (modularStripChart N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have hCompatibleOfBase : ∀ {d f}, ArithmeticCompatibleForms (modularStripChart N) d f → ArithmeticCompatibleForms extendedGenerators d f := fun h =>
    mono18 (C := modularStripChart N) (C' := extendedGenerators) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, ArithmeticCompatibleForms extendedGenerators 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => splitCoords e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (extendedGenerators.ext (κ → ℝ)).U := fun x => ⟨fun m => strip_param_mem_strip _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = splitCoords e₁ e₂ x n := fun x n => by simp [φ]
  have hCoordRepresentation : ∀ i, ∃ f, ArithmeticCompatibleForms (extendedGenerators.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, chart_fn_ext_fst (.mul (hCompatibleOfBase (hReCompatible (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, splitCoords, strip_param_re]; exact (coord_properties _).2.1
      · refine ⟨_, chart_fn_ext_fst (.mono (by omega) (chart_fn_add_smul (hCompatibleOfBase (hImSubCompatible (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, splitCoords, strip_param_im, add_sub_cancel_left]; exact (scaled_profile_properties _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using hCoordRepresentation
  have hPhiDifferentiable : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (cont_diff_split_coords e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z hZ
  refine (subring_counting_of_local_diffeo (C := extendedGenerators.ext (κ → ℝ)) (D := listFrame L) φ 2 S _ (smooth_ext hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨hPhiDifferentiable x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z hZ).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((differentiable_at_of_chart_fn (smooth_ext hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (hPhiDifferentiable x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), chart_fn_ext_fst (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases mem_generator_list_iff.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), hCompatibleOfBase (.gen (hgen _ q hq).1), hCompatibleOfBase (.gen (hgen _ q hq).2)]
  · show EffectiveZilberPink.slotDegree 6 _ ≤ _
    rw [show EffectiveZilberPink.slotDegree 8 S = EffectiveZilberPink.slotDegree 6 (EffectiveZilberPink.slotDegree 1 (EffectiveZilberPink.slotDegree 1 S)) by rw [tower_comp, tower_comp]]
    have hB : ScaleAtLeast65536 (EffectiveZilberPink.slotDegree 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine tower_mono_base 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ EffectiveZilberPink.slotDegree 1 S := exponent_le_slotDegree 1 S
    have a2 : 65536 ≤ EffectiveZilberPink.slotDegree 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, slot_degree_zero]
    nlinarith

end EffectiveZilberPink.K.StripCoordinates

namespace EffectiveZilberPink.K

open Set ChartCalculus AdjointBasics StripCoordinates PfaffianCounting

theorem pfaffian_counting_proof (hJCastNonneg : ModularDifferentialIdentities) (hIndexJ : ModularStripCountingBound) : hProj4 := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ EnumeratesGrowth e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (cont_diff_strip_param 0).continuous,
    fun p q h => ?_, range_strip_param⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, nuData, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, bounded_partials hJCastNonneg hL h1, fun S' h => ⟨by omega, by omega, ν, nuData, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [slotDegree_eq_head_add]
      have hS : IsCOneChart (listFrame L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (scaleChain hJCastNonneg hL hg 1).contDiffOn]⟩
      refine left_independent_input_proof hJCastNonneg hIndexJ he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (chart_fn_finset_sum Finset.univ fun i => chart_fn_const_mul (chart_fn_of_mem_span_pow S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => differentiable_at_of_chart_fn hS (chart_fn_of_mem_span_pow S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ nuData e₁ e₂ S he h1 h2
    have hL : EnumeratesGrowth e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        FiniteGrowthAlgebra.map fun h x => h (splitCoords e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, nuData, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (poly_map_complex_iff_re_im _ _).1 (poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inl rfl)))
    obtain ⟨hFirstCondition, hSecondCondition⟩ := (poly_map_complex_iff_re_im _ _).1 (poly_map_j_invariant hJCastNonneg)
    have c1 := mem_span_pow_of_chart_fn (chart_fn_split_coords_comp hL n a1)
    have c2 := mem_span_pow_of_chart_fn (chart_fn_split_coords_comp hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, mem_span_pow_of_chart_fn (chart_fn_split_coords_comp hL n hFirstCondition), mem_span_pow_of_chart_fn (chart_fn_split_coords_comp hL n hSecondCondition)⟩
  · have a1 : coord9 p.1 = coord9 q.1 := by rw [← strip_param_re p.1 p.2, ← strip_param_re q.1 q.2]; exact congrArg _ h
    have a2 : scaledProfile p.2 = scaledProfile q.2 := by
      have := congrArg Complex.im h
      simp only [strip_param_im] at this
      linarith
    exact Prod.ext ((coord_properties p.1).2.1.trans    (by rw [a1]; exact (coord_properties q.1).2.1.symm))
      ((scaled_profile_properties p.2).2.1.trans (by rw          [a2]; exact (scaled_profile_properties q.2).2.1.symm))

end EffectiveZilberPink.K
