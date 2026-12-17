/- Reading edition
Shows the logarithmic height of the base parameter has first moment minus one and that
admissible scale functions times high height powers are realized as maxima over finite
constant sets.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace height_growth_facts

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem dim_le_dim_iff_of_pos {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : size2 x ≤ size2 y ↔ y ≤ x := by
  unfold size2
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem eq_of_dim_eq_of_pos {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : size2 x = size2 y) : x = y :=
  le_antisymm ((dim_le_dim_iff_of_pos hy hx).1 h.ge) ((dim_le_dim_iff_of_pos hx hy).1 h.le)

theorem dim_max_one_eq_min {x : ℝ≥0} (hx : 0 < x) : size2 (max 1 x) = min 0 (size2 x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [neg_log_one] using (dim_le_dim_iff_of_pos hx one_pos).2 h
  · rw [max_eq_left h, neg_log_one, min_eq_left]
    simpa [neg_log_one] using (dim_le_dim_iff_of_pos one_pos hx).2 h

theorem scaleParameter_eq_of_comparable2 {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem parameter_mem_step (N : FiniteIntermediateField L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem valuation_le_sup_of_mem_span2 (N : FiniteIntermediateField L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem adjoin_base_eq_top (_h : FunctionFieldBase L t) :
    IntermediateField.adjoin L {(⟨t, parameter_mem_step FiniteIntermediateField.baseField9⟩ : (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 →ₐ[L] Ω :=
    { toRingHom := (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have hAdjMap := IntermediateField.adjoin_map L
    {(⟨t, parameter_mem_step FiniteIntermediateField.baseField9⟩ : (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1)} ι
  rw [Set.image_singleton] at hAdjMap
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, parameter_mem_step FiniteIntermediateField.baseField9⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← hAdjMap, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem dim_max_one_finite_steps_and_moment (point_bound_inputs : GaloisBasis) (h : FunctionFieldBase L t) :
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) ∧
      mean2 (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) = -1 := by
  have hLift64 := point_bound_inputs.hMoment3 h
  have hSaturated9 := point_bound_inputs.saturated_of_lift_base
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := hLift64.slot_optional_label_card_le FiniteIntermediateField.baseField9
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 := ⟨t, parameter_mem_step _⟩ with ht0Def2
  have ht0Ne : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : Place5 L (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 →₀ ℝ :=
    (principalDivisor L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.positiveOrderInf FiniteIntermediateField.baseField9 := by
    funext b
    have hu := (hLift64.exists_local_uniformizer_pow_factorization FiniteIntermediateField.baseField9 b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : size2 (b.1 t) = (π b).order3 t0 * b.positiveOrderInf FiniteIntermediateField.baseField9 := hlg b t0
    rw [dim_max_one_eq_min hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, principal_divisor_apply2 hSaturated9.finiteSupport2 ht0Ne, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (FiniteIntermediateField.baseField9 : FiniteIntermediateField L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (hSaturated9.poleDegree L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (adjoin_base_eq_top h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((principalDivisor L t0).poleDegree : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold Divisor2.poleDegree
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((principalDivisor L t0) P) = -max 0 (-(principalDivisor L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem eventually_exists_finset_sup_eq_mul_pow (point_bound_inputs : GaloisBasis) (h : FunctionFieldBase L t) (φ : NormalizedPlace L t → ℝ≥0)
    (hφ : ∀ b : NormalizedPlace L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : IsAdmissiblePlaceFunction fun b => size2 (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : NormalizedPlace L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have hLift64 := point_bound_inputs.hMoment3 h
  have hSaturated9 := point_bound_inputs.saturated_of_lift_base
  obtain ⟨⟨thetaBounds, hDimEq2⟩, a0, ha0, hNonneg⟩ := hS
  replace hDimEq2 : ∀ b b', NormalizedPlace.MutuallyComparable thetaBounds b b' → size2 (φ b) = size2 (φ b') := hDimEq2
  replace hNonneg : ∀ b : NormalizedPlace L t, b.1 a0 = 1 → size2 (φ b) = 0 := hNonneg
  obtain ⟨s0, hs0⟩ := hLift64.finite thetaBounds (fun b => size2 (φ b) = 0) ⟨a0, ha0, hNonneg⟩
  choose c hc0 hc using hφ
  obtain ⟨N, hNLevel, hNSpec, hLevel12⟩ := hLift64.level thetaBounds (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := hLevel12
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have hPhiPos : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : NormalizedPlace L t, ∃ n : ℤ, size2 (φ b) = n * b.positiveOrderInf N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', hComparable3⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := hLift64.conj thetaBounds b b' hComparable3
      have hc' : c b' ∈ N.1 := hNSpec _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (hLift64.exists_local_uniformizer_pow_factorization N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [hDimEq2 b b' hComparable3, hc b', hγ (c b'), hn]
  obtain ⟨hNProp, π, hπ, hPiProp, hlg, -, -⟩ := hLift64.slot_optional_label_card_le N
  let _ := hNProp
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set tElem : N.1 := ⟨t, parameter_mem_step N⟩ with hDefT
  have htElemNe : tElem ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, tElem ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := hSaturated9.poleDegree L N.1 tElem hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {tElem}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {tElem}) (M := N.1)
    omega
  let Pinf : Divisor2 L N.1 := (principalDivisor L tElem).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.indexWeight = finrank (IntermediateField.adjoin L {tElem}) N.1 := by
    rw [← hpd]
    unfold Divisor2.indexWeight Divisor2.poleDegree
    rw [Finsupp.sum_mapRange_index (by simp)]
  have hPinf : ∀ P, Pinf P = max 0 (-(P.order3 tElem)) := fun P => by
    simp [Pinf, principal_divisor_apply2 hSaturated9.finiteSupport2 htElemNe]
  choose lift26 hLiftSpec25 using hπ
  choose dimFactor hDimSpec2 using fun P => hint (lift26 P)
  obtain ⟨s, hs⟩ := hLift64.finite N (fun b => size2 (φ b) = 0) ⟨a0, ha0, hNonneg⟩
  have hsupp : (Function.support fun P => -dimFactor P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (lift26 P) with h0 | ⟨b', hb', hComparable2⟩
    · exfalso
      have e := hDimSpec2 P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (hLift64.exists_local_uniformizer_pow_factorization N (lift26 P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (hPiProp _ _).2 hComparable2, hLiftSpec25]⟩)
  let negCountDiv : Divisor2 L N.1 := Divisor2.ofFunctionOrZero fun P => -dimFactor P
  have hDivEq : ∀ P, negCountDiv P = -dimFactor P := Divisor2.assemble_apply _ hsupp
  have hDimEq : ∀ b, size2 (φ b) = dimFactor (π b) * b.positiveOrderInf N := by
    intro b
    have hComparable2 : NormalizedPlace.MutuallyComparable N (lift26 (π b)) b := (hPiProp _ _).1 (hLiftSpec25 _)
    rw [← scaleParameter_eq_of_comparable2 hComparable2, ← hDimSpec2, hDimEq2 _ _ fun a ha => hComparable2 a (hNLevel ha)]
  refine ⟨(2 * (genus2 L N.1 : ℤ) - negCountDiv.indexWeight).toNat, fun k hk => ?_⟩
  let D : Divisor2 L N.1 := negCountDiv + (k : ℤ) • Pinf
  have hDegLarge : 2 * (genus2 L N.1 : ℤ) ≤ D.indexWeight := by
    have e : D.indexWeight = negCountDiv.indexWeight + k * Pinf.indexWeight := by
      rw [Divisor2.degree_add3, Divisor2.degree_zsmul]
    have h1 := Int.self_le_toNat (2 * (genus2 L N.1 : ℤ) - negCountDiv.indexWeight)
    have h2 : ((2 * (genus2 L N.1 : ℤ) - negCountDiv.indexWeight).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, size2 (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.positiveOrderInf N := by
    intro b
    have hu := (hLift64.exists_local_uniformizer_pow_factorization N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : size2 (b.1 t) = (π b).order3 tElem * b.positiveOrderInf N := hlg b tElem
    rw [neg_log_mul (hPhiPos b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      neg_log_pow, dim_max_one_eq_min hpos, e1, hDimEq b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hDivEq, hPinf]
    rcases le_total 0 ((π b).order3 tElem) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := hSaturated9.finiteDim L N.1 D
  obtain ⟨S, hSpan⟩ := (Submodule.fg_iff_finiteDimensional (riemannRochSpace2 L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (hPhiPos b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (hLift64.exists_local_uniformizer_pow_factorization N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have haMem : a ∈ riemannRochSpace2 L D := hSpan ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have hBound := ((hSaturated9.spaceMono L N.1 D a).1 haMem (π b)).resolve_left hz
      have hbPos : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (dim_le_dim_iff_of_pos hT hbPos).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBound) hu.le
  · have hnb := hSaturated9.weightSpec2 L N.1 D (π b) hDegLarge
    have hle : riemannRochSpace2 L (D - Finsupp.single (π b) 1) ≤ riemannRochSpace2 L D := riemann_roch_space_mono hSaturated9.spaceMono fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ riemannRochSpace2 L D ≤ riemannRochSpace2 L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, hfMem, hfNotMem⟩ := SetLike.not_le_iff_exists.1 hnot
    have hfSpan : f ∈ Submodule.span L (S : Set N.1) := hSpan ▸ hfMem
    rw [hSaturated9.spaceMono] at hfMem hfNotMem
    push Not at hfNotMem
    obtain ⟨Q, hQ⟩ := hfNotMem
    have hQP : Q = π b := by
      by_contra hNonzero
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : Divisor2 L N.1) Q = D Q := by
        simp [Ne.symm hNonzero]
      rw [e]
      exact hfMem Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : Divisor2 L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold Place5.OrderAtLeast3 at hQ
    push Not at hQ
    obtain ⟨hNotZero, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).order3 f := (hfMem (π b)).resolve_left hNotZero
    have hOrdEq : (π b).order3 f = -(D (π b)) := by omega
    have hbfPos : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hNotZero (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      eq_of_dim_eq_of_pos hbfPos hT (by rw [hlg b f, hD b, hOrdEq]; push_cast; ring)
    rw [← hbf]
    exact valuation_le_sup_of_mem_span2 N b.1 hbc S hfSpan

end height_growth_facts

theorem height_growth_facts : HeightGrowthReduction := by
  intro point_bound_inputs L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := height_growth_facts.dim_max_one_finite_steps_and_moment point_bound_inputs h
  exact ⟨h1, h2, fun φ hφ hS => height_growth_facts.eventually_exists_finset_sup_eq_mul_pow point_bound_inputs h φ hφ hS⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
