/- Reading edition
Shows the canonical shift function on scaled points has finite degree steps and computes
its mean, using that the truncated logarithmic size of the transcendental parameter
averages to minus one.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset IntermediateField
open scoped NNReal Classical

namespace CanonMean

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem firstMoment_min_log_eq (hC : FunctionFieldInputs) (hA : NormMeanDegreeAxioms) (t : Ω) (hb : FunctionFieldBase L t) :
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => min 0 (size2 (b.1 t))) ∧ mean2 (fun b : NormalizedPlace L t => min 0 (size2 (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : FiniteIntermediateField L t, B.1 = ⊥ := ⟨FiniteIntermediateField.baseField9, rfl⟩
  obtain ⟨elem, π, -, -, hSpecLeft, hPiSpec7, -⟩ := hM.slot_optional_label_card_le B
  have hTMemB : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, hTMemB⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have hT0Ne : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.finiteSupport2 L B.1 t₀ hT0Ne
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : Place5 L B.1 => ((min 0 (P.order3 t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : Place5 L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.order3 t₀) : ℤ) : ℝ) := fun P => rfl
  have hDimFunEq : (fun b : NormalizedPlace L t => min 0 (size2 (b.1 t))) = fun b => ψ (π b) * b.positiveOrderInf B := by
    funext b
    have hu := ((hM.exists_local_uniformizer_pow_factorization B b).1)
    rw [hψ, show size2 (b.1 t) = _ from hSpecLeft b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [hDimFunEq]
  refine ⟨(hPiSpec7 ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(hPiSpec7 ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.poleDegree L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have hAdjoinMap : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [hAdjoinMap]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have hFinrankOne : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have hDegOne : (principalDivisor L t₀).poleDegree = 1 := by rw [hpd]; exact_mod_cast hFinrankOne
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (principalDivisor L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, principal_divisor_apply2 hC.finiteSupport2 hT0Ne] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold Divisor2.poleDegree at hDegOne
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at hDegOne
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(principalDivisor L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, principal_divisor_apply2 hC.finiteSupport2 hT0Ne]
    push_cast
    rcases le_total 0 (P.order3 t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(principalDivisor L t₀ P)) = 1 := hDegOne
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end CanonMean

theorem canon_mean_value_holds : CanonMeanGoal := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨slotData, π, -, -, -, hPiSpec7, hLabelCard⟩ := hM.slot_optional_label_card_le N
  have htMem : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, htMem⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.valMul2 L N.1 ⟨t, htMem⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, htMem⟩, D, hD⟩
  let ψ : Place5 L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have hFunEq : heightCorrection N = fun b => ψ (π b) * b.positiveOrderInf N := by
    funext b
    show heightCorrection N b = ((X.K (π b) : ℤ) : ℝ) * b.positiveOrderInf N
    rw [hLabelCard X rfl b]; rfl
  have hs : IsAdmissiblePlaceFunction (heightCorrection N) := by rw [hFunEq]; exact (hPiSpec7 ψ).1
  obtain ⟨hps, hRest⟩ := CanonMean.firstMoment_min_log_eq hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : NormalizedPlace L t => 1 - b.positiveOrderInf N) =
      heightCorrection N - (2 : ℝ) • fun b : NormalizedPlace L t => min 0 (size2 (b.1 t)) := by
    funext b; simp only [heightCorrection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : IsAdmissiblePlaceFunction ((2 : ℝ) • fun b : NormalizedPlace L t => min 0 (size2 (b.1 t))) :=
    IsAdmissiblePlaceFunction.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold FiniteIntermediateField.degreeDefect
  rw [h1, hM.linear2.sub2 hM.both hs h2s, hM.linear2.smul 2 _ hps, hRest]
  ring

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
