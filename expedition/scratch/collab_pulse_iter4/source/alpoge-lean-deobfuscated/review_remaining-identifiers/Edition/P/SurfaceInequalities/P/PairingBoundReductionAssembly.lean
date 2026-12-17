/- Reading edition
Combines the Nullstellensatz witness and section divisor reductions to prove the pairing
bound reduction for weighted generator systems over an extension.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem pairing_bound_reduction_proof : pairingBoundReduction := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have hBResult := k.hMoment3 hb
  have := hb.infinite_base
  obtain ⟨⟨hHeight0, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨hU0, g1⟩, -⟩ := hh n d hd
  have hSaturated := hI.saturated_of_lift_base F _ rfl ι s s0
  obtain ⟨Z₁, hZ1Finite, h1⟩ := hSaturated.final_consequence _ _ u0
  obtain ⟨Z₂, hZ2Finite, h2⟩ := hSaturated.final_consequence _ _ hHeight0
  obtain ⟨Z₃, hZ3Finite, h3⟩ := hSaturated.final_consequence _ _ hU0
  obtain ⟨hFirst12, hZ4Finite, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ hFirst12, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ hFirst12, by simp [hZ1Finite, hZ2Finite, hZ3Finite, hZ4Finite], fun l hl => ⟨l, hl, trivial⟩⟩
  have hLast := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, mapConstant Ω (l i) * s i = σ at hLast
  obtain ⟨hPart0, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, hPart3⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := hSaturated.fibre
  choose ψ hψ hPsiEq11 hPsiBound11 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : Place5 Ω F, {n | ∃ i, s i ≠ 0 ∧ y.order3 (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.order3 (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have hLowLe2 : ∀ (y : Place5 Ω F) i, y.OrderAtLeast3 (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : Place5 Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.saturated_of_lift_base.finiteSupport2 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.order3 (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (principalDivisor Ω σ + poleDivisor Ω s) y := fun y => by
    have : y.OrderAtLeast3 (low s y) σ := hσ ▸ y.bounded_sum27 k.saturated_of_lift_base.dualSpan _ _ _ fun i _ => by
      simpa using y.bounded_mul67 k.saturated_of_lift_base.existence3 (y.ordGe_zero_algebraMap k.saturated_of_lift_base.valZero _) (hLowLe2 y i)
    rw [Finsupp.add_apply, principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 hPart0, poleDivisor, Divisor2.assemble_apply _ fin]
    linarith [(y.upperTail_iff_of_ne_zero hPart0).1 this]
  have dg : ((poleDivisor Ω s).indexWeight : ℝ) = (principalDivisor Ω σ + poleDivisor Ω s).sum fun _ c => (c : ℝ) := by
    have : (principalDivisor Ω σ + poleDivisor Ω s).indexWeight = (poleDivisor Ω s).indexWeight := by rw [Divisor2.degree_add3, k.saturated_of_lift_base.gluingBound Ω F σ hPart0, zero_add]
    rw [← this, Divisor2.indexWeight, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := principalDivisor Ω σ + poleDivisor Ω s with hA
  have hTermProp : ∀ y ∈ A.support, IsAdmissiblePlaceFunction ((A y : ℝ) • ψ y) := fun y _ =>
    hBResult.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := hBResult.linear2.sum2 hBResult.both A.support _ hTermProp
  have le := hBResult.linear2.mono hBResult.both s1 hz fun b => by
    obtain ⟨μ, hMuMem, hMuSum⟩ := hLast b
    rw [weightedDivisorSum, ← hs, ← hA, Finsupp.sum] at hMuSum
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hPsiBound11 y b μ hMuMem) (by exact_mod_cast pos y)).trans hMuSum
  rw [s2, Finset.sum_congr rfl fun y _ => hBResult.linear2.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * mean2 (ψ y) = 3 * A.sum (fun y c => c * negativeFirstMoment L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * negativeFirstMoment L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * negativeFirstMoment L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * hPsiEq11 y
  rw [u1, Divisor2.degree_zsmul] at p1
  rw [l1, Divisor2.degree_zsmul] at p2
  rw [g1, Divisor2.degree_zsmul] at hPart3
  rw [dg] at p0
  push_cast at p1 p2 hPart3
  simp only [generatorDefectDivisor, c1_2, hCompatR2, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - hPart3

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
