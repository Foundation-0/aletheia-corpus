/- Reading edition
Shows that over an infinite field a property failing only finitely often holds along an
injective sequence, then assembles a further statement from the listed inputs.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem exists_injective_seq_of_cofinite {L : Type} [Infinite L] {p : L → Prop} (h : {c | ¬p c}.Finite) :
    ∃ c : ℕ → L, Function.Injective c ∧ ∀ n, p (c n) :=
  ⟨fun n => h.infinite_compl.natEmbedding _ n, fun _ _ e => (h.infinite_compl.natEmbedding _).injective (Subtype.ext e),
    fun n => not_not.mp (h.infinite_compl.natEmbedding _ n).2⟩

set_option maxHeartbeats 800000 in
theorem independent_specialization : WittWeightReduction := by
  intro ⟨hC, hA⟩ hKernelSpec hEAux hArithmetic hLocal hFiniteFibre hExistence L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy N u hP hm
  have := hx.closed
  have := ht.baseClosed
  obtain ⟨E, l, hL⟩ := hLocal L Ω K t x ht hx B hB F y hy
  have hfin := hFiniteFibre L Ω K t x ht hx B hB F y hy E l hL N u hP hm
  have hD := hExistence L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨-, hmul, hArithSpec⟩ := hArithmetic Ω F
  set A := finsetDivisor K ({1, u} : Finset F) with hA'
  have dA : IsPrincipalDifference L Ω F A := towerSubmodules_valClosure (hasNonzero_pair_one u)
  have hEA : E A = divisorOfFinset Ω {1, u} := (hL.cl _ (hasNonzero_pair_one u)).1
  obtain ⟨c, ci, hc⟩ := exists_injective_seq_of_cofinite hfin
  choose Z h1 h2 h3 using hc
  have hWitness : ∀ n n', n ≠ n' → ∀ P ∈ Z n', P.OrderAtLeast3 1 (u - mapConstant Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n))) :=
    fun n n' _ P hP => by
      have : u - mapConstant Ω (c n) - algebraMap Ω F (algebraMap L Ω (c n' - c n)) = u - mapConstant Ω (c n') := by
        simp only [mapConstant, map_sub]; ring
      rw [this]; exact Or.inr (h2 n' P hP).1.ge
  have hDiffNe : ∀ n n', n ≠ n' → algebraMap L Ω (c n' - c n) ≠ 0 := fun n n' h =>
    (map_ne_zero _).mpr (sub_ne_zero.mpr fun e => h (ci e).symm)
  have hdis : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint Z := fun s n _ n' _ h => by
    refine Finset.disjoint_left.mpr fun P p1 p2 => hDiffNe n n' h (P.eq_zero_of_const_upperTail_one hC.valZero ?_)
    have := P.bounded_sub8 hC.existence3 hC.dualSpan (Or.inr (h2 n P p1).1.ge) (hWitness n n' h P p2)
    rwa [sub_sub_cancel] at this
  have hcard : ∀ s : Finset ℕ, ((s.biUnion Z).card : ℤ) = s.card * (divisorOfFinset Ω ({1, u} : Finset F)).indexWeight := fun s => by
    rw [Finset.card_biUnion (hdis s)]
    push_cast
    rw [Finset.sum_congr rfl fun n _ => (h1 n).card hC]; simp
  have hδ := (hArithSpec u hm).2
  have hDegN := hL.deg N hP.1
  have hg : 2 * (genus2 Ω F : ℤ) ≤ (E N).indexWeight := by have := hP.2; rw [hDegN] at this; exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, k = (E N).indexWeight.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨evalMap, v1, v2, -, hEvalSpec⟩ := hEAux Ω F (E N) ((Finset.range k).biUnion Z)
  have hSizeN := hL.size N hP.1
  refine ⟨avgLogCovolume (weightedSupNorm2 fun P : (Finset.range k).biUnion Z => l N P) ((riemannRochSpace2 Ω (E N)).map evalMap), fun j ν U hI hr => ?_⟩
  obtain ⟨e1, e2⟩ := hL.nat_cast_smul hP.1 dA j
  rw [hEA] at e1
  have hAddDeg := hP.1.add (dA.nat_cast_smul j)
  have hd' : (E (N + (j : ℚ) • A)).indexWeight = (E N).indexWeight + j * (divisorOfFinset Ω ({1, u} : Finset F)).indexWeight := by
    rw [e1, Divisor2.degree_add3, indexWeight_nsmul]
  have hP' : IsHighDegreeRepresentable L t y B (N + (j : ℚ) • A) := ⟨hAddDeg, by
    rw [hL.deg _ hAddDeg, hd']
    have : 0 ≤ j * (divisorOfFinset Ω ({1, u} : Finset F)).indexWeight := by positivity
    exact_mod_cast by omega⟩
  obtain ⟨d1, d2⟩ := hD _ hP'
  obtain ⟨d3, hUSpec⟩ := d2 ν U hI
  have := hC.finiteDim Ω F (E (N + (j : ℚ) • A))
  have hUEq : U = riemannRochSpace2 Ω (E (N + (j : ℚ) • A)) := Submodule.eq_of_le_of_finrank_eq d3 (by exact_mod_cast hr.trans d1.symm)
  have hValBound : ∀ n, ∀ P ∈ Z n, ∀ b, ∀ a ∈ U, b.1 (P.val (a * P.uniformizer5 ^ E N P)) ≤ l N P b * ν b a := fun n P hP b a ha => by
    have := hUSpec b a ha P
    rwa [e1, e2, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hP).2.1, smul_zero, add_zero, Pi.mul_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, (h2 n P hP).2.2 b, one_pow, mul_one] at this
  obtain ⟨s, hs⟩ : ∃ s, s = Finset.Ico k (k + j) := ⟨_, rfl⟩
  have sc : s.card = j := by simp [hs]
  obtain ⟨ev, hWidthBound, hDistBound, hCardImp, -⟩ := hEAux Ω F (E (N + (j : ℚ) • A)) (s.biUnion Z)
  have hCardApp := hCardImp (by rw [hcard, sc, hd']; omega)
  rw [← hUEq] at hWidthBound hDistBound hCardApp
  obtain ⟨g1, g2⟩ := hKernelSpec L Ω t ht (s.biUnion Z) (fun P => l N P) fun P => hSizeN P
  have hMainApp := volume_le_kernel_add_image hA ht ev hI.1 (by rw [hCardApp]; exact g1) fun b v hWitness =>
      (weighted_sup_le_iff fun P : s.biUnion Z => hSizeN P.1).mpr fun P => by
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.mp P.2
    rw [hWidthBound v hWitness, e1, Finsupp.add_apply, Finsupp.smul_apply, (h2 n P hn).2.1, smul_zero, add_zero]
    exact hValBound n P hn b v hWitness
  rw [hCardApp, g2, Finset.sum_coe_sort (s.biUnion Z) (fun P => mean2 fun b => size2 (l N P b)),
    Finset.sum_biUnion (hdis s), ← Finset.sum_neg_distrib] at hMainApp
  have hSumLe := Finset.sum_le_sum (s := s) fun n _ => h3 n
  rw [Finset.sum_const, sc, nsmul_eq_mul] at hSumLe
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ n ∈ s, (u - mapConstant Ω (c n)) := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun n _ => (h1 n).1
  have hKerEq : U ⊓ LinearMap.ker ev = riemannRochSpace2 Ω (E N - principalDivisor Ω p) := by
    rw [hDistBound, e1, hp, divisor_prod hC s fun n _ => (h1 n).1, Finset.sum_biUnion (hdis s),
      ← Finset.sum_congr rfl fun n _ => (h1 n).2.2, Finset.sum_add_distrib, Finset.sum_const, sc]
    congr 1; abel
  have hq : ∀ φ, φ ∈ riemannRochSpace2 Ω (E N - principalDivisor Ω p) ↔ p⁻¹ * φ ∈ riemannRochSpace2 Ω (E N) := fun φ => by
    rw [← hmul p (E N) p0, mul_inv_cancel_left₀ p0]
  have em : (U ⊓ LinearMap.ker ev).map (evalMap ∘ₗ LinearMap.mulLeft Ω p⁻¹) = (riemannRochSpace2 Ω (E N)).map evalMap := by
    rw [Submodule.map_comp, hKerEq]
    congr 1
    ext ψ
    exact ⟨fun ⟨φ, h, e⟩ => e ▸ (hq φ).mp h, fun h => ⟨p * ψ, (hmul p _ p0 ψ).mpr h, inv_mul_cancel_left₀ p0 ψ⟩⟩
  have hFinalApp := volume_le_image_of_injective hA ht (ν' := weightedSupNorm2 fun P : (Finset.range k).biUnion Z => l N P)
    (evalMap ∘ₗ LinearMap.mulLeft Ω p⁻¹) (admissible_mono7 hA ht hI.1 (inf_le_left (b := LinearMap.ker ev)))
    (admissible_mono7 hA ht (hKernelSpec L Ω t ht _ _ fun P : (Finset.range k).biUnion Z => hSizeN P.1).1 le_top) (fun b v hv' => ?_) fun v hv' h0 => ?_
  · rw [em] at hFinalApp; linarith
  · have m := (hq v).mp (hKerEq ▸ hv')
    refine (weighted_sup_le_iff fun P : (Finset.range k).biUnion Z => hSizeN P.1).mpr fun P => ?_
    obtain ⟨n', hn', hn⟩ := Finset.mem_biUnion.mp P.2
    have hpP : P.1.OrderAtLeast3 0 p ∧ b.1 (P.1.val p) = 1 := by
      rw [hp]
      refine Finset.prod_induction _ (fun z => P.1.OrderAtLeast3 0 z ∧ b.1 (P.1.val z) = 1) (fun a a' q q' =>
        ⟨by simpa using P.1.bounded_mul67 hC.existence3 q.1 q'.1, by
          rw [P.1.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul q.1 q'.1, map_mul, q.2, q'.2, one_mul]⟩)
        ⟨Or.inr (P.1.order_one13 hC.existence3).ge, ?_⟩ fun n hns => ?_
      · rw [← map_one (algebraMap Ω F), P.1.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, map_one]
      · have nn : n ≠ n' := by
          have := Finset.mem_range.mp hn'
          have := (Finset.mem_Ico.mp (hs ▸ hns)).1
          omega
        have q := hWitness n n' nn P hn
        refine ⟨?_, ?_⟩
        · have := hC.dualSpan Ω F P.1 0 _ _ (P.1.bounded_mono232 zero_le_one q)
            (P.1.ordGe_zero_algebraMap hC.valZero (algebraMap L Ω (c n' - c n)))
          rwa [sub_add_cancel] at this
        · rw [P.1.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul q]
          exact b.2.1 _ (sub_ne_zero.mpr fun e => nn (ci e).symm)
    have := hValBound n' P hn b v hv'.1
    rw [← mul_inv_cancel_left₀ p0 v, mul_assoc, P.1.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hpP.1
      (order_nonneg_of_mem hC m P), map_mul, hpP.2, one_mul, mul_inv_cancel_left₀ p0] at this
    rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, v1 _ m]
  · have m : p⁻¹ * v ∈ riemannRochSpace2 Ω (E N) ⊓ LinearMap.ker evalMap := ⟨(hq v).mp (hKerEq ▸ hv'), h0⟩
    rw [v2, hC.weightGluing Ω F _ (by
      rw [hEvalSpec, hcard, Finset.card_range]
      have : (E N).indexWeight < k := by omega
      nlinarith)] at m
    exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero p0)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
