/- Reading edition
Uses the open intersection input and the genus bound to derive a finiteness consequence
for a frame and place, after casting the hypothesis that the genus is at least two.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem open_intersection_finiteness : EventualSpanStep := by
  intro cl hK hClassAux k F _ _ _ _ X b i hg
  have hTwoLe : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.finiteDim k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let basisR := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (basisR m : F))
  have hM0FinDim : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hTmulMem : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range basisR) := by
      rw [basisR.span_eq]
      exact Submodule.mem_top
    have hMapMem := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at hMapMem
    exact Submodule.span_le_restrictScalars k F _ hMapMem
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ jetFiltration X.D i with hW
  have hWSubM0 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine box_induction_on (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (hTmulMem q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 hWSubM0
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have hNSubW : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨smul_mem_box_of_mul_mem (fun g _ => Submodule.mem_top) hx.1, smul_mem_vanishing_set f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui hq5 hFormula2 hQPos3 hsum using fun j => hClassAux k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (hNSubW _ (bN j).2).1
  let absSum : Divisor2 k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (principalDivisor k (u x.1 x.2))
  have hAbsLe : ∀ (x : Σ j, Fin (r j)) Q, |principalDivisor k (u x.1 x.2) Q| ≤ absSum Q := by
    intro x Q
    have hQ : absSum Q = ∑ y : (Σ j, Fin (r j)), |principalDivisor k (u y.1 y.2) Q| := by
      simp only [absSum, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |principalDivisor k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have huMem11 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ riemannRochSpace2 k absSum := by
    intro x
    rw [cl.spaceMono]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.upperTail_zero2 _
    · refine Or.inr ?_
      have h1 := hAbsLe x Q
      rw [principal_divisor_apply2 cl.finiteSupport2 h0] at h1
      linarith [neg_abs_le (Q.order3 (u x.1 x.2))]
  refine ⟨max 0 (absSum.indexWeight + genus2 k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have hEnvGenusLe : absSum.indexWeight + genus2 k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, hEta⟩ := ((hK k F X).2 (a • X.K - absSum)).2.2.2.1 (by
    rw [degree_sub, degree_zsmul2, cl.degreeAdd k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ genus2 k F - 2)])
  have hBasisMem : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (jetTensorSpace X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ jetTensorSpace X a b i := by
      refine ⟨?_, smul_mem_vanishing_set η (hNSubW _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine tmul_mem_box ?_ (hQPos3 j l)
      have := ((hK k F X).2 (a • X.K - absSum)).2.1 absSum η hη (u j l) (huMem11 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (jetTensorSpace X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ hEta, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have hbMap := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at hbMap
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hBasisMem j) hbMap

end ArithmeticCore.ValuedFunctionFields.riemannRoch
