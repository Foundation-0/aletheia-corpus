/- Reading edition
Shows that interpolation-tree box estimates, together with one further unnamed input,
imply an off-diagonal height bound. The proof unpacks the algebraic, monomial and tropical
components of the box estimates.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem offdiag_height_bound_of_box_estimates : ThresholdDefinabilityStep := by
  intro hStruct ce K _ A
  have al := hStruct.alg K A
  have hMon := hStruct.mon K A
  have tr := hStruct.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      IsRatioOfValuationSuprema A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    hMon.pow _ w (hMon.inf _ _ fun l => hMon.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, hRhoInv, hHeightExists, hMul, hStep, hKeyAux, hMemPow, hSecondBound⟩ => ?_⟩
  have sub (f g) (hf : IsLogRatioDefinable A f) (hg : IsLogRatioDefinable A g) : IsLogRatioDefinable A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : IsLogRatioDefinable A f) : IsLogRatioDefinable A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : IsLogRatioDefinable A fun τ => logSupDividedDifferenceDet τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (hMon.sup _ _ fun q => hMon.sup _ _ fun σ => hMon.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (hRhoInv _ _)) (al.atom _ (hRhoInv _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : IsLogRatioDefinable A fun τ => (z.map τ.φ).localBranchBound τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (hSecondBound ν)
      fun w j => h1 _ _ w _ _ m1 hHeightExists j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (hMon.atom _ (al.atom _ (hSecondBound ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : IsLogRatioDefinable A fun τ => (z.map τ.φ).cappedLocalBound τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (hStruct.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (hKeyAux i j)) (h1 _ _ _ _ _ m1 hMul)).1))
    (tr.log _ (hStruct.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (hMemPow i j)) (h1 _ _ _ _ _ m1 hStep)).1)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
