/- Reading edition
Combines polynomial root properties, local frame cycles and invariant label extension with
monodromy hypotheses to establish the separation criterion for split columns.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.S.StripMonodromyCycleIndicator
import P.GeometricBounds.C.ColumnStripRootTracking
import P.GeometricBounds.P.PuncturedDiskComponentSeparation
import P.GeometricBounds.U.UniformFrameLipschitzEstimate

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open _root_.ArithmeticCore.MilnorWood2.Order Monodromy Complex

theorem separated_columns_of_frame_data : CutOutDegreeStep := by
  intro monodromy_package_assembled hCells hCellsAtInfinity hInfinityStep hInfinityComparison hInfinityAux emptyLocusGens k d Q u L a β t b hu hEstimate ht
    hframe hZeros
  have hk : 0 < k := Q.pos
  have hBetaReMem : (β t).re ∈ Ioo (a t) (a (t + 1)) := hEstimate.2.1 t ht
  have hNoRoot : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (monicPolyOfCoeffs (u 0).2).eval T ≠ 0 := by
    intro T hT hMemT15
    by_contra hNotBoth2
    have hNotSepOrRoot : ¬((u 0).F T).Separable ∨ (monicPolyOfCoeffs (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => hNotBoth2 ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := hEstimate.2.2 T hNotSepOrRoot
    have h1 := hEstimate.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := hEstimate.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact hMemT15 (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := hEstimate.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with hRhoZeroDef
  have hRhoPos : 0 < ρ₀ := lt_min (by linarith [hBetaReMem.1]) (by linarith [hBetaReMem.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (monicPolyOfCoeffs (u 0).2).eval T ≠ 0 := by
    intro T hT hMemT15
    refine hNoRoot T ?_ hMemT15
    have hReBound : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at hReBound
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with hODef
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    FrameLipschitzEstimate.exists_uniform_frame_lipschitz_bound hCellsAtInfinity emptyLocusGens u (β t) b hk hu hframe ρ₀ hRhoPos hiso O hO hBetaReMem
  set h' : ℝ := (β t).im + 1 with hPrimeDef2
  have hh' : (β t).im < h' := by linarith
  have hroots := ColumnStripRootTracking.eventually_strip_roots_eq_col_fiber hCells Q u L a β t hu hEstimate h' hh'
  have hA : a t ≤ a (t + 1) := hEstimate.1.monotone (Nat.le_succ t)
  have hadm : IsSeparableRectangle (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(hNoRoot _ ⟨le_rfl, hA⟩ ?_).1, (hNoRoot _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (hNoRoot _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [hBetaReMem.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [hBetaReMem.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have hEventually := hu.eventually (hInfinityStep k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have hSelf := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).separableRootLocus univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (hSelf.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine PuncturedDiskComponentSeparation.eventually_component_sep_of_cycle_sep hCellsAtInfinity hInfinityComparison Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    hBetaReMem (fun T hT hMemT15 => (hNoRoot T hT hMemT15).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have hSimplex3 : ∀ y', IsSeparableAt (u 0) x y' := fun y' => (hNoRoot ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, hLineSpec⟩ := Q.S.line (u 0) x y hSimplex3
  have hTendsto : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have hEventuallyAll : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', IsSeparableAt (u s) x y' := hTendsto.eventually hLineSpec
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have hMemUniv : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).separableRootLocus univ := by
    intro i
    have hi := (Q.S.line (u 0) x y hSimplex3).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, hSimplex3 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (hSelf.1 _ (hMemUniv i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have hFrequently : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (hZeros.and_eventually (hbound.and (hroots.and (hEventually.and hEventuallyAll)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, hColSpec⟩, hAtSpec, hat, ⟨hMatSpec, hM⟩, hreg⟩
    rw [← hw] at hAtSpec hMatSpec hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := StripCycleIndicator.exists_strip_cycle_indicator monodromy_package_assembled hInfinityAux Q w L a col t h' hEstimate.1 hcol hColSpec
      (hat w col hw hcol) hMatSpec j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.separableRootLocus (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have hEqJ := he₂ x hx hreg y j
    have hEqJPrime := he₂ x hx hreg y j'
    rw [hM] at hEqJ hEqJPrime
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at hEqJ
    simp only [hnot, ite_false] at hEqJPrime
    have := hAtSpec e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [hEqJ, hEqJPrime] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto hFrequently hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end ArithmeticCore.MilnorWood2.RootMonodromy
