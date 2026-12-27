import Mathlib

open Set MeasureTheory

namespace UniversalCert

/-- A corner form of the face condition: on the lower face `i` every admissible
velocity exceeds the slope of the lower bound by a margin, and dually above. -/
structure StrictTube {n : ℕ} (T : ℝ) (F : ℝ → (Fin n → ℝ) → Set (Fin n → ℝ))
    (lo hi lo' hi' : ℝ → Fin n → ℝ) (μ : ℝ) : Prop where
  margin_pos : 0 < μ
  lo_deriv : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => lo s i) (lo' t i) (Ici t) t
  hi_deriv : ∀ t ∈ Ico 0 T, ∀ i, HasDerivWithinAt (fun s => hi s i) (hi' t i) (Ici t) t
  lower_face : ∀ t ∈ Ico 0 T, ∀ i, ∀ x ∈ Icc (lo t) (hi t), x i = lo t i →
    ∀ v ∈ F t x, lo' t i + μ ≤ v i
  upper_face : ∀ t ∈ Ico 0 T, ∀ i, ∀ x ∈ Icc (lo t) (hi t), x i = hi t i →
    ∀ v ∈ F t x, v i + μ ≤ hi' t i

/-- Theorem 1, enclosure. `f` is continuous in the state, uniformly over modes. -/
theorem tube_encloses {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] {T μ : ℝ}
    (f : (Fin n → ℝ) → M → Fin n → ℝ) (hf : Continuous fun p : (Fin n → ℝ) × M => f p.1 p.2)
    (lo hi lo' hi' : ℝ → Fin n → ℝ)
    (hlo : ContinuousOn lo (Icc 0 T)) (hhi : ContinuousOn hi (Icc 0 T))
    (tube : StrictTube T (fun _ x => range (f x)) lo hi lo' hi' μ)
    (hlo' : ContinuousOn lo' (Icc 0 T)) (hhi' : ContinuousOn hi' (Icc 0 T))
    (x : ℝ → Fin n → ℝ) (mode : ℝ → M)
    (hint : ∀ i, IntervalIntegrable (fun s => f (x s) (mode s) i) volume 0 T)
    (hx : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in (0 : ℝ)..t, f (x s) (mode s) i)
    (h0 : x 0 ∈ Icc (lo 0) (hi 0)) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc (lo t) (hi t) := by
  sorry

/-- Theorem 1, corner reduction with one-sided slope allowances. -/
theorem corner_lower_bound {m : ℕ} (g : (Fin m → ℝ) → ℝ) (a b c d : Fin m → ℝ)
    (hg : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x) (hd : ∀ j, 0 ≤ d j)
    (hcorner : ∀ j, (c j = a j ∧ ∀ x ∈ Icc a b, -(d j) ≤ fderiv ℝ g x (Pi.single j 1)) ∨
                    (c j = b j ∧ ∀ x ∈ Icc a b, fderiv ℝ g x (Pi.single j 1) ≤ d j)) :
    ∀ x ∈ Icc a b, g c - ∑ j, d j * (b j - a j) ≤ g x := by
  sorry

/-- Theorem 2, covering: disjoint cells of full volume leave no gap. -/
theorem cells_cover {k : ℕ} {ι : Type*} [Fintype ι] (a b : Fin k → ℝ) (hab : ∀ j, a j < b j)
    (p q : ι → Fin k → ℝ) (hpq : ∀ i j, p i j < q i j)
    (hsub : ∀ i, Icc (p i) (q i) ⊆ Icc a b)
    (hdis : Pairwise fun i i' => ∃ j, q i j ≤ p i' j ∨ q i' j ≤ p i j)
    (hvol : ∑ i, ∏ j, (q i j - p i j) = ∏ j, (b j - a j)) :
    Icc a b = ⋃ i, Icc (p i) (q i) := by
  sorry

/-- Theorem 2, threshold: opposite labels force a sign change in the bracket. -/
theorem threshold_in_bracket {θs θu : ℝ} (safe : ℝ → Prop) (hs : safe θs) (hu : ¬ safe θu) :
    ∃ θ ∈ uIcc θs θu, ∀ ε > 0, (∃ θ₁, |θ₁ - θ| < ε ∧ safe θ₁) ∧ ∃ θ₂, |θ₂ - θ| < ε ∧ ¬ safe θ₂ := by
  sorry

/-- Theorem 3, ceiling over all measurable controls. Smoothness of `u` is never used. -/
theorem dual_ceiling {n m : ℕ} {T : ℝ} (hT : 0 ≤ T) (X : Set (Fin n → ℝ)) (U : Set (Fin m → ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (r : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → (Fin n → ℝ) → ℝ) (Vt : ℝ → (Fin n → ℝ) → ℝ)
    (Vx : ℝ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hAC : ∀ t ∈ Icc 0 T, V t (x t) = V 0 (x 0) +
      ∫ s in (0 : ℝ)..t, (Vt s (x s) + Vx s (x s) (F (x s) (u s))))
    (hVint : IntervalIntegrable (fun s => Vt s (x s) + Vx s (x s) (F (x s) (u s))) volume 0 T)
    (hrint : IntervalIntegrable (fun s => r (x s) (u s)) volume 0 T)
    (hxX : ∀ t ∈ Icc 0 T, x t ∈ X) (huU : ∀ t ∈ Icc 0 T, u t ∈ U)
    (hHJ : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ z ∈ X, ∀ w ∈ U,
      r z w + Vt s z + Vx s z (F z w) ≤ 0)
    (hend : ∀ z ∈ X, φ z ≤ V T z) :
    (∫ s in (0 : ℝ)..T, r (x s) (u s)) + φ (x T) ≤ V 0 (x 0) := by
  sorry

/-- Obstruction: for the rotation field every interval tube widens like `exp`. -/
theorem rotation_width {T : ℝ} (lx hx ly hy lx' hx' ly' hy' : ℝ → ℝ)
    (dlx : ∀ t ∈ Icc 0 T, HasDerivAt lx (lx' t) t) (dhx : ∀ t ∈ Icc 0 T, HasDerivAt hx (hx' t) t)
    (dly : ∀ t ∈ Icc 0 T, HasDerivAt ly (ly' t) t) (dhy : ∀ t ∈ Icc 0 T, HasDerivAt hy (hy' t) t)
    (f1 : ∀ t ∈ Icc 0 T, lx' t ≤ ly t) (f2 : ∀ t ∈ Icc 0 T, hy t ≤ hx' t)
    (f3 : ∀ t ∈ Icc 0 T, ly' t ≤ -hx t) (f4 : ∀ t ∈ Icc 0 T, -lx t ≤ hy' t) :
    ∀ t ∈ Icc 0 T, ((hx 0 - lx 0) + (hy 0 - ly 0)) * Real.exp t ≤ (hx t - lx t) + (hy t - ly t) := by
  sorry

end UniversalCert
