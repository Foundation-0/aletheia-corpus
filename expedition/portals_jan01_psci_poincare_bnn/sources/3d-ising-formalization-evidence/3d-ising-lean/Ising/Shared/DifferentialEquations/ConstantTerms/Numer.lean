import Ising.Shared.DifferentialEquations.ConstantTerms.Derivatives

/-!
# Numerators of the derivatives of a rational element of `K[v^{±1}]⟦x⟧`

Let `Q G = A` in `E = K[v^{±1}]⟦x⟧` with `A`, `Q` supported in the box `ctBox d₀ B₀`.  Then
`Q^{e + 1} θ_y^b ∂_v^β G`, `e = b + |β|`, is supported in the box
`ctBox ((e + 1) d₀) ((e + 1) (B₀ + 1))` (`ctBox_numerator`): each derivation raises the power of
the denominator by one and the numerator stays in a box of linearly growing size
(`ctBox_deriv_step`, from the Leibniz rule
`Q^{e+2} D X = Q D(Q^{e+1} X) - (e + 1) D(Q) Q^{e+1} X`).
-/

noncomputable section

namespace Ising3D

variable {K ι σ : Type*} [CommRing K] [Fintype ι]

/-- `∂/∂v_i` enlarges the box by one in the `v`-directions. -/
theorem ctDv_mem_ctBox [DecidableEq ι] {d B : ℕ} {F : ctSeries K ι σ} (hF : F ∈ ctBox d B)
    (i : ι) : ctDv i F ∈ ctBox d (B + 1) := by
  intro s m h
  rw [ctDv_apply, ctCoeff_ctDopE] at h
  have h1 : ctCoeff F s (m + ctShift (Pi.single i 1)) ≠ 0 := fun h0 ↦ h (by rw [h0, mul_zero])
  obtain ⟨hs, hm⟩ := hF s _ h1
  refine ⟨hs, fun j ↦ ?_⟩
  have h2 := hm j
  have h3 : ctShift (Pi.single i 1 : ι → ℕ) j = 0 ∨ ctShift (Pi.single i 1 : ι → ℕ) j = 1 := by
    by_cases hj : j = i
    · subst hj
      right
      simp [ctShift]
    · left
      simp [ctShift, hj]
  rw [Pi.add_apply, abs_le] at h2
  rw [abs_le]
  push_cast
  omega

omit [Fintype ι] in
/-- The Euler derivation `θ_y` preserves boxes. -/
theorem ctTheta_mem_ctBox {d B : ℕ} {F : ctSeries K ι σ} (hF : F ∈ ctBox d B) (y : σ) :
    ctTheta y F ∈ ctBox d B := by
  intro s m h
  rw [ctCoeff_ctTheta] at h
  exact hF s m fun h0 ↦ h (by rw [h0, mul_zero])

omit [Fintype ι] in
/-- **One derivation step.** If `Q^{e+1} X` lies in the box of size `e + 1` then
`Q^{e+2} D X` lies in the box of size `e + 2`, for a derivation `D` that enlarges boxes by at
most one in the `v`-directions. -/
theorem ctBox_deriv_step (D : Derivation K (ctSeries K ι σ) (ctSeries K ι σ))
    (hD : ∀ (d B : ℕ) (F : ctSeries K ι σ), F ∈ ctBox d B → D F ∈ ctBox d (B + 1))
    {d₀ B₀ e : ℕ} {Q X : ctSeries K ι σ} (hQ : Q ∈ ctBox d₀ B₀)
    (hX : Q ^ (e + 1) * X ∈ ctBox ((e + 1) * d₀) ((e + 1) * (B₀ + 1))) :
    Q ^ (e + 2) * D X ∈ ctBox ((e + 2) * d₀) ((e + 2) * (B₀ + 1)) := by
  have key : Q ^ (e + 2) * D X =
      Q * D (Q ^ (e + 1) * X) - (e + 1) • (D Q * (Q ^ (e + 1) * X)) := by
    rw [D.leibniz, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, add_tsub_cancel_right]
    push_cast
    ring
  rw [key]
  refine Submodule.sub_mem _ ?_ (nsmul_mem ?_ _)
  · exact ctBox_mono (le_of_eq (by ring)) (le_of_eq (by ring)) (ctBox_mul hQ (hD _ _ _ hX))
  · exact ctBox_mono (le_of_eq (by ring)) (le_of_eq (by ring)) (ctBox_mul (hD _ _ _ hQ) hX)

/-- The numerators of the pure `v`-derivatives of `G = A / Q`. -/
theorem ctBox_numerator_zero [DecidableEq ι] (y : σ) {d₀ B₀ : ℕ} {A Q G : ctSeries K ι σ}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hG : Q * G = A) (n : ℕ) :
    ∀ β : ι → ℕ, ∑ i, β i = n →
      Q ^ (n + 1) * ctOp y 0 β G ∈ ctBox ((n + 1) * d₀) ((n + 1) * (B₀ + 1)) := by
  induction n with
  | zero =>
    intro β hβ
    have hβ0 : β = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp hβ) i (Finset.mem_univ i)
    rw [hβ0, ctOp_zero_zero, zero_add, pow_one, hG]
    exact ctBox_mono (by simp) (by omega) hA
  | succ n ih =>
    intro β hβ
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero fun i _ ↦ hcon i] at hβ
      omega
    have hβeq : β - Pi.single i 1 + Pi.single i 1 = β := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [hj]
    have hsum : ∑ j, (β - Pi.single i 1 : ι → ℕ) j = n := by
      have h1 : ∑ j, (β - Pi.single i 1 + Pi.single i 1 : ι → ℕ) j = n + 1 := by
        rw [hβeq, hβ]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte] at h1
      omega
    rw [← hβeq, ctOp_zero_add_single]
    exact ctBox_deriv_step (ctDv i) (fun d B F hF ↦ ctDv_mem_ctBox hF i) hQ (ih _ hsum)

/-- **Numerators.** If `Q G = A` with `A`, `Q` in the box `ctBox d₀ B₀`, then
`Q^{e+1} θ_y^b ∂_v^β G` lies in the box `ctBox ((e + 1) d₀) ((e + 1) (B₀ + 1))`,
`e = b + |β|`. -/
theorem ctBox_numerator [DecidableEq ι] (y : σ) {d₀ B₀ : ℕ} {A Q G : ctSeries K ι σ}
    (hA : A ∈ ctBox d₀ B₀) (hQ : Q ∈ ctBox d₀ B₀) (hG : Q * G = A) (b : ℕ) (β : ι → ℕ) :
    Q ^ (b + ∑ i, β i + 1) * ctOp y b β G ∈
      ctBox ((b + ∑ i, β i + 1) * d₀) ((b + ∑ i, β i + 1) * (B₀ + 1)) := by
  induction b with
  | zero => simpa using ctBox_numerator_zero y hA hQ hG (∑ i, β i) β rfl
  | succ b ih =>
    rw [ctOp_succ]
    have h := ctBox_deriv_step (ctTheta y)
      (fun d B F hF ↦ ctBox_mono le_rfl (Nat.le_succ B) (ctTheta_mem_ctBox hF y)) hQ ih
    have he : b + 1 + ∑ i, β i + 1 = b + ∑ i, β i + 2 := by ring
    rw [he]
    exact h

end Ising3D
