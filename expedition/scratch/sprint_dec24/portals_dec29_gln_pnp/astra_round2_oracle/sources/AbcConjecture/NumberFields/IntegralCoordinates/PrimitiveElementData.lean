module
public import AbcConjecture.NumberFields.IntegralCoordinates.PrimitiveElement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations NumberField

theorem thetaDataOfParts_c4 (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (cTh d : ℝ) := by
  unfold cTh
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem thetaDataOfParts_c2 (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (cTh d : ℝ) := by
  unfold cTh
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem theta_data_of_parts : ThetaDataOfParts := by
  intro hPrim hMin hDel hCo F _ _ d hd
  have hX : 0 ≤ discrSize F := zero_le_one.trans (one_le_discrSize F)
  obtain ⟨θ, hdeg, hθ⟩ := hPrim F d hd
  obtain ⟨f, hmon, hfd, hroot, hind, hlpf⟩ := hMin F d θ hd hdeg hθ
  obtain ⟨Δ, hne, hbez, hlpΔ, hcoord⟩ := hDel F d θ f hd hmon hfd hroot hind hθ
  choose c hc using hcoord
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have hadd : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c hadd
  have hco : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hmon
      natDeg := hfd
      root := hroot
      indep := hind
      bezout := hbez
      ne := hne
      lpΔ := le_trans hlpΔ (mul_le_mul_of_nonneg_right (thetaDataOfParts_c4 d) hX)
      logSizeMinpolyCoeffLe := hlpf
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (thetaDataOfParts_c2 d) hX)
      coord := fun x => by rw [hco]; exact hc x
      logSizeCoordinateLe := fun x a => by
        rw [hco]
        exact hCo F d θ f Δ hd hmon hfd hroot hind hθ hne hlpΔ x (c x) (hc x) a }

end AbcNumberFields
