import Ising.Shared.Anisotropic.DifferentialEquations.RegSeries

/-!
# A linear differential relation with regular coefficients kills the top coefficient at a pole

Let `T` have a pole of exact order `k + 1 ≥ 1` at `ζ`. Then `T^{(b)}` has a pole of exact order
`k + 1 + b`, so in a relation `Σ_{b ≤ J} e_b T^{(b)} = H` with `e_b`, `H` regular at `ζ` the top
coefficient must vanish at `ζ`: `e_J(ζ) = 0`.

* `ev_top_coeff_eq_zero_of_pole` — the abstract form, for a differential subring `𝒮` of `ℂ⟦q⟧`
  with a ring homomorphism `ev : 𝒮 →+* 𝕜` to a domain of characteristic `0` that kills `q - ζ`
  ("regular at `ζ`" means "in `𝒮`", and `ev` is the evaluation at `ζ`);
* `regSeriesVal_top_coeff_eq_zero` — the concrete form for rational series: `𝒮 = regSeries ζ`,
  `ev = regSeriesEval ζ`, and `T` any rational series that is not regular at `ζ`.

Part of the scaffold for statement C23 of `Challenge_full.lean`; see `ADETransverse.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Pole lemma, abstract form.** Let `𝒮` be a differential subring of `ℂ⟦q⟧` and
`ev : 𝒮 →+* 𝕜` a ring homomorphism to a domain of characteristic `0` with `ev (q - ζ) = 0`.
Let `T` be a series with `W = (q - ζ)^(k+1) * T ∈ 𝒮` and `ev W ≠ 0` (a pole of exact order
`k + 1`). If `Σ_{b ≤ J} e_b * T^{(b)} = H` with `e_b, H ∈ 𝒮`, then `ev (e_J) = 0`.

Proof: `W_b = (q - ζ)^(k+1+b) * T^{(b)}` lies in `𝒮` with
`W_{b+1} = (q - ζ) * W_b' - (k + 1 + b) * W_b`, so `ev W_b = (-1)^b (k+1)⋯(k+b) ev W ≠ 0`;
multiply the relation by `(q - ζ)^(k+1+J)` and apply `ev`. -/
theorem ev_top_coeff_eq_zero_of_pole {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] [CharZero 𝕜]
    {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (ev : 𝒮 →+* 𝕜) (ζ : ℂ)
    (hζ : ∀ x : 𝒮, (x : ℂ⟦X⟧) = PowerSeries.X - PowerSeries.C ζ → ev x = 0)
    (T : ℂ⟦X⟧) (k : ℕ) (W : 𝒮)
    (hW : (W : ℂ⟦X⟧) = (PowerSeries.X - PowerSeries.C ζ) ^ (k + 1) * T) (hW0 : ev W ≠ 0)
    (J : ℕ) (e : ℕ → 𝒮) (H : 𝒮)
    (hrel : ∑ b ∈ Finset.range (J + 1), (e b : ℂ⟦X⟧) * iterDeriv b T = (H : ℂ⟦X⟧)) :
    ev (e J) = 0 := by
  classical
  have hxmem : PowerSeries.X - PowerSeries.C ζ ∈ 𝒮 := by
    have h := h𝒮.1 (Polynomial.X - Polynomial.C ζ)
    rwa [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] at h
  set x : 𝒮 := ⟨PowerSeries.X - PowerSeries.C ζ, hxmem⟩
  have hxc : (x : ℂ⟦X⟧) = PowerSeries.X - PowerSeries.C ζ := rfl
  have hx : ev x = 0 := hζ x hxc
  have hstep : ∀ b : ℕ, ∃ V : 𝒮,
      (V : ℂ⟦X⟧) = (PowerSeries.X - PowerSeries.C ζ) ^ (k + 1 + b) * iterDeriv b T ∧
        ev V ≠ 0 := by
    intro b
    induction b with
    | zero => exact ⟨W, by simpa [iterDeriv] using hW, hW0⟩
    | succ b ih =>
      obtain ⟨V, hV, hV0⟩ := ih
      refine ⟨x * ⟨PowerSeries.derivative (V : ℂ⟦X⟧), h𝒮.2 _ V.2⟩ -
        ((k + 1 + b : ℕ) : 𝒮) * V, ?_, ?_⟩
      · have hd : iterDeriv (b + 1) T = PowerSeries.derivative (iterDeriv b T) :=
          Function.iterate_succ_apply' _ _ _
        push_cast
        rw [hxc, hV, hd, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
          PowerSeries.derivative_X, PowerSeries.derivative_C,
          show k + 1 + b - 1 = k + b by omega]
        simp only [smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
      · rw [map_sub, map_mul, map_mul, hx, map_natCast, zero_mul, zero_sub, neg_ne_zero]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hV0
  choose V hV hV0 using hstep
  have hsum : x ^ (k + 1 + J) * H = ∑ b ∈ Finset.range (J + 1), e b * x ^ (J - b) * V b := by
    apply Subtype.ext
    push_cast
    rw [hxc, ← hrel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' : b ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [hV, show k + 1 + J = (J - b) + (k + 1 + b) by omega, pow_add]
    ring
  have hev := congrArg ev hsum
  rw [map_mul, map_pow, hx, zero_pow (by omega), zero_mul, map_sum, Finset.sum_range_succ,
    Finset.sum_eq_zero, zero_add, Nat.sub_self, pow_zero, mul_one, map_mul] at hev
  · exact (mul_eq_zero.mp hev.symm).resolve_right (hV0 J)
  · intro b hb
    have hb' : b < J := Finset.mem_range.mp hb
    rw [map_mul, map_mul, map_pow, hx, zero_pow (by omega), mul_zero, zero_mul]

/-- **Pole lemma for rational series.** Let `T` be a rational series that is not regular at
`ζ`. If `e_0, …, e_J` are regular at `ζ` and `Σ_{b ≤ J} e_b * T^{(b)}` is regular at `ζ`, then
`e_J(ζ) = 0`. -/
theorem regSeriesVal_top_coeff_eq_zero {ζ : ℂ} {T : ℂ⟦X⟧} (hrat : T ∈ ratSeriesC)
    (hT : T ∉ regSeries ζ) (J : ℕ) (e : ℕ → ℂ⟦X⟧) (he : ∀ b ≤ J, e b ∈ regSeries ζ)
    (hrel : ∑ b ∈ Finset.range (J + 1), e b * iterDeriv b T ∈ regSeries ζ) :
    regSeriesVal ζ (e J) = 0 := by
  classical
  obtain ⟨k, hk, hk0⟩ := exists_pole_order_of_notMem_regSeries hrat hT
  have key := ev_top_coeff_eq_zero_of_pole (isDiffSubring_regSeries ζ) (regSeriesEval ζ) ζ
    (fun x hx ↦ by rw [regSeriesEval_apply, hx, regSeriesVal_X_sub_C]) T k ⟨_, hk⟩ rfl hk0 J
    (fun b ↦ if hb : b ≤ J then ⟨e b, he b hb⟩ else 0) ⟨_, hrel⟩
    (Finset.sum_congr rfl fun b hb ↦ by
      have hb' : b ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp only [hb', dite_true])
  simpa [regSeriesEval_apply] using key

end Ising3D
