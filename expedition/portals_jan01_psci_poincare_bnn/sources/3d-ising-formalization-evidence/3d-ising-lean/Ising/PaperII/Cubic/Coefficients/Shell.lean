import Ising.PaperII.Cubic.Coefficients.Minimal

/-!
# The finite shell formula (stage AG, Theorem 7.3)

`manuscript/cubic_ising_ams.tex`, tex 1500-1562 (`bulk:shell`).

* `cubAG_epsTail_eq`: `Σ_{ε ∈ {0,1,2}³, |ε| ≤ t} (-1)^{|ε|} Π_i C(2, ε_i) = (-1)^t C(5, t)` for
  `t ≤ 5` and `0` for `t ≥ 6` (the coefficient of `u^r` in `(1 + u)^6` and Pascal's rule).
* `cubAG_sum_translate`: summing a function vanishing off `ℤ_{>0}³` over the translates
  `ℓ - ε` of the positive `ℓ` with `|ℓ| ≤ N`.
* `cubAG_sum_posBox_W`: `Σ_{ℓ > 0, |ℓ| ≤ N} W_ℓ = Σ_{m > 0, |m| ≤ N} b(N - |m|) log P_m`.
* `cubAG_sum_posBox_W_eq_shell`: with `N = n + 3` the right side is
  `Σ_{m ∈ 𝒮_n} β_n(m) log P_m`.
* `cubAG_shell_formula`: `F₃ ≡ Σ_{m ∈ 𝒮_n} β_n(m) log P_m (mod z^{2n+2})` (eq. `bulk:shell-eq`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The partial sum `b(t) = Σ_{ε ∈ {0,1,2}³, |ε| ≤ t} (-1)^{|ε|} Π_i C(2, ε_i)` of the weights of
the expansion of `Δ₁² Δ₂² Δ₃²`. -/
def cubAG_epsTail (t : ℕ) : ℤ :=
  ∑ x ∈ cubAG_epsSet, if x.1 + x.2.1 + x.2.2 ≤ t then cubAG_epsW x else 0

/-- `b(t) = Σ_{r=0}^{min(t,6)} (-1)^r C(6, r)` equals `(-1)^t C(5, t)` for `t ≤ 5` and `0` for
`t ≥ 6` (proof of Theorem 7.3, tex 1531-1556). -/
theorem cubAG_epsTail_eq (t : ℕ) :
    cubAG_epsTail t = if t ≤ 5 then (-1) ^ t * ((Nat.choose 5 t : ℕ) : ℤ) else 0 := by
  rcases Nat.lt_or_ge t 6 with h | h
  · interval_cases t <;> decide
  · have h6 : cubAG_epsTail t = cubAG_epsTail 6 := by
      refine sum_congr rfl fun x hx ↦ ?_
      simp only [cubAG_epsSet, mem_product, mem_range] at hx
      have h1 : x.1 + x.2.1 + x.2.2 ≤ t := by omega
      have h2 : x.1 + x.2.1 + x.2.2 ≤ 6 := by omega
      simp only [h1, h2, ↓reduceIte]
    rw [h6]
    simp only [show ¬ (t ≤ 5) by omega, ↓reduceIte]
    decide

/-- Translation of a sum over the positive vectors `ℓ` with `|ℓ| ≤ N`: for `ε ≥ 0` and `f`
vanishing off `ℤ_{>0}³`, `Σ_ℓ f(ℓ - ε) = Σ_{m > 0, |m| + |ε| ≤ N} f(m)`. -/
theorem cubAG_sum_translate {M : Type*} [AddCommGroup M] (N : ℕ) (f : (Fin 3 → ℤ) → M)
    (hf : ∀ m, ¬ (∀ i, 0 < m i) → f m = 0) (v : Fin 3 → ℤ) (hv : ∀ i, 0 ≤ v i) :
    ∑ ℓ ∈ cubAG_posBox N, f (ℓ - v) =
      ∑ m ∈ cubAG_posBox N, if m 0 + m 1 + m 2 + (v 0 + v 1 + v 2) ≤ N then f m else 0 := by
  rw [← sum_filter]
  set F := (cubAG_posBox N).filter fun m ↦ m 0 + m 1 + m 2 + (v 0 + v 1 + v 2) ≤ N with hF
  have hinj : Set.InjOn (fun m : Fin 3 → ℤ ↦ m + v) F := fun a _ b _ h ↦ add_right_cancel h
  have himg : F.image (fun m ↦ m + v) ⊆ cubAG_posBox N := by
    intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hℓ
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    obtain ⟨hpos, -⟩ := cubAG_mem_posBox.1 hm1
    refine cubAG_mem_posBox.2 ⟨fun i ↦ ?_, ?_⟩
    · have := hpos i
      have := hv i
      simp only [Pi.add_apply]
      omega
    · simp only [Pi.add_apply]
      omega
  have h1 : ∑ m ∈ F, f m = ∑ ℓ ∈ F.image (fun m ↦ m + v), f (ℓ - v) := by
    rw [sum_image hinj]
    simp
  rw [h1]
  refine (sum_subset himg fun ℓ hℓ hn ↦ hf _ fun hpos ↦ hn ?_).symm
  refine mem_image.2 ⟨ℓ - v, mem_filter.2 ⟨cubAG_mem_posBox.2 ⟨hpos, ?_⟩, ?_⟩, by simp⟩
  · obtain ⟨-, h2⟩ := cubAG_mem_posBox.1 hℓ
    have := hv 0
    have := hv 1
    have := hv 2
    simp only [Pi.sub_apply]
    omega
  · obtain ⟨-, h2⟩ := cubAG_mem_posBox.1 hℓ
    simp only [Pi.sub_apply]
    omega

/-- The coordinates of a shift vector `ε = (a, b, c)`. -/
theorem cubAG_vec_apply (x : ℕ × ℕ × ℕ) :
    cubAG_vec x 0 = x.1 ∧ cubAG_vec x 1 = x.2.1 ∧ cubAG_vec x 2 = x.2.2 := by
  simp [cubAG_vec]

/-- The finite sum of the `W_ℓ` over the positive `ℓ` with `|ℓ| ≤ N`, regrouped by boxes:
`Σ_{ℓ > 0, |ℓ| ≤ N} W_ℓ = Σ_{m > 0, |m| ≤ N} b(N - |m|) log P_m` (proof of Theorem 7.3,
tex 1520-1536). -/
theorem cubAG_sum_posBox_W (N : ℕ) :
    ∑ ℓ ∈ cubAG_posBox N, cubAG_W ℓ =
      ∑ m ∈ cubAG_posBox N, cubAG_epsTail ((N : ℤ) - (m 0 + m 1 + m 2)).toNat •
        cubAG_logPext m := by
  have hf : ∀ m : Fin 3 → ℤ, ¬ (∀ i, 0 < m i) → cubAG_logPext m = 0 := fun m h ↦ by
    rw [cubAG_logPext]
    simp only [h, ↓reduceIte]
  simp only [cubAG_W, cubAG_Delta_expand]
  rw [sum_comm]
  simp only [← smul_sum]
  have h1 : ∀ x ∈ cubAG_epsSet, cubAG_epsW x • ∑ ℓ ∈ cubAG_posBox N,
      cubAG_logPext (ℓ - cubAG_vec x) = ∑ m ∈ cubAG_posBox N,
        (if x.1 + x.2.1 + x.2.2 ≤ ((N : ℤ) - (m 0 + m 1 + m 2)).toNat then cubAG_epsW x
          else 0) • cubAG_logPext m := by
    intro x _
    obtain ⟨v0, v1, v2⟩ := cubAG_vec_apply x
    rw [cubAG_sum_translate N _ hf _ fun i ↦ by fin_cases i <;> simp [v0, v1, v2], smul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    obtain ⟨-, hm2⟩ := cubAG_mem_posBox.1 hm
    rw [v0, v1, v2]
    by_cases h : x.1 + x.2.1 + x.2.2 ≤ ((N : ℤ) - (m 0 + m 1 + m 2)).toNat
    · have h' : m 0 + m 1 + m 2 + ((x.1 : ℤ) + x.2.1 + x.2.2) ≤ N := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ (m 0 + m 1 + m 2 + ((x.1 : ℤ) + x.2.1 + x.2.2) ≤ N) := by omega
      simp only [h, h', ↓reduceIte, smul_zero, zero_smul]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← sum_smul]
  rfl

/-- `cubAG_logPext` at a positive natural vector is `log P_m`. -/
theorem cubAG_logPext_natCast (m : Fin 3 → ℕ) (hm : ∀ i, 0 < m i) :
    cubAG_logPext (fun i ↦ (m i : ℤ)) = cubAG_logP m := by
  rw [cubAG_logPext]
  simp only [Nat.cast_pos, hm, implies_true, ↓reduceIte, Int.toNat_natCast]

/-- With `N = n + 3` the regrouped sum is the shell sum:
`Σ_{ℓ > 0, |ℓ| ≤ n + 3} W_ℓ = Σ_{m ∈ 𝒮_n} β_n(m) log P_m`. -/
theorem cubAG_sum_posBox_W_eq_shell (n : ℕ) :
    ∑ ℓ ∈ cubAG_posBox (n + 3), cubAG_W ℓ =
      ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) • cubAG_logP m := by
  rw [cubAG_sum_posBox_W]
  set ι : (Fin 3 → ℕ) → (Fin 3 → ℤ) := fun m i ↦ (m i : ℤ) with hι
  have hinj : Set.InjOn ι (cubAG_shell n) := fun a _ b _ h ↦ by
    funext i
    have h2 := congrFun h i
    simp only [hι, Nat.cast_inj] at h2
    exact h2
  have himg : (cubAG_shell n).image ι ⊆ cubAG_posBox (n + 3) := by
    intro ℓ hℓ
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hℓ
    obtain ⟨hpos, ht0, -⟩ := cubAG_mem_shell.1 hm
    refine cubAG_mem_posBox.2 ⟨fun i ↦ by simp [hι, hpos i], ?_⟩
    simp only [cubAG_t] at ht0
    simp only [hι]
    push_cast
    omega
  have h1 : ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) • cubAG_logP m =
      ∑ ℓ ∈ (cubAG_shell n).image ι, cubAG_epsTail (((n + 3 : ℕ) : ℤ) -
        (ℓ 0 + ℓ 1 + ℓ 2)).toNat • cubAG_logPext ℓ := by
    rw [sum_image hinj]
    refine sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hpos, ht0, ht5⟩ := cubAG_mem_shell.1 hm
    rw [cubAG_logPext_natCast m hpos, Int.cast_smul_eq_zsmul]
    congr 1
    have ht : (((n + 3 : ℕ) : ℤ) - (ι m 0 + ι m 1 + ι m 2)) = cubAG_t n m := by
      simp only [hι, cubAG_t]
      push_cast
      ring
    rw [ht, cubAG_epsTail_eq, cubAG_beta]
    simp only [show (cubAG_t n m).toNat ≤ 5 by omega, ↓reduceIte]
  rw [h1]
  refine (sum_subset himg fun ℓ hℓ hn ↦ ?_).symm
  obtain ⟨hpos, hle⟩ := cubAG_mem_posBox.1 hℓ
  have ht : ¬ ((((n + 3 : ℕ) : ℤ) - (ℓ 0 + ℓ 1 + ℓ 2)).toNat ≤ 5) := by
    intro h5
    refine hn (mem_image.2 ⟨fun i ↦ (ℓ i).toNat, cubAG_mem_shell.2 ⟨fun i ↦ ?_, ?_, ?_⟩, ?_⟩)
    · have := hpos i
      omega
    · simp only [cubAG_t]
      have := hpos 0
      have := hpos 1
      have := hpos 2
      push_cast at hle ⊢
      omega
    · simp only [cubAG_t]
      have := hpos 0
      have := hpos 1
      have := hpos 2
      push_cast at hle h5 ⊢
      omega
    · funext i
      simp only [hι]
      have := hpos i
      omega
  rw [cubAG_epsTail_eq]
  simp only [ht, ↓reduceIte, zero_smul]

/-- **Finite shell formula, coefficientwise**: for `k < 2n + 2`,
`[z^k] F₃ = Σ_{m ∈ 𝒮_n} β_n(m) [z^k] log P_m`. -/
theorem cubAG_coeff_F3_shell (n : ℕ) {k : ℕ} (hk : k < 2 * n + 2) :
    PowerSeries.coeff k cubAB_F3 =
      ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) * PowerSeries.coeff k (cubAG_logP m) := by
  rw [cubAG_coeff_F3_eq_sum_W k (cubAG_posBox (n + 3)) fun ℓ hpos hl ↦
    cubAG_mem_posBox.2 ⟨hpos, by push_cast; omega⟩, ← map_sum, cubAG_sum_posBox_W_eq_shell,
    map_sum]
  simp only [PowerSeries.coeff_smul, smul_eq_mul]

/-- **Finite shell formula** (Theorem 7.3, eq. `bulk:shell-eq`, tex 1500-1514):
`F₃(z) ≡ Σ_{m ∈ 𝒮_n} β_n(m) log P_m(z) (mod z^{2n+2})`, i.e. `z^{2n+2}` divides the
difference. -/
theorem cubAG_shell_formula (n : ℕ) :
    PowerSeries.X ^ (2 * n + 2) ∣
      cubAB_F3 - ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) • cubAG_logP m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, cubAG_coeff_F3_shell n hk, map_sum, sub_eq_zero]
  simp only [PowerSeries.coeff_smul, smul_eq_mul]

end

end Ising3D
