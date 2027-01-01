import Ising.Shared.LowTemperature.Expansion.CorDefs
import Ising.Shared.LowTemperature.Expansion.Coeff
import Ising.Shared.LowTemperature.DifferentialEquations.DegreeArgument

/-!
# The low-temperature obstruction: the exponential and the Euler derivatives of `f`

* Degree bookkeeping: `lowTC_DegLe s G` says that every nonzero coefficient `[q^a uᵐ] G` has
  `a + s ≤ d(m)`, and `lowTC_Pos G` that it has `m ≥ 2`. Products add the slacks
  (superadditivity of `d`), and gain `2` when both factors are `lowTC_Pos` (strict
  superadditivity `d(a) + d(b) + 2 ≤ d(a + b)` for `a, b ≥ 2`).
* Hence `f^k` has slack `2` for `k ≥ 2`, and the top coefficients `[q^{d(m)} uᵐ]` of
  `exp f - 1 = Σ_{k ≥ 1} f^k / k!` come from `f` alone: `exp f - 1` satisfies the hypotheses of
  the differential lemma `lowT_not_ADEu_of_degree`.
* An algebraic differential equation for `G` gives one for `G - 1` (substitute `Y₀ ↦ Y₀ + 1`),
  and one for `δ^j G` gives one for `G` (rename `Y_a ↦ Y_{a + j}`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ## Exponents -/

/-- The `q`-entry of `lowT_mono a m` is `a`. -/
theorem lowTC_mono_zero (a m : ℕ) : lowT_mono a m 0 = a := by
  simp [lowT_mono]

/-- The `u`-entry of `lowT_mono a m` is `m`. -/
theorem lowTC_mono_one (a m : ℕ) : lowT_mono a m 1 = m := by
  simp [lowT_mono]

/-- Every exponent `e` is `lowT_mono (e 0) (e 1)`. -/
theorem lowTC_mono_eta (e : Fin 2 →₀ ℕ) : lowT_mono (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [lowT_mono]

/-! ## Degree bookkeeping -/

section Degree

variable {R : Type*} [CommRing R]

/-- Every nonzero coefficient `[q^a uᵐ] G` has `a + s ≤ d(m)`. -/
def lowTC_DegLe (s : ℕ) (G : MvPowerSeries (Fin 2) R) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e G ≠ 0 → e 0 + s ≤ lowT_d (e 1)

/-- Every nonzero coefficient `[q^a uᵐ] G` has `m ≥ 2`. -/
def lowTC_Pos (G : MvPowerSeries (Fin 2) R) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e G ≠ 0 → 2 ≤ e 1

/-- A nonzero coefficient of a product comes from nonzero coefficients of the factors. -/
theorem lowTC_coeff_mul_ne_zero {G H : MvPowerSeries (Fin 2) R} {e : Fin 2 →₀ ℕ}
    (h : MvPowerSeries.coeff e (G * H) ≠ 0) :
    ∃ e₁ e₂ : Fin 2 →₀ ℕ, e₁ + e₂ = e ∧ MvPowerSeries.coeff e₁ G ≠ 0 ∧
      MvPowerSeries.coeff e₂ H ≠ 0 := by
  classical
  rw [MvPowerSeries.coeff_mul] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1, p.2, Finset.HasAntidiagonal.mem_antidiagonal.mp hp, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

/-- Products add the slacks (superadditivity of `d`). -/
theorem lowTC_degLe_mul {s t : ℕ} {G H : MvPowerSeries (Fin 2) R} (hG : lowTC_DegLe s G)
    (hH : lowTC_DegLe t H) : lowTC_DegLe (s + t) (G * H) := by
  intro e he
  obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ := lowTC_coeff_mul_ne_zero he
  have h₁' := hG e₁ h₁
  have h₂' := hH e₂ h₂
  have hd := lowTG_d_add_le (e₁ 1) (e₂ 1)
  simp only [Finsupp.add_apply]
  omega

/-- Products of two `lowTC_Pos` factors gain slack `2` (strict superadditivity of `d`). -/
theorem lowTC_degLe_mul_pos {s t : ℕ} {G H : MvPowerSeries (Fin 2) R} (hG : lowTC_DegLe s G)
    (hH : lowTC_DegLe t H) (hGp : lowTC_Pos G) (hHp : lowTC_Pos H) :
    lowTC_DegLe (s + t + 2) (G * H) := by
  intro e he
  obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ := lowTC_coeff_mul_ne_zero he
  have h₁' := hG e₁ h₁
  have h₂' := hH e₂ h₂
  have hd := lowT_quad_superadd (e₁ 1) (e₂ 1) (hGp e₁ h₁) (hHp e₂ h₂)
  simp only [Finsupp.add_apply]
  omega

/-- A product with a `lowTC_Pos` factor is `lowTC_Pos`. -/
theorem lowTC_pos_mul {G H : MvPowerSeries (Fin 2) R} (hG : lowTC_Pos G) :
    lowTC_Pos (G * H) := by
  intro e he
  obtain ⟨e₁, e₂, rfl, h₁, -⟩ := lowTC_coeff_mul_ne_zero he
  have h₁' := hG e₁ h₁
  simp only [Finsupp.add_apply]
  omega

/-- `1` has slack `0`. -/
theorem lowTC_degLe_one : lowTC_DegLe 0 (1 : MvPowerSeries (Fin 2) R) := by
  classical
  intro e he
  rw [MvPowerSeries.coeff_one] at he
  by_cases h : e = 0
  · subst h
    simp
  · simp [h] at he

/-- Powers of a series with slack `0` have slack `0`. -/
theorem lowTC_degLe_pow {G : MvPowerSeries (Fin 2) R} (hG : lowTC_DegLe 0 G) (k : ℕ) :
    lowTC_DegLe 0 (G ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact lowTC_degLe_one
  | succ k ih => rw [pow_succ]; exact lowTC_degLe_mul ih hG

/-- Positive powers of a `lowTC_Pos` series are `lowTC_Pos`. -/
theorem lowTC_pos_pow {G : MvPowerSeries (Fin 2) R} (hG : lowTC_Pos G) (k : ℕ) :
    lowTC_Pos (G ^ (k + 1)) := by
  rw [pow_succ']
  exact lowTC_pos_mul hG

/-- The powers `G^k`, `k ≥ 2`, of a `lowTC_Pos` series with slack `0` have slack `2`. -/
theorem lowTC_degLe_pow_two {G : MvPowerSeries (Fin 2) R} (hG : lowTC_DegLe 0 G)
    (hGp : lowTC_Pos G) (k : ℕ) : lowTC_DegLe 2 (G ^ (k + 2)) := by
  rw [pow_succ']
  exact lowTC_degLe_mul_pos hG (lowTC_degLe_pow hG _) hGp (lowTC_pos_pow hGp k)

/-- A `lowTC_Pos` series has no constant term. -/
theorem lowTC_constantCoeff_of_pos {G : MvPowerSeries (Fin 2) R} (hG : lowTC_Pos G) :
    MvPowerSeries.constantCoeff G = 0 := by
  by_contra h
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have := hG 0 h
  simp at this

end Degree

/-! ## The reduced pressure -/

/-- `f` has slack `0`: `[q^a uᵐ] f ≠ 0` implies `a ≤ d(m)`. -/
theorem lowTC_freeEnergy_degLe : lowTC_DegLe 0 lowT_freeEnergy := by
  intro e he
  rw [← lowTC_mono_eta e] at he
  rw [add_zero]
  exact (lowT_coeff_law.1 _ _ he).2

/-- `f` is `lowTC_Pos`: `[q^a uᵐ] f ≠ 0` implies `m ≥ 2`. -/
theorem lowTC_freeEnergy_pos : lowTC_Pos lowT_freeEnergy := by
  intro e he
  rw [← lowTC_mono_eta e] at he
  exact (lowT_coeff_law.1 _ _ he).1

/-- The reduced pressure `F ∈ ℂ⟦q, u⟧` satisfies no algebraic differential equation in `u` over
`ℂ(q, u)` (the differential lemma applied through the coefficient law). -/
theorem lowTC_freeEnergy_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := by
  refine lowT_not_ADEu_of_degree _ (fun a m h ↦ lowT_coeff_law.1 a m ?_) (fun m hm ↦ ?_)
  · intro h0
    apply h
    rw [MvPowerSeries.coeff_map, h0, map_zero]
  · rw [MvPowerSeries.coeff_map, lowT_coeff_law.2 m hm]
    split_ifs <;> norm_num

/-! ## The exponential -/

/-- A nonzero coefficient of `E(G)` comes from a nonzero coefficient of a power `G^k`. -/
theorem lowTC_coeff_subst_ne_zero (E : PowerSeries ℚ) {G : MvPowerSeries (Fin 2) ℚ}
    (hG : MvPowerSeries.constantCoeff G = 0) {e : Fin 2 →₀ ℕ}
    (h : MvPowerSeries.coeff e (E.subst G) ≠ 0) : ∃ k : ℕ, MvPowerSeries.coeff e (G ^ k) ≠ 0 := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG)] at h
  by_contra hc
  push Not at hc
  exact h (finsum_eq_zero_of_forall_eq_zero fun k ↦ by rw [hc k, smul_zero])

/-- `exp f` has constant term `1`. -/
theorem lowTC_partition_constantCoeff : MvPowerSeries.constantCoeff lowTC_partition = 1 := by
  rw [lowTC_partition, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (lowTC_constantCoeff_of_pos lowTC_freeEnergy_pos), PowerSeries.constantCoeff_exp, map_one]

/-- The nonconstant coefficients `[q^a uᵐ]` of `exp f` vanish unless `m ≥ 2` and `a ≤ d(m)`. -/
theorem lowTC_partition_van (e : Fin 2 →₀ ℕ) (he : e ≠ 0)
    (h : MvPowerSeries.coeff e lowTC_partition ≠ 0) : 2 ≤ e 1 ∧ e 0 ≤ lowT_d (e 1) := by
  classical
  obtain ⟨k, hk⟩ := lowTC_coeff_subst_ne_zero _
    (lowTC_constantCoeff_of_pos lowTC_freeEnergy_pos) h
  rcases k with _ | k
  · simp only [pow_zero, MvPowerSeries.coeff_one, he, ↓reduceIte] at hk
    exact absurd rfl hk
  · exact ⟨lowTC_pos_pow lowTC_freeEnergy_pos k e hk,
      by simpa using lowTC_degLe_pow lowTC_freeEnergy_degLe (k + 1) e hk⟩

/-- The top coefficients of `exp f` are those of `f`: `[q^{d(m)} uᵐ] exp f = [q^{d(m)} uᵐ] f`
for `m ≥ 2`, since `f^k`, `k ≥ 2`, has slack `2`. -/
theorem lowTC_partition_top (m : ℕ) (hm : 2 ≤ m) :
    MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowTC_partition =
      MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy := by
  classical
  have hne : lowT_mono (lowT_d m) m ≠ 0 := by
    intro h0
    have := congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h0
    simp only [lowTC_mono_one, Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  rw [lowTC_partition, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero
    (lowTC_constantCoeff_of_pos lowTC_freeEnergy_pos)), finsum_eq_single _ 1]
  · rw [pow_one, PowerSeries.coeff_exp]
    simp
  · intro k hk
    rcases k with _ | _ | k
    · simp only [pow_zero, MvPowerSeries.coeff_one, hne, ↓reduceIte, smul_zero]
    · exact absurd rfl hk
    · by_contra hc
      have h2 := lowTC_degLe_pow_two lowTC_freeEnergy_degLe lowTC_freeEnergy_pos k _
        (right_ne_zero_of_smul hc)
      rw [lowTC_mono_zero, lowTC_mono_one] at h2
      omega

/-- `exp f - 1 ∈ ℂ⟦q, u⟧` satisfies no algebraic differential equation in `u` over `ℂ(q, u)`:
it has the coefficient shape of the differential lemma. -/
theorem lowTC_partition_sub_one_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowTC_partition - 1) := by
  classical
  refine lowT_not_ADEu_of_degree _ (fun a m h ↦ ?_) (fun m hm ↦ ?_)
  · rw [map_sub, MvPowerSeries.coeff_map, MvPowerSeries.coeff_one] at h
    by_cases he : lowT_mono a m = 0
    · simp only [he, ↓reduceIte, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        lowTC_partition_constantCoeff, map_one, sub_self] at h
      exact absurd rfl h
    · simp only [he, ↓reduceIte, sub_zero] at h
      have := lowTC_partition_van _ he fun h0 ↦ h (by rw [h0, map_zero])
      rwa [lowTC_mono_zero, lowTC_mono_one] at this
  · have hne : lowT_mono (lowT_d m) m ≠ 0 := by
      intro h0
      have := congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h0
      simp only [lowTC_mono_one, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    simp only [map_sub, MvPowerSeries.coeff_map, MvPowerSeries.coeff_one, hne, ↓reduceIte,
      sub_zero]
    rw [lowTC_partition_top m hm, lowT_coeff_law.2 m hm]
    split_ifs <;> norm_num

/-! ## Shifts and jets -/

/-- The Euler jets of `H - 1` and of `H` agree from order `1` on. -/
theorem lowTC_mixedJet_sub_one (H : MvPowerSeries (Fin 2) ℂ) (a : ℕ) :
    mixedJet (H - 1) (a + 1) 0 = mixedJet H (a + 1) 0 := by
  simp only [mixedJet, Function.iterate_zero, id_eq]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_sub,
    MvPowerSeries.pderiv_one, sub_zero]

/-- The substitution `Y₀ ↦ Y₀ + c` of the jet variables. -/
noncomputable def lowTC_shift {A : Type*} [CommRing A] (c : A) (i : ℕ) : MvPolynomial ℕ A :=
  if i = 0 then MvPolynomial.X 0 + MvPolynomial.C c else MvPolynomial.X i

/-- The substitution `Y₀ ↦ Y₀ - c` undoes `Y₀ ↦ Y₀ + c`. -/
theorem lowTC_bind_shift {A : Type*} [CommRing A] (c : A) (P : MvPolynomial ℕ A) :
    MvPolynomial.aeval (lowTC_shift (-c)) (MvPolynomial.aeval (lowTC_shift c) P) = P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i ↦ MvPolynomial.aeval (lowTC_shift (-c)) (lowTC_shift c i)) =
      MvPolynomial.X := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [lowTC_shift]
    · simp [lowTC_shift, hi]
  rw [h, MvPolynomial.aeval_X_left_apply]

/-- An algebraic differential equation in `u` for `H` gives one for `H - 1`. -/
theorem lowTC_ADEu_sub_one (H : MvPowerSeries (Fin 2) ℂ) (h : lowT_SatisfiesADEu H) :
    lowT_SatisfiesADEu (H - 1) := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨MvPolynomial.aeval (lowTC_shift 1) P, fun h0 ↦ hP0 ?_, ?_⟩
  · rw [← lowTC_bind_shift 1 P, h0, map_zero]
  · rw [MvPolynomial.comp_aeval_apply]
    convert hP using 3
    funext i
    rcases i with _ | i
    · simp [lowTC_shift, mixedJet]
    · simp only [lowTC_shift, Nat.add_one_ne_zero, ↓reduceIte, MvPolynomial.aeval_X]
      exact lowTC_mixedJet_sub_one H i

/-- `δ^a (δ^j G) = δ^{a + j} G`. -/
theorem lowTC_mixedJet_mixedJet (G : MvPowerSeries (Fin 2) ℂ) (j a : ℕ) :
    mixedJet (mixedJet G j 0) a 0 = mixedJet G (a + j) 0 := by
  simp only [mixedJet, Function.iterate_zero, id_eq]
  rw [Function.iterate_add_apply]

/-- An algebraic differential equation in `u` for `δ^j G` gives one for `G`. -/
theorem lowTC_ADEu_of_jet (G : MvPowerSeries (Fin 2) ℂ) (j : ℕ)
    (h : lowT_SatisfiesADEu (mixedJet G j 0)) : lowT_SatisfiesADEu G := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨MvPolynomial.rename (· + j) P, fun h0 ↦ hP0 ?_, ?_⟩
  · exact MvPolynomial.rename_injective _ (add_left_injective j) (by rw [h0, map_zero])
  · rw [MvPolynomial.aeval_rename]
    convert hP using 3
    funext a
    exact (lowTC_mixedJet_mixedJet G j a).symm

end Ising3D
