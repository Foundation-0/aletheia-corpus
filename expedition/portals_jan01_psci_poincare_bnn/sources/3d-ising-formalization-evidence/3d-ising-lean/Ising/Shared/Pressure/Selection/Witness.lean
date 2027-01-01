import Ising.Shared.Pressure.Selection.Count
import Ising.Shared.Pressure.Selection.Thermo
import Ising.Shared.Pressure.Selection.Gibbs

/-!
# The finite structural selector, stage F6: the per-witness comparison

The comparison of the energy of an arbitrary feasible witness with difference quotients of
the pressure (`fss_witness_bound`). With `ℓ = 2R - 1`, `Λ = Λ_R`, and the collar
`fss_wit_collar R = Ω_R \ Λ_R`:

* Configurations of `Ω_R` are pairs `σ ∪ τ` of an interior configuration `σ ⊆ Λ` and a collar
  configuration `τ` (`fss_wit_sum_omega`). By the witness structure `fss_feasible_gibbs`, the
  law of `σ` given `τ` is the fixed-collar Gibbs law (`fss_wit_gibbs`), with partition function
  `fss_wit_Z R t τ = Σ_σ exp(t H_R(σ ∪ τ))` and collar law `fss_wit_rho`.
* Jensen's inequality in elementary form (`fss_wit_jensen`, from `x + 1 ≤ exp x`) gives
  `s Σ_σ P(σ ∪ τ) H_R(σ ∪ τ) ≤ ρ(τ) (log Z(K + s, τ) - log Z(K, τ))` for every real `s`
  (`fss_wit_collar_jensen`).
* `|log Z(t, τ) - ℓ³ ψ(t)| ≤ 9 ℓ² t` for `t ≥ 0` (`fss_wit_abs_log_Z_sub_le`): at most `6 ℓ²`
  crossing bonds are removed (`fss_wit_abs_ham_sub_le`), and the free cube `Λ` is a translate of
  the box of side `ℓ` (`fss_wit_cube_eq_map`, `fss_wit_abs_log_cube_sub_le`).
* By homogeneity and the directional bond count, `Σ_S P(S) H_R(S) = ℓ² (ℓ + 1) e(P)`
  (`fss_wit_sum_ham`).

Together (`fss_wit_core`): `s ℓ² (ℓ + 1) e(P) ≤ ℓ³ (ψ(K + s) - ψ(K)) + 9 ℓ² (2K + s)` whenever
`K ≥ 0` and `K + s ≥ 0`; the two halves of `fss_witness_bound` are the cases `s = ± δ`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

noncomputable section

/-- The collar `Ω_R \ Λ_R`. -/
def fss_wit_collar (R : ℕ) : Finset Site := fss_omega R \ cube (R - 1)

/-- The fixed-collar partition function `Z_R(t, τ) = Σ_{σ ⊆ Λ_R} exp(t H_R(σ ∪ τ))`. -/
def fss_wit_Z (R : ℕ) (t : ℝ) (τ : Finset Site) : ℝ :=
  ∑ σ ∈ (cube (R - 1)).powerset, Real.exp (t * fss_ham R (σ ∪ τ))

/-- The collar law `ρ(τ) = Σ_{σ ⊆ Λ_R} P(σ ∪ τ)` of a vector `P`. -/
def fss_wit_rho (R : ℕ) (P : Finset Site → ℝ) (τ : Finset Site) : ℝ :=
  ∑ σ ∈ (cube (R - 1)).powerset, P (σ ∪ τ)

/-- The fixed-collar partition function is positive. -/
theorem fss_wit_Z_pos (R : ℕ) (t : ℝ) (τ : Finset Site) : 0 < fss_wit_Z R t τ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

/-- Configurations of `Ω_R` are pairs of an interior and a collar configuration. -/
theorem fss_wit_sum_omega (R : ℕ) (F : Finset Site → ℝ) :
    ∑ S ∈ (fss_omega R).powerset, F S =
      ∑ τ ∈ (fss_wit_collar R).powerset, ∑ σ ∈ (cube (R - 1)).powerset, F (σ ∪ τ) := by
  have hu : cube (R - 1) ∪ fss_wit_collar R = fss_omega R :=
    Finset.union_sdiff_of_subset (fss_cube_subset_omega R)
  have hd : Disjoint (cube (R - 1)) (fss_wit_collar R) := Finset.disjoint_sdiff
  rw [← hu, zeroField_sum_powerset_union hd, Finset.sum_product_right]

/-- The collar part of `σ ∪ τ` is `τ`. -/
theorem fss_wit_union_sdiff {R : ℕ} {σ τ : Finset Site} (hσ : σ ∈ (cube (R - 1)).powerset)
    (hτ : τ ∈ (fss_wit_collar R).powerset) : (σ ∪ τ) \ cube (R - 1) = τ := by
  rw [Finset.mem_powerset] at hσ hτ
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd (hσ h) hx
    · exact h
  · intro h
    exact ⟨Or.inr h, (Finset.mem_sdiff.1 (hτ h)).2⟩

/-- `σ ∪ τ` is a configuration of `Ω_R`. -/
theorem fss_wit_union_mem {R : ℕ} {σ τ : Finset Site} (hσ : σ ∈ (cube (R - 1)).powerset)
    (hτ : τ ∈ (fss_wit_collar R).powerset) : σ ∪ τ ∈ (fss_omega R).powerset := by
  rw [Finset.mem_powerset] at hσ hτ ⊢
  exact Finset.union_subset (hσ.trans (fss_cube_subset_omega R)) (hτ.trans Finset.sdiff_subset)

/-- A collar configuration is a configuration of `Ω_R`. -/
theorem fss_wit_collar_mem {R : ℕ} {τ : Finset Site} (hτ : τ ∈ (fss_wit_collar R).powerset) :
    τ ∈ (fss_omega R).powerset := by
  rw [Finset.mem_powerset] at hτ ⊢
  exact hτ.trans Finset.sdiff_subset

/-- At an interior site, `σ ∪ τ` agrees with `σ`. -/
theorem fss_wit_mem_union_iff {R : ℕ} {σ τ : Finset Site}
    (hτ : τ ∈ (fss_wit_collar R).powerset) {y : Site} (hy : y ∈ cube (R - 1)) :
    y ∈ σ ∪ τ ↔ y ∈ σ := by
  rw [Finset.mem_powerset] at hτ
  rw [Finset.mem_union]
  exact ⟨fun h ↦ h.resolve_right fun h' ↦ (Finset.mem_sdiff.1 (hτ h')).2 hy, Or.inl⟩

/-- The side `ℓ = 2(R - 1) + 1` of the interior as a real number: `ℓ = 2R - 1` for `R ≥ 1`. -/
theorem fss_wit_cast {R : ℕ} (hR : 1 ≤ R) :
    (2 * ((R - 1 : ℕ) : ℝ) + 1) = 2 * (R : ℝ) - 1 := by
  rw [Nat.cast_sub hR, Nat.cast_one]
  ring

/-- **Jensen's inequality, elementary form.** For Gibbs weights `exp(K H_i)` and every real `δ`,
`δ ⟨H⟩_K ≤ log Σ_i exp((K + δ) H_i) - log Σ_i exp(K H_i)`. -/
theorem fss_wit_jensen {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (H : ι → ℝ) (K δ : ℝ) :
    δ * ((∑ i ∈ s, Real.exp (K * H i) * H i) / ∑ i ∈ s, Real.exp (K * H i)) ≤
      Real.log (∑ i ∈ s, Real.exp ((K + δ) * H i)) -
        Real.log (∑ i ∈ s, Real.exp (K * H i)) := by
  have hZ : 0 < ∑ i ∈ s, Real.exp (K * H i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * ∑ i ∈ s, Real.exp (K * H i) =
      ∑ i ∈ s, Real.exp (K * H i) * H i := ⟨_, div_mul_cancel₀ _ hZ.ne'⟩
  have hmdiv : (∑ i ∈ s, Real.exp (K * H i) * H i) / ∑ i ∈ s, Real.exp (K * H i) = m := by
    rw [← hm, mul_div_assoc, div_self hZ.ne', mul_one]
  rw [hmdiv]
  have hpt : ∀ i ∈ s, Real.exp (K * H i) * (Real.exp (δ * m) * (1 + δ * (H i - m))) ≤
      Real.exp ((K + δ) * H i) := by
    intro i _
    have e : (K + δ) * H i = K * H i + (δ * m + δ * (H i - m)) := by ring
    rw [e, Real.exp_add, Real.exp_add]
    have h1 := Real.add_one_le_exp (δ * (H i - m))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      (Real.exp_pos _).le
    linarith
  have hsum : ∑ i ∈ s, Real.exp (K * H i) * (Real.exp (δ * m) * (1 + δ * (H i - m))) =
      Real.exp (δ * m) * ((1 - δ * m) * ∑ i ∈ s, Real.exp (K * H i) +
        δ * ∑ i ∈ s, Real.exp (K * H i) * H i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have key : Real.exp (δ * m) * ∑ i ∈ s, Real.exp (K * H i) ≤
      ∑ i ∈ s, Real.exp ((K + δ) * H i) := by
    calc Real.exp (δ * m) * ∑ i ∈ s, Real.exp (K * H i)
        = ∑ i ∈ s, Real.exp (K * H i) * (Real.exp (δ * m) * (1 + δ * (H i - m))) := by
          rw [hsum, ← hm]
          ring
      _ ≤ _ := Finset.sum_le_sum hpt
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) key
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hl
  linarith

/-- **Fixed-collar Gibbs form.** For a feasible witness and a collar configuration `τ`, the
weights `P(σ ∪ τ)` are a nonnegative multiple of the Gibbs weights `exp(K H_R(σ ∪ τ))`. -/
theorem fss_wit_gibbs {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible R K) {τ : Finset Site} (hτ : τ ∈ (fss_wit_collar R).powerset) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ σ ∈ (cube (R - 1)).powerset,
      P (σ ∪ τ) = c * Real.exp (K * fss_ham R (σ ∪ τ)) := by
  refine ⟨P τ / Real.exp (K * fss_ham R τ),
    div_nonneg (hP.2.1 τ (fss_wit_collar_mem hτ)) (Real.exp_pos _).le, fun σ hσ ↦ ?_⟩
  have h := fss_feasible_gibbs hR hP (σ ∪ τ) (fss_wit_union_mem hσ hτ)
  rw [fss_wit_union_sdiff hσ hτ] at h
  change P (σ ∪ τ) * Real.exp (K * fss_ham R τ) =
    P τ * Real.exp (K * fss_ham R (σ ∪ τ)) at h
  rw [div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne']
  exact h

/-- **Jensen for a fixed collar.** For a feasible witness, a collar configuration `τ` and every
real `s`: `s Σ_σ P(σ ∪ τ) H_R(σ ∪ τ) ≤ ρ(τ) (log Z_R(K + s, τ) - log Z_R(K, τ))`. -/
theorem fss_wit_collar_jensen {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible R K) {τ : Finset Site} (hτ : τ ∈ (fss_wit_collar R).powerset)
    (s : ℝ) :
    s * ∑ σ ∈ (cube (R - 1)).powerset, P (σ ∪ τ) * fss_ham R (σ ∪ τ) ≤
      fss_wit_rho R P τ *
        (Real.log (fss_wit_Z R (K + s) τ) - Real.log (fss_wit_Z R K τ)) := by
  obtain ⟨c, hc0, hc⟩ := fss_wit_gibbs hR hP hτ
  have hZ := fss_wit_Z_pos R K τ
  have hJ := fss_wit_jensen (s := (cube (R - 1)).powerset) ⟨∅, Finset.empty_mem_powerset _⟩
    (fun σ ↦ fss_ham R (σ ∪ τ)) K s
  change s * ((∑ σ ∈ (cube (R - 1)).powerset,
      Real.exp (K * fss_ham R (σ ∪ τ)) * fss_ham R (σ ∪ τ)) / fss_wit_Z R K τ) ≤
    Real.log (fss_wit_Z R (K + s) τ) - Real.log (fss_wit_Z R K τ) at hJ
  have e1 : ∑ σ ∈ (cube (R - 1)).powerset, P (σ ∪ τ) * fss_ham R (σ ∪ τ) =
      c * ∑ σ ∈ (cube (R - 1)).powerset,
        Real.exp (K * fss_ham R (σ ∪ τ)) * fss_ham R (σ ∪ τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [hc σ hσ]
    ring
  have e2 : fss_wit_rho R P τ = c * fss_wit_Z R K τ := by
    unfold fss_wit_rho fss_wit_Z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦ hc σ hσ
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left hJ (mul_nonneg hc0 hZ.le)
  refine le_of_eq_of_le ?_ h3
  field_simp

/-- Removing the crossing bonds: the collar Hamiltonian of `σ ∪ τ` differs from the free
Hamiltonian of the interior by at most the number `6 ℓ²` of crossing bonds. -/
theorem fss_wit_abs_ham_sub_le {R : ℕ} (hR : 1 ≤ R) {σ τ : Finset Site}
    (hτ : τ ∈ (fss_wit_collar R).powerset) :
    |fss_ham R (σ ∪ τ) - ∑ b ∈ bonds (cube (R - 1)), bondSpin b σ| ≤
      6 * (2 * (R : ℝ) - 1) ^ 2 := by
  have hsplit := Finset.sum_sdiff (fss_count_bonds_cube_subset R)
    (f := fun b ↦ bondSpin b (σ ∪ τ))
  have hin : ∑ b ∈ bonds (cube (R - 1)), bondSpin b (σ ∪ τ) =
      ∑ b ∈ bonds (cube (R - 1)), bondSpin b σ := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_bonds_iff] at hb
    exact fss_bondSpin_congr (fss_wit_mem_union_iff hτ hb.1) (fss_wit_mem_union_iff hτ hb.2)
  have hdiff : fss_ham R (σ ∪ τ) - ∑ b ∈ bonds (cube (R - 1)), bondSpin b σ =
      ∑ b ∈ fss_bonds R \ bonds (cube (R - 1)), bondSpin b (σ ∪ τ) := by
    rw [← hin]
    unfold fss_ham
    linarith
  rw [hdiff]
  calc |∑ b ∈ fss_bonds R \ bonds (cube (R - 1)), bondSpin b (σ ∪ τ)|
      ≤ ∑ b ∈ fss_bonds R \ bonds (cube (R - 1)), |bondSpin b (σ ∪ τ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ((fss_bonds R \ bonds (cube (R - 1))).card : ℝ) := by
        simp [fss_abs_bondSpin]
    _ ≤ ((6 * (2 * (R - 1) + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast fss_count_card_crossing_le R
    _ = 6 * (2 * (R : ℝ) - 1) ^ 2 := by
        push_cast
        rw [fss_wit_cast hR]

/-- The centred cube `[-n, n]³` is a translate of the box of side `2n + 1`. -/
theorem fss_wit_cube_eq_map (n : ℕ) :
    cube n = (box fun _ ↦ 2 * n + 1).map
      (Equiv.addRight (fun _ ↦ -(n : ℤ) : Site)).toEmbedding := by
  ext x
  simp only [cube, box, Finset.mem_map_equiv, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_Ico, Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
    neg_neg]
  constructor <;> intro h i <;> have := h i <;> push_cast at * <;> omega

/-- The free centred cube against the pressure: for `t ≥ 0` and `ℓ = 2n + 1`,
`|log Z_{[-n, n]³}(t) - ℓ³ ψ(t)| ≤ 3 ℓ² t`. -/
theorem fss_wit_abs_log_cube_sub_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (partitionFn (cube n) (fun _ ↦ t) 0) - (2 * (n : ℝ) + 1) ^ 3 * isoPressure t| ≤
      3 * (2 * (n : ℝ) + 1) ^ 2 * t := by
  rw [fss_wit_cube_eq_map, partitionFn_map_addRight]
  have h := aooPressure_abs_log_partitionFn_box_sub_le (fun _ ↦ t) 0 (a := 2 * n + 1)
    (b := 2 * n + 1) (c := 2 * n + 1) (by omega) (by omega) (by omega)
  have hbox : (![2 * n + 1, 2 * n + 1, 2 * n + 1] : Fin 3 → ℕ) = fun _ ↦ 2 * n + 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hbox] at h
  simp only [abs_of_nonneg ht] at h
  push_cast at h
  unfold isoPressure
  convert h using 2
  · ring
  · ring

/-- **Fixed-collar partition function against the pressure.** For `t ≥ 0`, `ℓ = 2R - 1` and
every collar configuration `τ`: `|log Z_R(t, τ) - ℓ³ ψ(t)| ≤ 9 ℓ² t`. -/
theorem fss_wit_abs_log_Z_sub_le {R : ℕ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 ≤ t) {τ : Finset Site}
    (hτ : τ ∈ (fss_wit_collar R).powerset) :
    |Real.log (fss_wit_Z R t τ) - (2 * (R : ℝ) - 1) ^ 3 * isoPressure t| ≤
      9 * (2 * (R : ℝ) - 1) ^ 2 * t := by
  have h1 : |Real.log (fss_wit_Z R t τ) -
      Real.log (partitionFn (cube (R - 1)) (fun _ ↦ t) 0)| ≤ t * (6 * (2 * (R : ℝ) - 1) ^ 2) := by
    unfold fss_wit_Z partitionFn
    simp only [boltzmann_iso_zero_field_eq_exp]
    refine abs_log_sum_exp_sub_log_sum_exp_le ⟨∅, Finset.empty_mem_powerset _⟩ fun σ _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (fss_wit_abs_ham_sub_le hR hτ) ht
  have h2 := fss_wit_abs_log_cube_sub_le (R - 1) ht
  rw [fss_wit_cast hR] at h2
  have h3 := abs_sub_le (Real.log (fss_wit_Z R t τ))
    (Real.log (partitionFn (cube (R - 1)) (fun _ ↦ t) 0))
    ((2 * (R : ℝ) - 1) ^ 3 * isoPressure t)
  linarith

/-- **Total energy of a witness.** By homogeneity and the directional bond count,
`Σ_S P(S) H_R(S) = ℓ² (ℓ + 1) e(P)` with `ℓ = 2R - 1`. -/
theorem fss_wit_sum_ham {R : ℕ} (hR : 1 ≤ R) {K : ℝ} {P : Finset Site → ℝ}
    (hP : P ∈ fss_feasible R K) :
    ∑ S ∈ (fss_omega R).powerset, P S * fss_ham R S =
      (2 * (R : ℝ) - 1) ^ 2 * (2 * R) * fss_obj R P := by
  have h1 : ∑ S ∈ (fss_omega R).powerset, P S * fss_ham R S =
      ∑ b ∈ fss_bonds R, fss_mean R P b := by
    unfold fss_ham fss_mean
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : ∑ b ∈ fss_bonds R, fss_mean R P b = ∑ b ∈ fss_bonds R, fss_mean R P (0, b.2) :=
    Finset.sum_congr rfl fun b hb ↦ hP.2.2.2.2 b hb
  rw [h1, h2, ← Finset.sum_fiberwise' (fss_bonds R) (fun b ↦ b.2)
    (fun d ↦ fss_mean R P (0, d))]
  simp only [Finset.sum_const, nsmul_eq_mul, fss_count_card_dir]
  unfold fss_obj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have e : (((2 * (R - 1) + 1) ^ 2 * (2 * (R - 1) + 2) : ℕ) : ℝ) =
      (2 * (R : ℝ) - 1) ^ 2 * (2 * R) := by
    push_cast
    rw [fss_wit_cast hR, Nat.cast_sub hR, Nat.cast_one]
    ring
  rw [e]

/-- **Core comparison.** For a feasible witness at `K ≥ 0` and a real `s` with `K + s ≥ 0`,
`s ℓ² (ℓ + 1) e(P) ≤ ℓ³ (ψ(K + s) - ψ(K)) + 9 ℓ² (2K + s)`, `ℓ = 2R - 1`. -/
theorem fss_wit_core {R : ℕ} (hR : 1 ≤ R) {K s : ℝ} (hK : 0 ≤ K) (hKs : 0 ≤ K + s)
    {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K) :
    s * ((2 * (R : ℝ) - 1) ^ 2 * (2 * R) * fss_obj R P) ≤
      (2 * (R : ℝ) - 1) ^ 3 * (isoPressure (K + s) - isoPressure K) +
        9 * (2 * (R : ℝ) - 1) ^ 2 * (2 * K + s) := by
  have hρ0 : ∀ τ ∈ (fss_wit_collar R).powerset, 0 ≤ fss_wit_rho R P τ := fun τ hτ ↦
    Finset.sum_nonneg fun σ hσ ↦ hP.2.1 _ (fss_wit_union_mem hσ hτ)
  have hρ1 : ∑ τ ∈ (fss_wit_collar R).powerset, fss_wit_rho R P τ = 1 := by
    unfold fss_wit_rho
    rw [← fss_wit_sum_omega R P]
    exact hP.2.2.1
  rw [← fss_wit_sum_ham hR hP, fss_wit_sum_omega, Finset.mul_sum]
  calc ∑ τ ∈ (fss_wit_collar R).powerset,
        s * ∑ σ ∈ (cube (R - 1)).powerset, P (σ ∪ τ) * fss_ham R (σ ∪ τ)
      ≤ ∑ τ ∈ (fss_wit_collar R).powerset, fss_wit_rho R P τ *
          ((2 * (R : ℝ) - 1) ^ 3 * (isoPressure (K + s) - isoPressure K) +
            9 * (2 * (R : ℝ) - 1) ^ 2 * (2 * K + s)) := by
        refine Finset.sum_le_sum fun τ hτ ↦ (fss_wit_collar_jensen hR hP hτ s).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (hρ0 τ hτ)
        have h1 := abs_le.1 (fss_wit_abs_log_Z_sub_le hR hKs hτ)
        have h2 := abs_le.1 (fss_wit_abs_log_Z_sub_le hR hK hτ)
        linarith [h1.2, h2.1]
    _ = _ := by rw [← Finset.sum_mul, hρ1, one_mul]

/-- **Per-witness comparison (Section 5).** For a feasible witness at `K`, `0 < δ ≤ K`, and
`ℓ = 2R - 1`, with `c_ℓ = 1 + 1/ℓ`:
`c_ℓ e(P) ≤ (ψ(K+δ) - ψ(K))/δ + 9(2K+δ)/(ℓδ)` and
`c_ℓ e(P) ≥ (ψ(K) - ψ(K-δ))/δ - 9(2K-δ)/(ℓδ)`. -/
theorem fss_witness_bound {R : ℕ} (hR : 1 ≤ R) {K δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ K)
    {P : Finset Site → ℝ} (hP : P ∈ fss_feasible R K) :
    (1 + 1 / (2 * R - 1 : ℝ)) * fss_obj R P ≤
        (isoPressure (K + δ) - isoPressure K) / δ + 9 * (2 * K + δ) / ((2 * R - 1) * δ) ∧
      (isoPressure K - isoPressure (K - δ)) / δ - 9 * (2 * K - δ) / ((2 * R - 1) * δ) ≤
        (1 + 1 / (2 * R - 1 : ℝ)) * fss_obj R P := by
  have hK : 0 ≤ K := hδ.le.trans hδK
  have hl : (0 : ℝ) < 2 * R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hup := fss_wit_core hR hK (by linarith : 0 ≤ K + δ) hP
  have hlo := fss_wit_core hR hK (by linarith : 0 ≤ K + -δ) hP
  rw [← sub_eq_add_neg] at hlo
  have hden : 0 < δ * (2 * (R : ℝ) - 1) ^ 3 := mul_pos hδ (pow_pos hl 3)
  constructor
  · rw [← sub_nonneg]
    have e : (isoPressure (K + δ) - isoPressure K) / δ +
        9 * (2 * K + δ) / ((2 * R - 1) * δ) - (1 + 1 / (2 * R - 1 : ℝ)) * fss_obj R P =
        ((2 * (R : ℝ) - 1) ^ 3 * (isoPressure (K + δ) - isoPressure K) +
          9 * (2 * (R : ℝ) - 1) ^ 2 * (2 * K + δ) -
          δ * ((2 * (R : ℝ) - 1) ^ 2 * (2 * R) * fss_obj R P)) /
          (δ * (2 * (R : ℝ) - 1) ^ 3) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) hden.le
  · rw [← sub_nonneg]
    have e : (1 + 1 / (2 * R - 1 : ℝ)) * fss_obj R P -
        ((isoPressure K - isoPressure (K - δ)) / δ - 9 * (2 * K - δ) / ((2 * R - 1) * δ)) =
        ((2 * (R : ℝ) - 1) ^ 3 * (isoPressure (K - δ) - isoPressure K) +
          9 * (2 * (R : ℝ) - 1) ^ 2 * (2 * K - δ) -
          -δ * ((2 * (R : ℝ) - 1) ^ 2 * (2 * R) * fss_obj R P)) /
          (δ * (2 * (R : ℝ) - 1) ^ 3) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) hden.le

end

end Ising3D
