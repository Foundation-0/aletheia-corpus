import Ising.PaperII.Cubic.Coefficients.Definitions
import Ising.PaperII.Cubic.Lattices.Lattice

/-!
# Minimal rectangular supports (stage AG, Lemma 7.2)

`manuscript/cubic_ising_ams.tex`, tex 1421-1498 (`bulk:minimal-box`).

* `cubAG_logP_eq_rename`: `log P_m(z)` is the isotropic specialisation of the box logarithm
  `log P_{C_m}(t)` of stage AB.
* Coefficient formulas through the normal representatives of stage AB
  (`cubAG_reps n`: the normal connected multiplicities of total degree `n`):
  `[zⁿ] log P_m = Σ_ρ λ(ρ) Π_i (m_i - s_i(ρ))_+` for every `m ∈ ℤ³` (`cubAG_coeff_logPext`, the
  extension by zero included), `[zⁿ] F₃ = Σ_ρ λ(ρ)` (`cubAG_coeff_F3_reps`).
* `cubAG_Delta_expand`: the expansion of `Δ₁² Δ₂² Δ₃²` into the `27` shifts
  `(-1)^{|ε|} Π_i C(2, ε_i) U_{ℓ - ε}`.
* `cubAG_coeff_W`: `[zⁿ] W_ℓ = Σ_{ρ, s(ρ) + 1 = ℓ} λ(ρ)` (the second-difference identity
  `g_ℓ(m) - 2 g_ℓ(m-1) + g_ℓ(m-2) = [m = ℓ]` in each direction), `cubAG_coeff_U` (the same for
  the class sum `U_ℓ`), hence `cubAG_W_eq_U`: `W_ℓ = U_ℓ`.
* `cubAG_coeff_W_eq_zero`: `ord_z W_ℓ ≥ 2(ℓ₁ + ℓ₂ + ℓ₃ - 3)` (eq. `bulk:box-order`), from the
  span bound `2 s_i ≤ α_i` of stage AB.
* `cubAG_coeff_F3_eq_sum_W`: `[z^k] F₃ = Σ_{ℓ ∈ B} [z^k] W_ℓ` for every finite `B` containing the
  positive `ℓ` with `2(|ℓ| - 3) ≤ k` (eq. `bulk:minimal-box-eq`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The isotropic box logarithm -/

/-- The isotropic coefficient of a series in `t₁, t₂, t₃`:
`[zⁿ] F(z, z, z) = Σ_{|α| = n} [t^α] F`. -/
theorem cubAG_coeff_rename_unit (F : MvPowerSeries (Fin 3) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) F) =
      ∑ α ∈ (univ : Finset (Fin 3)).finsuppAntidiag n, MvPowerSeries.coeff α F := by
  rw [PowerSeries.coeff_def (s := Finsupp.single () n) (n := n) (by simp),
    MvPowerSeries.coeff_rename]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext α
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, mem_finsuppAntidiag]
  have hu : ∀ x : Unit →₀ ℕ, x = Finsupp.single () (x ()) := fun x ↦ by
    ext
    simp
  have h1 := Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()) α
  constructor
  · intro h
    refine ⟨?_, fun _ _ ↦ mem_univ _⟩
    rw [h, Finsupp.degree_single, Finsupp.degree_eq_sum] at h1
    exact h1.symm
  · rintro ⟨h, -⟩
    rw [hu (Finsupp.mapDomain _ α)]
    congr 1
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h1
    simpa [h] using h1

/-- `P_m(z) = Σ_{A ⊆ E(C_m), ∂A = ∅} z^{|A|}`. -/
theorem cubAG_Pm_eq_sum_card (m : Fin 3 → ℕ) :
    cubAG_Pm m = ∑ A ∈ (cubAB_boxEdges 3 m).powerset.filter (fun A ↦ cubAA_bdry A = ∅),
      (Polynomial.X : Polynomial ℤ) ^ A.card := by
  rw [cubAG_Pm, cubAB_boxPoly, MvPolynomial.aeval_rename, cubAA_P, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [map_prod]
  simp

/-- The directional box polynomial as a power series: `P_{C_m}(t) = Σ_{A even} Π_{e ∈ A} t_{dir e}`.
-/
theorem cubAG_mb_coe_boxPoly (m : Fin 3 → ℕ) :
    ((MvPolynomial.map (Int.castRingHom ℚ) (cubAB_boxPoly 3 m) : MvPolynomial (Fin 3) ℚ) :
      MvPowerSeries (Fin 3) ℚ) =
      ∑ A ∈ (cubAB_boxEdges 3 m).powerset.filter (fun A ↦ cubAA_bdry A = ∅),
        ∏ e ∈ A, MvPowerSeries.X (cubAB_dir e) := by
  rw [cubAB_boxPoly, cubAA_P, map_sum, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  simp [map_prod]

/-- `P_m(z) = P_{C_m}(z, z, z)` as power series: the isotropic specialisation (renaming all three
variables to `z`) of the directional box polynomial. -/
theorem cubAG_coe_Pm_eq_rename (m : Fin 3 → ℕ) :
    ((((cubAG_Pm m).map (Int.castRingHom ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        ((MvPolynomial.map (Int.castRingHom ℚ) (cubAB_boxPoly 3 m) : MvPolynomial (Fin 3) ℚ) :
          MvPowerSeries (Fin 3) ℚ) := by
  rw [cubAG_mb_coe_boxPoly, cubAG_Pm_eq_sum_card, Polynomial.map_sum,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_X, map_pow, MvPowerSeries.rename_X,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, prod_const]
  rfl

/-- The constant term of the directional box polynomial is `1`. -/
theorem cubAG_mb_constantCoeff_boxPoly (m : Fin 3 → ℕ) :
    MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom ℚ) (cubAB_boxPoly 3 m) : MvPolynomial (Fin 3) ℚ) :
        MvPowerSeries (Fin 3) ℚ) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, cubAB_boxPoly,
    MvPolynomial.constantCoeff_rename, cubAA_constantCoeff_P, map_one]

/-- `log P_m(z) = (log P_{C_m})(z, z, z)`: the logarithm commutes with the isotropic
specialisation. -/
theorem cubAG_logP_eq_rename (m : Fin 3 → ℕ) :
    cubAG_logP m = MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (cubAB_logBox 3 m) := by
  rw [cubAB_logBox, rename_subst_powerSeries _ (PowerSeries.HasSubst.of_constantCoeff_zero
    (by rw [map_sub, cubAG_mb_constantCoeff_boxPoly, map_one, sub_self])), map_sub, map_one,
    ← cubAG_coe_Pm_eq_rename]
  rfl

/-! ### Normal representatives of total degree `n` -/

/-- The normal connected multiplicities of total degree `n`: the union over `|α| = n` of the
normal representatives `cubAB_normReps 3 α` of stage AB (one for each translation class). -/
def cubAG_reps (n : ℕ) : Finset (cubAB_Bond 3 →₀ ℕ) :=
  ((univ : Finset (Fin 3)).finsuppAntidiag n).biUnion (cubAB_normReps 3)

/-- A double sum over `|α| = n` and the normal representatives of degrees `α` is a sum over
`cubAG_reps n`. -/
theorem cubAG_sum_reps (n : ℕ) (f : (cubAB_Bond 3 →₀ ℕ) → ℚ) :
    ∑ α ∈ (univ : Finset (Fin 3)).finsuppAntidiag n, ∑ ρ ∈ cubAB_normReps 3 α, f ρ =
      ∑ ρ ∈ cubAG_reps n, f ρ := by
  rw [cubAG_reps, Finset.sum_biUnion]
  intro α _ β _ hαβ
  refine Finset.disjoint_left.2 fun ρ h1 h2 ↦ hαβ ?_
  rw [← cubAB_alpha_of_mem_normReps h1, cubAB_alpha_of_mem_normReps h2]

/-- Members of `cubAG_reps n` have total degree `n`. -/
theorem cubAG_degree_of_mem_reps {n : ℕ} {ρ : cubAB_Bond 3 →₀ ℕ} (h : ρ ∈ cubAG_reps n) :
    ρ.degree = n := by
  obtain ⟨α, hα, hρ⟩ := Finset.mem_biUnion.1 h
  obtain ⟨-, hdeg, -, -⟩ := cubAB_mem_normReps.1 hρ
  rw [hdeg, Finsupp.degree_eq_sum]
  exact (mem_finsuppAntidiag.1 hα).1

/-- If `λ(ρ) ≠ 0` for `ρ` of total degree `n`, then `2 Σ_i s_i(ρ) ≤ n`. -/
theorem cubAG_two_mul_sum_span_le {n : ℕ} {ρ : cubAB_Bond 3 →₀ ℕ} (h : ρ ∈ cubAG_reps n)
    (hl : cubAB_lam ρ ≠ 0) : 2 * ∑ i, cubAB_span ρ i ≤ n := by
  obtain ⟨-, hc, he⟩ := cubAB_conn_even_of_lam_ne_zero hl
  rw [← cubAG_degree_of_mem_reps h]
  exact cubAB_two_mul_sum_span_le_degree hc he

/-- `[zⁿ] log P_m = Σ_{ρ} λ(ρ) Π_i (m_i - s_i(ρ))_+` for a box `m ∈ ℕ³` (box placement). -/
theorem cubAG_coeff_logP (m : Fin 3 → ℕ) (n : ℕ) :
    PowerSeries.coeff n (cubAG_logP m) =
      ∑ ρ ∈ cubAG_reps n, cubAB_lam ρ * ∏ i, ((m i - cubAB_span ρ i : ℕ) : ℚ) := by
  rw [cubAG_logP_eq_rename, cubAG_coeff_rename_unit, ← cubAG_sum_reps]
  exact sum_congr rfl fun α _ ↦ cubAB_coeff_logBox_eq_normReps m α

/-- `[zⁿ] log P_m = Σ_{ρ} λ(ρ) Π_i (m_i - s_i(ρ))_+` for every `m ∈ ℤ³`, the logarithm being
extended by zero to boxes with a nonpositive side. -/
theorem cubAG_coeff_logPext (m : Fin 3 → ℤ) (n : ℕ) :
    PowerSeries.coeff n (cubAG_logPext m) =
      ∑ ρ ∈ cubAG_reps n, cubAB_lam ρ * ∏ i, (((m i - cubAB_span ρ i).toNat : ℕ) : ℚ) := by
  rw [cubAG_logPext]
  split_ifs with h
  · rw [cubAG_coeff_logP]
    refine sum_congr rfl fun ρ _ ↦ ?_
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    have := h i
    congr 1
    omega
  · rw [map_zero]
    symm
    refine sum_eq_zero fun ρ _ ↦ ?_
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by rw [Nat.cast_eq_zero]; omega), mul_zero]

/-- `[zⁿ] F₃ = Σ_{ρ} λ(ρ)`, the sum over the normal representatives of total degree `n`. -/
theorem cubAG_coeff_F3_reps (n : ℕ) :
    PowerSeries.coeff n cubAB_F3 = ∑ ρ ∈ cubAG_reps n, cubAB_lam ρ := by
  rw [cubAB_F3, cubAG_coeff_rename_unit, ← cubAG_sum_reps]
  exact sum_congr rfl fun α _ ↦ cubAB_coeff_Phi α

/-! ### The second differences -/

/-- The weight `(-1)^e C(2, e)` of the shift by `e ∈ {0, 1, 2}` in a second difference. -/
def cubAG_cTwo (e : ℕ) : ℤ := (-1) ^ e * ((Nat.choose 2 e : ℕ) : ℤ)

/-- The shift vector `ε = (a, b, c) ∈ ℤ³`. -/
def cubAG_vec (x : ℕ × ℕ × ℕ) : Fin 3 → ℤ := ![(x.1 : ℤ), (x.2.1 : ℤ), (x.2.2 : ℤ)]

/-- The index set `{0, 1, 2}³` of the expansion of `Δ₁² Δ₂² Δ₃²`. -/
def cubAG_epsSet : Finset (ℕ × ℕ × ℕ) := range 3 ×ˢ range 3 ×ˢ range 3

/-- The weight `(-1)^{|ε|} Π_i C(2, ε_i)` of the shift `ε`. -/
def cubAG_epsW (x : ℕ × ℕ × ℕ) : ℤ := cubAG_cTwo x.1 * cubAG_cTwo x.2.1 * cubAG_cTwo x.2.2

/-- One second difference: `Δ_i² U_m = Σ_{e=0}^{2} (-1)^e C(2, e) U_{m - e e_i}`. -/
theorem cubAG_Delta_Delta {M : Type*} [AddCommGroup M] (i : Fin 3) (U : (Fin 3 → ℤ) → M) :
    cubAG_Delta i (cubAG_Delta i U) =
      fun m ↦ ∑ e ∈ range 3, cubAG_cTwo e • U (m - (e : ℤ) • cubAB_unit 3 i) := by
  funext m
  simp only [cubAG_Delta, sum_range_succ, range_zero, sum_empty, cubAG_cTwo]
  norm_num [sub_sub, ← two_smul ℤ (cubAB_unit 3 i)]
  abel

/-- The expansion of `Δ₁² Δ₂² Δ₃² U_ℓ` into the `27` terms
`(-1)^{|ε|} Π_i C(2, ε_i) U_{ℓ - ε}`, `ε ∈ {0, 1, 2}³` (proof of Theorem 7.3, tex 1525-1530). -/
theorem cubAG_Delta_expand {M : Type*} [AddCommGroup M] (U : (Fin 3 → ℤ) → M)
    (ℓ : Fin 3 → ℤ) :
    cubAG_Delta 0 (cubAG_Delta 0 (cubAG_Delta 1 (cubAG_Delta 1
      (cubAG_Delta 2 (cubAG_Delta 2 U))))) ℓ =
      ∑ x ∈ cubAG_epsSet, cubAG_epsW x • U (ℓ - cubAG_vec x) := by
  rw [cubAG_Delta_Delta 2, cubAG_Delta_Delta 1, cubAG_Delta_Delta 0, cubAG_epsSet]
  dsimp only
  rw [sum_product]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_product, smul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [smul_smul, smul_smul, cubAG_epsW, mul_assoc]
  congr 2
  funext i
  fin_cases i <;> simp [cubAG_vec, cubAB_unit, sub_sub]

/-- The one-dimensional identity `g(y) - 2 g(y - 1) + g(y - 2) = [y = 1]` for `g(y) = y_+`. -/
theorem cubAG_second_diff_toNat (y : ℤ) :
    ∑ e ∈ range 3, (cubAG_cTwo e : ℚ) * (((y - e).toNat : ℕ) : ℚ) = if y = 1 then 1 else 0 := by
  have c0 : (cubAG_cTwo 0 : ℚ) = 1 := by norm_num [cubAG_cTwo]
  have c1 : (cubAG_cTwo 1 : ℚ) = -2 := by norm_num [cubAG_cTwo]
  have c2 : (cubAG_cTwo 2 : ℚ) = 1 := by norm_num [cubAG_cTwo]
  have key : ∀ z : ℤ, ((z.toNat : ℕ) : ℚ) = ((max z 0 : ℤ) : ℚ) := by
    intro z
    rw [← Int.cast_natCast, Int.toNat_eq_max]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, c0, c1, c2, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, key]
  rcases lt_trichotomy y 1 with h | rfl | h
  · rw [max_eq_right (by omega), max_eq_right (by omega), max_eq_right (by omega)]
    simp only [show ¬ (y = 1) from h.ne, ↓reduceIte]
    norm_num
  · norm_num
  · rw [max_eq_left (by omega), max_eq_left (by omega), max_eq_left (by omega)]
    simp only [show ¬ (y = 1) from h.ne', ↓reduceIte]
    push_cast
    ring

/-- The second difference in each of the three directions of a product of positive parts:
`Σ_ε (-1)^{|ε|} Π_i C(2, ε_i) Π_i (ℓ_i - ε_i - s_i)_+ = Π_i [ℓ_i - s_i = 1]`. -/
theorem cubAG_expand_prod (s : Fin 3 → ℕ) (ℓ : Fin 3 → ℤ) :
    ∑ x ∈ cubAG_epsSet, (cubAG_epsW x : ℚ) *
        ∏ i, ((((ℓ - cubAG_vec x) i - s i).toNat : ℕ) : ℚ) =
      ∏ i, (if ℓ i - s i = 1 then (1 : ℚ) else 0) := by
  have h1 : ∀ i, (if ℓ i - s i = 1 then (1 : ℚ) else 0) =
      ∑ e ∈ range 3, (cubAG_cTwo e : ℚ) * (((ℓ i - e - s i).toNat : ℕ) : ℚ) := by
    intro i
    rw [← cubAG_second_diff_toNat]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [sub_right_comm]
  simp only [h1]
  rw [Fin.prod_univ_three, sum_mul_sum, sum_mul, cubAG_epsSet, sum_product]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [Fin.prod_univ_three, cubAG_epsW, cubAG_vec, Pi.sub_apply, Int.cast_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **`W_ℓ` coefficientwise** (proof of Lemma 7.2): `[zⁿ] W_ℓ = Σ λ(ρ)` over the normal
representatives `ρ` of total degree `n` whose minimal box has sides `ℓ = s(ρ) + 1`. -/
theorem cubAG_coeff_W (ℓ : Fin 3 → ℤ) (n : ℕ) :
    PowerSeries.coeff n (cubAG_W ℓ) =
      ∑ ρ ∈ cubAG_reps n, if ∀ i, (cubAB_span ρ i : ℤ) + 1 = ℓ i then cubAB_lam ρ else 0 := by
  rw [cubAG_W, cubAG_Delta_expand, map_sum]
  simp only [map_zsmul]
  simp only [cubAG_coeff_logPext, zsmul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ ↦ ?_
  have h1 : ∀ x : ℕ × ℕ × ℕ, (cubAG_epsW x : ℚ) * (cubAB_lam ρ *
      ∏ i, ((((ℓ - cubAG_vec x) i - cubAB_span ρ i).toNat : ℕ) : ℚ)) =
      cubAB_lam ρ * ((cubAG_epsW x : ℚ) *
        ∏ i, ((((ℓ - cubAG_vec x) i - cubAB_span ρ i).toNat : ℕ) : ℚ)) := fun x ↦ by ring
  rw [sum_congr rfl fun x _ ↦ h1 x, ← mul_sum, cubAG_expand_prod (fun i ↦ cubAB_span ρ i),
    prod_boole, mul_ite, mul_one, mul_zero]
  have h2 : (∀ i ∈ (univ : Finset (Fin 3)), ℓ i - (cubAB_span ρ i : ℤ) = 1) ↔
      ∀ i, (cubAB_span ρ i : ℤ) + 1 = ℓ i :=
    ⟨fun h i ↦ by have := h i (mem_univ i); omega, fun h i _ ↦ by have := h i; omega⟩
  simp only [h2]

open Classical in
/-- **`U_ℓ` coefficientwise**: `[zⁿ] U_ℓ = Σ λ(ρ)` over the normal representatives `ρ` of total
degree `n` with minimal box sides `ℓ = s(ρ) + 1` (one representative per translation class). -/
theorem cubAG_coeff_U (ℓ : Fin 3 → ℤ) (n : ℕ) :
    PowerSeries.coeff n (cubAG_U ℓ) =
      ∑ ρ ∈ cubAG_reps n, if ∀ i, (cubAB_span ρ i : ℤ) + 1 = ℓ i then cubAB_lam ρ else 0 := by
  set g : (Fin 3 → ℕ) → ℚ := fun s ↦ if ∀ i, (s i : ℤ) + 1 = ℓ i then 1 else 0 with hg
  have key : ∀ c : cubAB_Orbit 3,
      (if cubAB_IsCEClass c ∧ (cubAB_orbitAlpha c).degree = n ∧
        ∀ i, (cubAB_orbitSpan c i : ℤ) + 1 = ℓ i then cubAB_orbitLam c else 0) =
      ∑ α ∈ (univ : Finset (Fin 3)).finsuppAntidiag n,
        (if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then
          cubAB_orbitLam c * g (cubAB_orbitSpan c) else 0) := by
    intro c
    by_cases hc : cubAB_IsCEClass c
    · simp only [hc, true_and]
      rw [Finset.sum_ite_eq]
      have hm : cubAB_orbitAlpha c ∈ (univ : Finset (Fin 3)).finsuppAntidiag n ↔
          (cubAB_orbitAlpha c).degree = n := by
        rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ mem_univ _⟩⟩
      by_cases hd : (cubAB_orbitAlpha c).degree = n
      · simp only [hd, hm, true_and, ↓reduceIte, hg, mul_ite, mul_one, mul_zero]
      · simp only [hd, hm, false_and, ↓reduceIte]
    · simp [hc]
  rw [cubAG_U, PowerSeries.coeff_mk, finsum_congr key, finsum_sum_comm, ← cubAG_sum_reps]
  · refine sum_congr rfl fun α _ ↦ ?_
    rw [cubAB_finsum_classes α g]
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [hg, mul_ite, mul_one, mul_zero]
  · intro α _
    refine (cubAB_finite_CEClasses 3 α).subset fun c hc ↦ ?_
    rw [Function.mem_support] at hc
    by_contra h
    exact hc (ite_eq_right_iff.2 fun h' ↦ absurd h' h)

/-- **`W_ℓ = U_ℓ`** (proof of Lemma 7.2, tex 1468-1482): the triple second difference of the box
logarithms isolates the contribution of the translation classes with minimal box `ℓ`. -/
theorem cubAG_W_eq_U (ℓ : Fin 3 → ℤ) : cubAG_W ℓ = cubAG_U ℓ := by
  ext n
  rw [cubAG_coeff_W, cubAG_coeff_U]

/-! ### Order bound and the finite sum -/

/-- **Order bound** (eq. `bulk:box-order`): `[z^k] W_ℓ = 0` for `k < 2(ℓ₁ + ℓ₂ + ℓ₃ - 3)`. -/
theorem cubAG_coeff_W_eq_zero (ℓ : Fin 3 → ℤ) {k : ℕ}
    (hk : (k : ℤ) < 2 * (ℓ 0 + ℓ 1 + ℓ 2 - 3)) : PowerSeries.coeff k (cubAG_W ℓ) = 0 := by
  rw [cubAG_coeff_W]
  refine sum_eq_zero fun ρ hρ ↦ ?_
  split_ifs with h
  · by_contra hl
    have h3 := cubAG_two_mul_sum_span_le hρ hl
    rw [Fin.sum_univ_three] at h3
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  · rfl

/-- **Order bound** (eq. `bulk:box-order`) with the paper's `ord_z` (stage AB):
`ord_z W_ℓ ≥ 2(ℓ₁ + ℓ₂ + ℓ₃ - 3)`. -/
theorem cubAG_ordZ_W (ℓ : Fin 3 → ℤ) :
    (((2 * (ℓ 0 + ℓ 1 + ℓ 2 - 3)).toNat : ℕ) : ℕ∞) ≤ cubAB_ordZ (cubAG_W ℓ) := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  rw [Nat.cast_le]
  by_contra h
  exact hk (cubAG_coeff_W_eq_zero ℓ (by omega))

/-- The positive integer vectors `ℓ` with `ℓ₁ + ℓ₂ + ℓ₃ ≤ N`. -/
def cubAG_posBox (N : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Icc (1 : ℤ) N).filter fun ℓ ↦ ℓ 0 + ℓ 1 + ℓ 2 ≤ N

/-- Membership in `cubAG_posBox N`. -/
theorem cubAG_mem_posBox {N : ℕ} {ℓ : Fin 3 → ℤ} :
    ℓ ∈ cubAG_posBox N ↔ (∀ i, 0 < ℓ i) ∧ ℓ 0 + ℓ 1 + ℓ 2 ≤ N := by
  rw [cubAG_posBox, mem_filter, Fintype.mem_piFinset]
  simp only [mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ (h1 i).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    fin_cases i <;> simp <;> omega

/-- **Minimal-box sum** (eq. `bulk:minimal-box-eq`): `[z^k] F₃ = Σ_{ℓ ∈ B} [z^k] W_ℓ` for every
finite set `B` containing all positive `ℓ` with `2(ℓ₁ + ℓ₂ + ℓ₃ - 3) ≤ k`. -/
theorem cubAG_coeff_F3_eq_sum_W (k : ℕ) (B : Finset (Fin 3 → ℤ))
    (hB : ∀ ℓ : Fin 3 → ℤ, (∀ i, 0 < ℓ i) → 2 * (ℓ 0 + ℓ 1 + ℓ 2 - 3) ≤ k → ℓ ∈ B) :
    PowerSeries.coeff k cubAB_F3 = ∑ ℓ ∈ B, PowerSeries.coeff k (cubAG_W ℓ) := by
  simp only [cubAG_coeff_W]
  rw [sum_comm, cubAG_coeff_F3_reps]
  refine sum_congr rfl fun ρ hρ ↦ ?_
  by_cases hl : cubAB_lam ρ = 0
  · simp [hl]
  have h3 := cubAG_two_mul_sum_span_le hρ hl
  rw [Fin.sum_univ_three] at h3
  have hmem : (fun i ↦ (cubAB_span ρ i : ℤ) + 1) ∈ B :=
    hB _ (fun i ↦ by positivity) (by omega)
  have h4 : ∀ ℓ : Fin 3 → ℤ, (∀ i, (cubAB_span ρ i : ℤ) + 1 = ℓ i) ↔
      (fun i ↦ (cubAB_span ρ i : ℤ) + 1) = ℓ := fun ℓ ↦ funext_iff.symm
  simp only [h4]
  rw [Finset.sum_ite_eq]
  simp only [hmem, ↓reduceIte]

/-- **Lemma 7.2, first clause** (eq. `bulk:minimal-box-eq`): for every `k`, only finitely many
positive `ℓ` have `[z^k] W_ℓ ≠ 0`, and `[z^k] F₃ = Σ_{ℓ ∈ ℤ_{>0}³} [z^k] W_ℓ`. -/
theorem cubAG_F3_eq_finsum_W (k : ℕ) :
    {ℓ : Fin 3 → ℤ | (∀ i, 0 < ℓ i) ∧ PowerSeries.coeff k (cubAG_W ℓ) ≠ 0}.Finite ∧
      PowerSeries.coeff k cubAB_F3 =
        ∑ᶠ ℓ ∈ {ℓ : Fin 3 → ℤ | ∀ i, 0 < ℓ i}, PowerSeries.coeff k (cubAG_W ℓ) := by
  have hsub : ∀ ℓ : Fin 3 → ℤ, (∀ i, 0 < ℓ i) → PowerSeries.coeff k (cubAG_W ℓ) ≠ 0 →
      ℓ ∈ cubAG_posBox (k / 2 + 3) := by
    intro ℓ hpos hne
    refine cubAG_mem_posBox.2 ⟨hpos, ?_⟩
    by_contra h
    exact hne (cubAG_coeff_W_eq_zero ℓ (by omega))
  refine ⟨(cubAG_posBox (k / 2 + 3)).finite_toSet.subset fun ℓ hℓ ↦ hsub ℓ hℓ.1 hℓ.2, ?_⟩
  rw [finsum_mem_eq_sum_of_subset _ (t := cubAG_posBox (k / 2 + 3))
    (fun ℓ hℓ ↦ hsub ℓ hℓ.1 hℓ.2) fun ℓ hℓ ↦ (cubAG_mem_posBox.1 hℓ).1]
  refine cubAG_coeff_F3_eq_sum_W k _ fun ℓ hpos hk ↦ cubAG_mem_posBox.2 ⟨hpos, ?_⟩
  omega

end

end Ising3D
