import Ising.Shared.DifferentialEquations.Chudnovsky.IterP15
import Ising.Shared.DifferentialEquations.Chudnovsky.Theta

/-!
# Chudnovsky's theorem over `ℚ`: the Gauss content lemma and the denominator identity

* `chud_gauss_content` — if `V ∈ ℤ[X]` and `V W` is integral, then `content(V) W` is integral;
* `chud_denominator` — if `Z_h` is integral for `h < s + n` and `V := det Zmat ≠ 0`, then one
  positive integer `q ≤ |V|₁` makes `q H_m / m!` integral for all `m ≤ s`.
-/

open Polynomial Matrix

namespace Ising3D

/-- **Gauss content lemma (A5).** Let `V ∈ ℤ[X]` and `W ∈ ℚ[X]`. If `V W` has integer
coefficients then so does `content(V) W`.
Proof: choose an integer `D ≠ 0` with `W₁ := D W` integral; `Polynomial.content_mul` gives
`content(V) content(W₁) = |D| content(V W)`, hence `D ∣ content(V) content(W₁)` and
`content(V) W = (content(V) content(W₁) / D) primPart(W₁)`. -/
theorem chud_gauss_content (V : ℤ[X]) (W : ℚ[X])
    (h : V.map (Int.castRingHom ℚ) * W ∈ chudIntPoly) :
    ((V.content : ℤ) : ℚ) • W ∈ chudIntPoly := by
  obtain ⟨U, hU⟩ := h
  rw [coe_mapRingHom] at hU
  obtain ⟨D, hD, hDW⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) W
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  rw [algebraMap_int_eq, ← Int.cast_smul_eq_zsmul ℚ] at hDW
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) W = W₁ at hDW
  -- `V W₁ = D U` in `ℤ[X]`
  have h1 : V * W₁ = C D * U := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hDW, hU, eq_intCast, mul_smul_comm,
      smul_eq_C_mul]
  have h2 : V.content * W₁.content = normalize D * U.content := by
    rw [← content_mul, h1, content_C_mul]
  obtain ⟨e, he⟩ : D ∣ V.content * W₁.content := by
    rw [h2]
    exact Dvd.dvd.mul_right (dvd_normalize_iff.mpr dvd_rfl) _
  refine ⟨C e * W₁.primPart, ?_⟩
  rw [coe_mapRingHom]
  apply smul_right_injective ℚ[X] hDq
  simp only
  rw [smul_smul, mul_comm (D : ℚ), ← smul_smul, ← hDW, Polynomial.map_mul, map_C, eq_intCast]
  conv_rhs => rw [W₁.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, eq_intCast]
  simp only [smul_eq_C_mul]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have := congrArg (Int.cast : ℤ → ℚ) he
  push_cast at this
  linarith

/-- **Denominator identity (A8).** Let `T ≠ 0` be integral, and let `P` be such that
`Z_h = Y^{0,P}_h / h!` is integral for all `h < s + n` and `V := det (Z_0 | … | Z_{n-1}) ≠ 0`.
Then there is a positive integer `q ≤ |V|₁` (namely the content of `V`) such that `q H_m / m!`
is integral for every `m ≤ s`.
Proof: by `chud_H_mul_Zmat`, `(H_m / m!) Zmat = K_m`; multiply on the right by the adjugate:
`V · H_m / m! = K_m adj(Zmat)`. `K_m` is integral by `chud_psi_div_factorial_mem` (it involves
`Z_{i+j}` with `i + j < n + m ≤ s + n`) and `adj(Zmat)` is integral because `Zmat` is. Apply
`chud_gauss_content` entrywise; `content(V)` divides every coefficient of `V`, so it is at most
`|V|₁`. -/
theorem chud_denominator {n : ℕ} (T : ℚ[X]) (hT : T ∈ chudIntPoly) (hT0 : T ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) (P : Fin n → ℚ[X]) (s : ℕ)
    (hZ : ∀ h < s + n, ∀ i, chudZ T B P h i ∈ chudIntPoly)
    (hV : (chudZmat T B P).det ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ (q : ℚ) ≤ chudL1 (chudZmat T B P).det ∧
      ∀ m ≤ s, ∀ a b, ((q : ℚ) / m.factorial) • chudH T B m a b ∈ chudIntPoly := by
  classical
  -- lift `Zmat` to an integer matrix
  have hZm : ∀ a b : Fin n, ∃ w : ℤ[X], w.map (Int.castRingHom ℚ) = chudZmat T B P a b :=
    fun a b ↦ hZ b (by omega) a
  choose Zint hZint using hZm
  have hZmap : chudZmat T B P =
      (Matrix.of Zint).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    ext1 a b
    rw [Matrix.map_apply, Matrix.of_apply, coe_mapRingHom, hZint]
  have hVmap : ((Matrix.of Zint).det).map (Int.castRingHom ℚ) = (chudZmat T B P).det := by
    rw [hZmap, ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  have hVz0 : (Matrix.of Zint).det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hVmap
    exact hV hVmap.symm
  have hadj : ∀ a b, (chudZmat T B P).adjugate a b ∈ chudIntPoly := by
    intro a b
    refine ⟨(Matrix.of Zint).adjugate a b, ?_⟩
    rw [hZmap, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  -- the candidate denominator
  have hc0 : ((Matrix.of Zint).det).content ≠ 0 := fun h ↦ hVz0 (content_eq_zero_iff.mp h)
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = ((Matrix.of Zint).det).content.natAbs := ⟨_, rfl⟩
  have hq := Int.natAbs_eq ((Matrix.of Zint).det).content
  rw [← hqdef] at hq
  refine ⟨q, by rw [hqdef]; exact Int.natAbs_pos.mpr hc0, ?_, ?_⟩
  · -- `content(V) ≤ |V|₁`
    rw [hqdef]
    obtain ⟨k, hk⟩ : ∃ k, ((Matrix.of Zint).det).coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hVz0 (by ext k; simpa using h k)
    have h1 : ((Matrix.of Zint).det).content.natAbs ≤ (((Matrix.of Zint).det).coeff k).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff k) hk
    calc ((((Matrix.of Zint).det).content.natAbs : ℕ) : ℚ)
        ≤ (((((Matrix.of Zint).det).coeff k).natAbs : ℕ) : ℚ) := by exact_mod_cast h1
      _ = |(chudZmat T B P).det.coeff k| := by
          rw [← hVmap, coeff_map, eq_intCast, Nat.cast_natAbs, Int.cast_abs]
      _ ≤ chudL1 (chudZmat T B P).det := chud_abs_coeff_le_chudL1 _ _
  · intro m hm a b
    -- `K_m` is integral
    have hK : ∀ r i, chudKmat T B P m r i ∈ chudIntPoly := by
      intro r i
      rw [chudKmat_apply]
      refine Subring.sum_mem _ fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := chud_psi_div_factorial_mem T hT hT0 ((i : ℕ) + j) (m - j)
        (chudZ T B P ((i : ℕ) + j) r) (hZ _ (by omega) r)
      have h2 := chudIntPoly_int_smul_mem ((-1) ^ j * (((i : ℕ) + j).choose j : ℤ)) h1
      rw [smul_smul] at h2
      push_cast at h2
      exact h2
    -- `V • (H_m / m!) = K_m adj(Zmat)`
    have hid : (chudZmat T B P).det • ((m.factorial : ℚ)⁻¹ • chudH T B m) =
        chudKmat T B P m * (chudZmat T B P).adjugate := by
      rw [← chud_H_mul_Zmat, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
        Matrix.mul_one]
    have hVW : (chudZmat T B P).det * ((m.factorial : ℚ)⁻¹ • chudH T B m a b) ∈ chudIntPoly := by
      have h3 := congrFun (congrFun hid a) b
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul] at h3
      rw [h3, Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hK a k) (hadj k b)
    have hg := chud_gauss_content (Matrix.of Zint).det
      ((m.factorial : ℚ)⁻¹ • chudH T B m a b) (by rw [hVmap]; exact hVW)
    rw [smul_smul] at hg
    rw [div_eq_mul_inv]
    rcases hq with h | h
    · rw [h] at hg
      exact_mod_cast hg
    · rw [h] at hg
      have h4 := Subring.neg_mem _ hg
      rw [← neg_smul] at h4
      convert h4 using 2
      push_cast
      ring

end Ising3D
