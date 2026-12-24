/- Reading edition
Characterizes membership through vanishing dot products, combines local product
inequalities across places, and derives explicit logarithmic bounds involving factorials
and binomial coefficients.
-/

import P.ExplicitBounds.L.LocalNormsAndHeightProductBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2.FiltrationPlaceBounds
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem mem_iff_dot_product_vanishing {R k : ℕ} {L : Fin R → Fin n → K} {om omega2 : Fin (n.choose k) → K} :
    omega2 ∈ wedgeRelationSpace L om ↔
      ∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ om = 0 → selectedWedge L J ⬝ᵥ omega2 = 0 := Iff.rfl

theorem place_product_le_of_fiber_bounds {G : Type} [Fintype G] [DecidableEq G]
    (infIndex : InfinitePlace K → G) (T : Finset (FinitePlace K)) (finIndex : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (qFactor v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => finIndex v = γ), qFactor v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => finIndex v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ qFactor v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, qFactor v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, qFactor v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => finIndex v = γ), qFactor v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => infIndex w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => finIndex v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem initial_prod_gap_le_of_noninitial {k : ℕ} {lam : Fin n → ℝ} (hLamPos6 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (hOneLeK7 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ initialSubsetIndex n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (minorIndices n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (minorIndices n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (minorIndices n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (hLamPos6 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using val_le_val_of_strictMono (subset_enumeration_strictMono I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (minorIndices n k I last) :=
    hmono (Fin.le_def.mpr (last_val_ge_of_ne_initialSubsetIndex hk.le hOneLeK7 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (minorIndices n k I b)) * lam (minorIndices n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hLamPos6 _).le
          (Finset.prod_nonneg fun b _ => (hLamPos6 _).le)) (hLamPos6 _).le
    _ = _ := by ring

theorem log_choose_le_self (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_factorial_le_mul_log (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_factorial_le_square (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_factorial_le_mul_log m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem place_product_le_of_local_bounds {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (hq3Nonneg : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have hNonneg : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (hq3Nonneg v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => hNonneg v) hQ) (Finset.prod_nonneg fun v _ => hNonneg v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem log_bound_of_product_estimates {k d R₁ R₂ : ℕ} {relativeMultiplicativeHeight auxHeight Θ Δ D scaleA
    scaleB ρ baseVal M c₂ scaleC betaBase : ℝ}
    (hHeightPos5 : 0 < relativeMultiplicativeHeight) (hBetaPos4 : 0 < betaBase) (hDeltaPos6 : 0 < scaleA)
        (hLamPos5 : 0 < scaleB) (hRhoNonneg4 : 0 ≤ ρ)
    (hBaseNonneg : 0 ≤ baseVal) (hMPos8 : 0 < M) (hc₂ : 0 < c₂) (hDenPos5 : 0 < scaleC) (hThetaNonneg5 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeMultiplicativeHeight ≤ auxHeight) (hΘ : auxHeight ≤ Θ * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (scaleC ^ d) ^ R₂) (hProdLe7 : D ^ k * Δ * Θ ≤ scaleA ^ d * scaleB ^ d * ρ ^ d * baseVal ^ k)
    (hM : baseVal ≤ M) (hρ : ρ * betaBase ≤ 1) :
    Real.log relativeMultiplicativeHeight + d * Real.log betaBase ≤ d * Real.log scaleA + d * Real.log scaleB + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeMultiplicativeHeight) + k * (R₂ * (d * Real.log scaleC)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ := by positivity
  have hq₂ : 0 < (scaleC ^ d) ^ R₂ := by positivity
  have h1 : relativeMultiplicativeHeight ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k := by
    have hOneLe : (1 : ℝ) ≤ Δ * (D * (scaleC ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeMultiplicativeHeight ≤ Θ * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ * (Δ * (D * (scaleC ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg hThetaNonneg5 hq₁.le) hOneLe
      _ = _ := by ring
  have h2 : relativeMultiplicativeHeight ≤ (scaleA ^ d * scaleB ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ *
      ((scaleC ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hProdLe7.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBaseNonneg hM k) (by positivity)
  have h3 : relativeMultiplicativeHeight * betaBase ^ d ≤
      scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k := by
    calc relativeMultiplicativeHeight * betaBase ^ d ≤ (scaleA ^ d * scaleB ^ d * ρ ^ d * M ^ k) * (c₂ ^ d *
        relativeMultiplicativeHeight) ^ R₁ *
          ((scaleC ^ d) ^ R₂) ^ k * betaBase ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k) *
          (ρ * betaBase) ^ d := by ring
      _ ≤ (scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ * ((scaleC ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hRhoNonneg4 hBetaPos4.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeMultiplicativeHeight ≠ 0) (by positivity : betaBase ^ d ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d * M ^ k * (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ ≠ 0)
      (by positivity : ((scaleC ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeMultiplicativeHeight) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d * scaleB ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : scaleA ^ d ≠ 0) (by positivity : scaleB ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeMultiplicativeHeight ≠ 0), Real.log_pow] at h4
  linarith

theorem filtration_log_terms_le {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hFactPos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hFactSubPos : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hLogChoose : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have hLogFact : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, hLogChoose, hLogFact]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_choose_le_self n k
  have hLogChooseNonneg : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have hLogFactLe : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_factorial_le_square n
  have hLogFactNonneg : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans hLogFactLe
  have hLogKFactNonneg : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have hChooseLe : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have hLogChooseLe : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have hLogFactChooseLe : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_factorial_le_mul_log _).trans (mul_le_mul hChooseLe hLogChooseLe (Real.log_natCast_nonneg _) (by linarith))
  have hKLeN : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hRPowLe : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKLogFactLe : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul hKLeN hLogFactLe hLogFactNonneg ha0
  have hKH1Le : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right hKLeN hh₁
  have hTerm : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul hChooseLe (add_le_add f2 hKH1Le) (add_nonneg hLogKFactNonneg (mul_nonneg hKNonneg hh₁)) (by linarith)
  have hRTerm : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul hRPowLe (add_le_add (add_le_add f1 f2) hKH1Le)
      (add_nonneg (add_nonneg hLogChooseNonneg hLogKFactNonneg) (mul_nonneg hKNonneg hh₁)) (by linarith)
  have hKRTerm : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul hKLeN (mul_le_mul_of_nonneg_left (add_le_add hLogFactLe le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg hLogFactNonneg (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy hyLe hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr hyLe hy (by linarith)) hza hz (by positivity)
  have hNLeCube : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have hNSqLeCube : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have hNCubeLe : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one hOneLeTwoPow ha0 hNLeCube
  have hKeySq := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one hOneLeTwoPow (by positivity) hNSqLeCube
  have hKeyCube := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one hOneLeTwoPow (by positivity) hNCubeLe
  have hKeyLin := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 hNLeCube
  have hKeyTwoSq := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) hNSqLeCube
  have hKeyRLin := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one hOneLeTwoPow ha0 hNLeCube
  have hKeyRSq := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one hOneLeTwoPow
    (by positivity) hNSqLeCube
  have hKeyRCube := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one hOneLeTwoPow
    (by positivity) hNCubeLe
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have hMulH1 := mul_le_mul_of_nonneg_right hKeyLin hh₁
  have hKeyMul := mul_le_mul_of_nonneg_right hKeyRLin hh₁
  have hPowMul := mul_le_mul_of_nonneg_right hKeyRSq hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPH1Nonneg : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, hPH1Nonneg, hm1, hMulH1, hKeyMul, hPowMul, m1, hKeySq, hKeyCube, hKeyLin, hKeyTwoSq, hKeyRLin,
      hKeyRSq, hKeyRCube, hKLogFactLe, hKH1Le, hTerm, hRTerm, hKRTerm, hLogFactChooseLe]

end ArithBounds.SubspaceTheorem2.FiltrationPlaceBounds
