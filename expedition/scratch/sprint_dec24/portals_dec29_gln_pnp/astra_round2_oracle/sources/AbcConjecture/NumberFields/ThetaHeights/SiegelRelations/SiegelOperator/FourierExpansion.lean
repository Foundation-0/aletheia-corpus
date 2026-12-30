module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.SiegelOperator.GeneratorLimits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.CuspDecay

open Matrix Complex MvPolynomial Filter Topology

def fourierTerm {g : ℕ} (L : ℕ) (a : (SiegelIndex g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : SiegelIndex g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem diag_nonneg_of_isPosSemidefExponent {g : ℕ} {T : SiegelIndex g → ℤ}
    (hT : IsPosSemidefExponent T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem sum_single_single {g : ℕ} (T : SiegelIndex g → ℤ) (i : Fin g) :
    ∑ q : SiegelIndex g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem sum_single_cross {g : ℕ} (T : SiegelIndex g → ℤ) (p : SiegelIndex g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : SiegelIndex g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem int_eq_zero_of_forall_nonneg {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem eq_zero_of_isPosSemidefExponent {g : ℕ} {T : SiegelIndex g → ℤ} (hT : IsPosSemidefExponent T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : SiegelIndex g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have hexp : ∀ α β : ℝ, ∑ q : SiegelIndex g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← sum_single_single T p.1.1, ← sum_single_cross T p hpp, ← sum_single_single T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : SiegelIndex g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine int_eq_zero_of_forall_nonneg (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [hexp, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : SiegelIndex g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine int_eq_zero_of_forall_nonneg (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [hexp, h0, hj] at this
      simp at this
      linarith

theorem fourierTerm_cuspLine {g : ℕ} (L : ℕ) (a : (SiegelIndex g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : SiegelIndex g → ℤ) (j : Fin g) (y : ℝ) :
    fourierTerm L a (cuspLine τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        fourierTerm L a τ T := by
  have hsum : ∑ p : SiegelIndex g, (T p : ℂ) * cuspLine τ j y p.1.1 p.1.2 =
      ∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [cuspLine, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold fourierTerm
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem tendsto_fourier_cuspLine {g L : ℕ} (hL : 0 < L) {a : (SiegelIndex g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → IsPosSemidefExponent T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, Siegel τ → HasSum (fourierTerm L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (cuspLine τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0)) := by
  have hsumm : Summable fun T => ‖fourierTerm L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => fourierTerm L a (cuspLine τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0) hsumm ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (siegel_cuspLine hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [fourierTerm, ha0]
    · have hd := diag_nonneg_of_isPosSemidefExponent (ha T ha0) j
      simp only [fourierTerm_cuspLine]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have hlin : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have hexp := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlin)
        simpa using hexp.mul_const (fourierTerm L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [fourierTerm_cuspLine, norm_mul]
    by_cases ha0 : a T = 0
    · simp [fourierTerm, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast diag_nonneg_of_isPosSemidefExponent (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def cuspEmbed {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem siegel_cuspEmbed {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : Siegel τ') : Siegel (cuspEmbed j τ') := by
  classical
  have hjj : cuspEmbed j τ' j j = I := by simp [cuspEmbed, finSuccEquiv'_at]
  have hjk : ∀ k, cuspEmbed j τ' j (j.succAbove k) = 0 := by
    intro k; simp [cuspEmbed, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, cuspEmbed j τ' (j.succAbove k) j = 0 := by
    intro k; simp [cuspEmbed, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, cuspEmbed j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [cuspEmbed, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((cuspEmbed j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, hjj, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem minorAt_cuspEmbed {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    minorAt j (cuspEmbed j τ') = τ' := by
  ext i k
  simp [minorAt, cuspEmbed, finSuccEquiv'_succAbove]

def exponentExtend {g : ℕ} (j : Fin (g + 1)) (T : SiegelIndex g → ℤ) :
    SiegelIndex (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def indexLift {g : ℕ} (j : Fin (g + 1)) (q : SiegelIndex g) : SiegelIndex (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem indexLift_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (indexLift (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : SiegelIndex (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : SiegelIndex (g + 1) => p.1.2) h
  simp only [indexLift] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem eq_or_eq_of_not_mem_range_indexLift {g : ℕ} (j : Fin (g + 1))
    {p : SiegelIndex (g + 1)} (hp : p ∉ Set.range (indexLift j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem exponentExtend_indexLift {g : ℕ} (j : Fin (g + 1)) (T : SiegelIndex g → ℤ)
    (q : SiegelIndex g) : exponentExtend j T (indexLift j q) = T q := by
  simp only [exponentExtend, indexLift, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem exponentExtend_of_not_mem_range {g : ℕ} (j : Fin (g + 1))
    (T : SiegelIndex g → ℤ) {p : SiegelIndex (g + 1)} (hp : p ∉ Set.range (indexLift j)) :
    exponentExtend j T p = 0 := by
  rcases eq_or_eq_of_not_mem_range_indexLift j hp with h | h
  · simp only [exponentExtend, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [exponentExtend, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sum_exponentExtend {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : SiegelIndex g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : SiegelIndex (g + 1), (exponentExtend j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : SiegelIndex g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (indexLift j) (indexLift_injective j) _ _ ?_ ?_
  · intro p hp
    simp [exponentExtend_of_not_mem_range j T hp]
  · intro q
    rw [exponentExtend_indexLift]
    rfl

theorem exponentExtend_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (exponentExtend (g := g) j) := by
  intro T T' h
  funext q
  rw [← exponentExtend_indexLift j T q, ← exponentExtend_indexLift j T' q, h]

theorem hasTraceExpansion_of_cuspPart {g L : ℕ} {t : ℝ} {a : (SiegelIndex (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → IsPosSemidefExponent T ∧ t ≤ siegelExponentTrace T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, Siegel τ → HasSum (fourierTerm L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, Siegel τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0) = F' (minorAt j τ)) :
    HasTraceExpansion g L t F' := by
  have hjj : ∀ T' : SiegelIndex g → ℤ, exponentExtend j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [exponentExtend, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (exponentExtend j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨hpsd, htr⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sum_exponentExtend (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := hpsd (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : siegelExponentTrace (exponentExtend j T') = siegelExponentTrace T' := by
        unfold siegelExponentTrace
        rw [Fin.sum_univ_succAbove _ j, hjj, zero_add]
        exact Finset.sum_congr rfl fun i _ => exponentExtend_indexLift j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact htr
  · set τ := cuspEmbed j τ' with hτdef
    have hτ : Siegel τ := siegel_cuspEmbed j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (minorAt_cuspEmbed j τ') i) k
    have e := hF' τ hτ
    rw [hτdef, minorAt_cuspEmbed] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (exponentExtend j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then fourierTerm L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [fourierTerm, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ indexLift j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (indexLift j)
          · obtain ⟨q, rfl⟩ := hp
            rw [exponentExtend_indexLift]
            rfl
          · rw [exponentExtend_of_not_mem_range j _ hp]
            exact (eq_zero_of_isPosSemidefExponent (ha T ha0).1 h p
              (eq_or_eq_of_not_mem_range_indexLift j hp)).symm
      · rfl
    have := ((exponentExtend_injective j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, hjj, ↓reduceIte, fourierTerm]
    congr 4
    rw [sum_exponentExtend (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def cuspPoly {g M : ℕ} (j : Fin (g + 1))
    (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M) (ζ : Characteristic (g + 1) M → ℂ)
    (G : MvPolynomial (Characteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (Characteristic g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (charRestrict j (σ c))
    else 0) fun _ => 0) G

def charSplit {g M : ℕ} (j : Fin (g + 1)) :
    Characteristic (g + 1) M ≃ (Fin M × Fin M) × Characteristic g M where
  toFun d := ((d.1 j, d.2 j), charRestrict j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [charRestrict]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [charRestrict, Function.comp_def]

def charLift {g M : ℕ} (j : Fin (g + 1)) (σ' : Characteristic g M ≃ Characteristic g M) :
    Characteristic (g + 1) M ≃ Characteristic (g + 1) M :=
  ((charSplit j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (charSplit j).symm

theorem charLift_apply {g M : ℕ} (j : Fin (g + 1))
    (σ' : Characteristic g M ≃ Characteristic g M) (d : Characteristic (g + 1) M) :
    (charLift j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → charRestrict j (charLift j σ' d) = σ' (charRestrict j d)) := by
  have h : charSplit j (charLift j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (charRestrict j d) else charRestrict j d) := by
    simp only [charLift, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [charSplit, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, charSplit] using h2

theorem isHomogeneous_cuspPoly {g M k : ℕ} (j : Fin (g + 1))
    (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M) (ζ : Characteristic (g + 1) M → ℂ)
    {G : MvPolynomial (Characteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (thetaFrameWeight (g + 1) M) k) :
    (cuspPoly j σ ζ G).IsHomogeneous k := by
  classical
  set s : Characteristic (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (Characteristic g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (charRestrict j (σ c)) else 0)
      fun _ => 0 with hs
  have hsv : ∀ v, (s v).IsHomogeneous (thetaFrameWeight (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, thetaFrameWeight]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold cuspPoly
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have hprod : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * thetaFrameWeight (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (hsv v).pow (d v)
  have hk : (d.sum fun v e => e * thetaFrameWeight (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at hprod
  simpa [algebraMap_eq] using hprod.C_mul (G.coeff d)

theorem eval_cuspPoly {g M : ℕ} (j : Fin (g + 1))
    (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M) (ζ : Characteristic (g + 1) M → ℂ)
    (G : MvPolynomial (Characteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : Characteristic g M → ℂ) :
    eval x (cuspPoly j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (charRestrict j (σ c)) else 0) fun _ => 0) G := by
  unfold cuspPoly
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem exists_cuspLift {g M : ℕ} (j : Fin (g + 1))
    (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M) (ζ : Characteristic (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : Characteristic g M ≃ Characteristic g M)
    (ζ' : Characteristic g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (Characteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M)
      (ζ₁ : Characteristic (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (cuspValue j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * thetaConstant M τ' (σ' c)) (cuspPoly j σ ζ G) := by
  refine ⟨σ.trans (charLift j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (charRestrict j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [eval_cuspPoly]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := charLift_apply j σ' (σ c)
      simp only [cuspValue, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [cuspValue]

end AbcNumberFields.ThetaHeights.CuspDecay
