import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count.IdempotentFiltration
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def PreservesIdempotentFiltration (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def commutatorWithAd (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem commutatorDefect_apply (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    commutatorWithAd φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem half {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem kp_sub_of_mul_self_eq_zero (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (hUE : U * E = E) (hEU : E * U = 0)
    (hc : ∀ Y, commutatorWithAd φ E Y = 0) (h : PreservesIdempotentFiltration φ U) : PreservesIdempotentFiltration φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (half ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) hUE
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) hEU
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨b1, b2⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) b1 * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * b2 + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem kp_map_involution (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : PreservesIdempotentFiltration φ U) : PreservesIdempotentFiltration φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨b1, b2⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ b1, by simpa [hσ, hφ] using congrArg σ b2⟩

theorem commutatorWithAd_eq_zero_of_kp_opposite (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : PreservesIdempotentFiltration φ U) (h' : PreservesIdempotentFiltration φ U')
    (Y : 𝒜) : commutatorWithAd φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have u2 : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have u3 : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * u2⟩
  obtain ⟨q1, q2⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) u3 * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * u2)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u3 * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = Z1 at *
  generalize φ ((1 - N) * Y * (1 + N)) = Z2 at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = Z0 at *
  have a1 : (1 - N) * Z1 = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : Z1 * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have b1 : (1 + N) * Z2 = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * q1
  have b2 : Z2 * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(q2 * (G * U))
  have c1 : (1 - N) * Z0 * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * Z0 * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have c3 : N * Z0 - Z0 * N = 0 := half (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine half (half ?_)
  rw [commutatorDefect_apply]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - b1 - b2 - c3

theorem preservesIdempotentFiltration_iff (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : PreservesIdempotentFiltration φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def tensorToMatrixLinearMap (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem of_basis (P : Matrix n n ℂ → Prop) (hadd : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (hsm : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 hadd fun i j x => ?_
  have := hsm x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def Bd (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem Bd.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : Bd A x) (h' : Bd B y) :
    Bd (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem Bd.sub {A B : Matrix n n ℂ} {x y : ℝ} (h : Bd A x) (h' : Bd B y) : Bd (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem Bd.app {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Bd Y y) : Bd (tensorToMatrixLinearMap d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem bound_one_of_zero_one_entries {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : Bd A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem single01 (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem one_apply_eq_zero_or_one (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem norm_commutatorDefect_le {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : Bd N b) (q : n × n) (i j : n) :
    ‖commutatorWithAd (tensorToMatrixLinearMap d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := bound_one_of_zero_one_entries (single01 q)
  have := (((h.mul hY).sub (hY.mul h)).app hT hd).sub
    ((h.mul (hY.app hT hd)).sub ((hY.app hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def EntriesInFunctionRing (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem EntriesInFunctionRing.mul {A B : X → Matrix n n ℂ} (h : EntriesInFunctionRing 𝓡 A) (h' : EntriesInFunctionRing 𝓡 B) : EntriesInFunctionRing 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem EntriesInFunctionRing.sub {A B : X → Matrix n n ℂ} (h : EntriesInFunctionRing 𝓡 A) (h' : EntriesInFunctionRing 𝓡 B) : EntriesInFunctionRing 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem EntriesInFunctionRing.app {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : EntriesInFunctionRing 𝓡 Y) : EntriesInFunctionRing 𝓡 fun x => tensorToMatrixLinearMap (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [tensorToMatrixLinearMap]

omit [Fintype n] [DecidableEq n] in
theorem const_mem_functionRing_of_zero_one_entries {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : EntriesInFunctionRing 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev I2 (g : ℕ) := Fin g ⊕ Fin g
abbrev I8 (g : ℕ) := (I2 g × I2 g) × (I2 g × I2 g)

def UpperRightCorner : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (I2 g) (I2 g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def PeriodIdempotent (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (I2 g) (I2 g) ℂ := fromBlocks 1 (-τ) 0 0

theorem EE_eq_fromBlocks (s : Matrix (Fin g) (Fin g) ℂ) : UpperRightCorner s = fromBlocks 0 s 0 0 := rfl

theorem periodIdempotent_add (τ s : Matrix (Fin g) (Fin g) ℂ) : PeriodIdempotent (τ + s) = PeriodIdempotent τ - UpperRightCorner s := by
  rw [eq_sub_iff_add_eq, PeriodIdempotent, PeriodIdempotent, EE_eq_fromBlocks, fromBlocks_add]
  simp

theorem UU_mul_UU (τ σ : Matrix (Fin g) (Fin g) ℂ) : PeriodIdempotent τ * PeriodIdempotent σ = PeriodIdempotent σ := by
  simp [PeriodIdempotent, fromBlocks_multiply]

theorem UU_mul_EE (τ s : Matrix (Fin g) (Fin g) ℂ) : PeriodIdempotent τ * UpperRightCorner s = UpperRightCorner s := by
  simp [PeriodIdempotent, EE_eq_fromBlocks, fromBlocks_multiply]

theorem EE_mul_UU (τ s : Matrix (Fin g) (Fin g) ℂ) : UpperRightCorner s * PeriodIdempotent τ = 0 := by
  simp [PeriodIdempotent, EE_eq_fromBlocks, fromBlocks_multiply]

theorem upperRightCorner_mul_upperRightCorner (s t : Matrix (Fin g) (Fin g) ℂ) : UpperRightCorner s * UpperRightCorner t = 0 := by
  simp [EE_eq_fromBlocks, fromBlocks_multiply]

theorem periodIdempotent_zero_apply_eq_zero_or_one (i j : I2 g) : PeriodIdempotent (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    PeriodIdempotent (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact one_apply_eq_zero_or_one i j
  all_goals simp [PeriodIdempotent]

theorem bd_upperRightCorner {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : Bd s x) : Bd (UpperRightCorner s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [EE_eq_fromBlocks, h.1, h.2]

theorem PM_EE_of_PM {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : EntriesInFunctionRing 𝓡 s) :
    EntriesInFunctionRing 𝓡 fun x => UpperRightCorner (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem inv_bd (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have hdet : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y hdet, nonsing_inv_mul y hdet, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y hdet, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem commutatorDefect_EE_eq (d : I8 g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (hre : ∀ a b, |(τ a b).re| ≤ 1)
    (him : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => (d e : ℂ)) (PeriodIdempotent τ)) :
    ∃ N, Bd N (1 + Fintype.card (I2 g) * (Fintype.card (I2 g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, commutatorWithAd (tensorToMatrixLinearMap fun e => (d e : ℂ)) (UpperRightCorner τ) Y = commutatorWithAd (tensorToMatrixLinearMap fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := inv_bd _ c hc him
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have hH' : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (PeriodIdempotent τ) = PeriodIdempotent (x + -H) := by
    ext (a | a) (b | b)
    · simp [PeriodIdempotent, one_apply, apply_ite]
    · apply Complex.ext <;> simp [PeriodIdempotent, x, H]
    · simp [PeriodIdempotent]
    · simp [PeriodIdempotent]
  have h' := kp_map_involution _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [tensorToMatrixLinearMap]) _ h
  rw [e2] at h'
  let G : Matrix (I2 g) (I2 g) ℂ := fromBlocks 0 0 H' 0
  have g1 : UpperRightCorner H * G = PeriodIdempotent 0 := by simp [G, PeriodIdempotent, EE_eq_fromBlocks, fromBlocks_multiply, hH]
  have g2 : G * UpperRightCorner H = 1 - PeriodIdempotent 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, PeriodIdempotent, EE_eq_fromBlocks, fromBlocks_multiply, hH', fromBlocks_add]
  have k1 := UU_mul_UU 0 x
  have k2 := UU_mul_UU x 0
  have k3 := UU_mul_EE 0 H
  have hz := commutatorWithAd_eq_zero_of_kp_opposite _ (PeriodIdempotent τ) (PeriodIdempotent (x + -H)) G ((1 - PeriodIdempotent x) * G * PeriodIdempotent x + UpperRightCorner H) (UU_mul_UU _ _) (UU_mul_UU _ _)
    (by
      rw [e1, periodIdempotent_add, periodIdempotent_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - PeriodIdempotent x) * g2) - g1 * (PeriodIdempotent x + UpperRightCorner H) - k1 - k2 - k3)
    (by
      rw [e1, periodIdempotent_add, periodIdempotent_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - PeriodIdempotent x) * g2) - g1 * (PeriodIdempotent x - UpperRightCorner H) - k1 - k2 + k3) h h'
  have bx : Bd (UpperRightCorner x) 1 := bd_upperRightCorner ⟨zero_le_one, fun a b => by simpa [x] using hre a b⟩
  have bU : Bd (PeriodIdempotent x) (1 + 1) := by
    rw [← zero_add x, periodIdempotent_add]
    exact (bound_one_of_zero_one_entries periodIdempotent_zero_apply_eq_zero_or_one).sub bx
  have bG : Bd G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨UpperRightCorner x - (1 - PeriodIdempotent x) * G * PeriodIdempotent x, ?_, fun Y => ?_⟩
  · have := bx.sub (((((bound_one_of_zero_one_entries one_apply_eq_zero_or_one).sub bU)).mul bG).mul bU)
    convert this using 1
    ring
  · have : UpperRightCorner τ = (UpperRightCorner x - (1 - PeriodIdempotent x) * G * PeriodIdempotent x) + ((1 - PeriodIdempotent x) * G * PeriodIdempotent x + UpperRightCorner H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem tau_sum (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    tau w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [tau, Matrix.sum_apply]

theorem tau_add (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : tau w (s + t) = tau w s + tau w t := by
  simp only [tau_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem keep_lin (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : I8 g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : I8 g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, lin A s = 0 → PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => (d e : ℂ)) (PeriodIdempotent (tau w ζ)) →
        PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => (d e : ℂ)) (PeriodIdempotent (tau w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(tau w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (tau w ζ).map Complex.im *ᵥ m) →
        PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => (d e : ℂ)) (PeriodIdempotent (tau w ζ)) → ‖lin A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, eb⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (I2 g) * (Fintype.card (I2 g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (I2 g × I2 g) * Fintype.card (I2 g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have hT0 : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : I8 g) j, ∃ z : ℤ, (z : ℂ) =
      commutatorWithAd (tensorToMatrixLinearMap fun e => (d e : ℂ)) (UpperRightCorner (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : EntriesInFunctionRing 𝓡 fun _ => UpperRightCorner (W j) := PM_EE_of_PM fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : EntriesInFunctionRing 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (I2 g) (I2 g) ℂ) := const_mem_functionRing_of_zero_one_entries (single01 k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (EntriesInFunctionRing.app a3 ((a1.mul a2).sub (a2.mul a1))).sub
      ((a1.mul (EntriesInFunctionRing.app a3 a2)).sub ((EntriesInFunctionRing.app a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, lin A s k =
      commutatorWithAd (tensorToMatrixLinearMap fun e => (d e : ℂ)) (UpperRightCorner (tau w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [lin, hA, tau_sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := norm_commutatorDefect_le hT0 hd' (bd_upperRightCorner (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hT0)
  · rw [tau_add, periodIdempotent_add]
    refine kp_sub_of_mul_self_eq_zero _ _ _ (upperRightCorner_mul_upperRightCorner _ _) (UU_mul_EE _ _) (EE_mul_UU _ _) ?_ h
    refine of_basis _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := commutatorDefect_EE_eq d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := norm_commutatorDefect_le hT0 hd' hN k.1 k.2.1 k.2.2
    rw [en, eb] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hT0)

theorem keep_poly (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × I8 g → MvPolynomial (I8 g ⊕ Fin K) ℂ,
      ∀ d ζ, Rel R d ζ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent (tau w ζ)) := by
  let ev : MvPolynomial (I8 g ⊕ Fin K) ℂ →+* ((I8 g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (I8 g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : EntriesInFunctionRing ev.range fun x => PeriodIdempotent (tau w x.2) := by
    have : EntriesInFunctionRing ev.range fun x => PeriodIdempotent 0 - UpperRightCorner (tau w x.2) := (const_mem_functionRing_of_zero_one_entries periodIdempotent_zero_apply_eq_zero_or_one).sub (PM_EE_of_PM fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, tau]⟩)
    simpa only [← periodIdempotent_add, zero_add] using this
  have a2 := (const_mem_functionRing_of_zero_one_entries one_apply_eq_zero_or_one).sub a1
  have a3 : ∀ q : I2 g × I2 g, EntriesInFunctionRing ev.range fun _ => (single q.1 q.2 1 : Matrix (I2 g) (I2 g) ℂ) :=
    fun q => const_mem_functionRing_of_zero_one_entries (single01 q)
  choose R0 h0 using fun k : I8 g =>
    (a1.mul (EntriesInFunctionRing.app a0 ((a3 k.1).sub ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose R1 h1 using fun k : I8 g => a1.mul (EntriesInFunctionRing.app a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose R2 h2 using fun k : I8 g => (EntriesInFunctionRing.app a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![R0 l.2, R1 l.2, R2 l.2] l.1, fun d ζ => ?_⟩
  rw [preservesIdempotentFiltration_iff _ _ (UU_mul_UU _ _)]
  constructor
  · intro h
    refine of_basis _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - PeriodIdempotent (tau w ζ) * (Y + Y') * (1 - PeriodIdempotent (tau w ζ)) =
          (Y - PeriodIdempotent (tau w ζ) * Y * (1 - PeriodIdempotent (tau w ζ))) +
            (Y' - PeriodIdempotent (tau w ζ) * Y' * (1 - PeriodIdempotent (tau w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end SiegelZilberPink.Count.IdempotentFiltration
