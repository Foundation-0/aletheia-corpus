import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.GaloisConjugation.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound

theorem ex_int (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem ex_ne (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem ex_pow (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem ex_prim {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem ex_root {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have M1 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (ex_prim p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [ex_pow, ← ex_int (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem th_shift (t0 : ThetaCharacteristicShift) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : SymplecticIndex g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : Pt g, (th τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * th τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have N0 : (N : ℚ) ≠ 0 := by positivity
  have N1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem th_same (t0 : ThetaCharacteristicShift) {N : ℕ} (hN : 0 < N) {a b : SymplecticIndex g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : Pt g) :
    (th τ fun i => (a i : ℚ) / N) = th τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := th_shift t0 hN N h
  have N1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, ex_int, one_mul]
theorem cong_vec {K : ℕ} {A B : Mat g ℤ} (h : Cong K A B) (a : SymplecticIndex g → ℤ) (i : SymplecticIndex g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem dvd_sub_mulVec_of_cong_one {K : ℕ} {A : Mat g ℤ} (h : Cong K A 1) (a : SymplecticIndex g → ℤ) (i : SymplecticIndex g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := cong_vec (cong_symm h) a i
  rwa [one_mulVec] at this
theorem nul_eq_th₂ (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) : thetaNull₂ M τ c = th τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [thetaNull₂]
theorem uC_two_mul_eq_th (l : ℕ) (τ : Pt g) (a : SymplecticIntVec g) : uC (2 * l) τ a = th τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold uC; congr 1; funext i; push_cast; ring

theorem galois_un_eq_rootOfUnity_mul_un (t0 : ThetaCharacteristicShift) {M : ℕ} (M0 : 0 < M) (c₀ : LevelCharacteristic g M) {u : ℕ → Mat g ℤ}
    (hu : Cong (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', Mark σ τ τ' u → thetaNull₂ M τ c₀ ≠ 0 →
      thetaNull₂ M τ' c₀ ≠ 0 ∧ (Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (un l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * un l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := th_shift t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using dvd_sub_mulVec_of_cong_one hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := ex_root M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, κ0, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← nul_eq_th₂] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (ex_ne _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N N0 d a => ?_⟩
  · rw [nul_eq_th₂, th_same t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := dvd_sub_mulVec_of_cong_one h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [un, un, map_div₀, uC_two_mul_eq_th, uC_two_mul_eq_th, hκ (4 * l) N N0 (by convert d using 1; ring), e1, e2]
    field_simp

theorem cong_pos {K : ℕ} {A : Mat g ℤ} (d : 4 ∣ K) (h : Cong 4 A 1) (h' : Cong K A 1 ∨ Cong K A (-1)) :
    Cong K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := cong_dvd d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem act_of (a2 : A2) (h4 : GaloisMarkingComposition) (t0 : ThetaCharacteristicShift) : StabiliserThetaAction := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ c4
  have c2 := cong_pos (lv.2.1.mul_left 2) c4 (lvl_cong lv hγ)
  obtain ⟨k, hk⟩ := galois_un_eq_rootOfUnity_mul_un t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl c4)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l l0 => ?_⟩
  · funext c
    rw [ratio, ratio, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, un l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (cong_dvd ⟨16 * l ^ 2, by ring⟩ c), one_mul, un, un, uC_two_mul_eq_th, uC_two_mul_eq_th,
      th_same t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (dvd_sub_mulVec_of_cong_one c a i)]

end SiegelZilberPink.MarkingGaloisAction
