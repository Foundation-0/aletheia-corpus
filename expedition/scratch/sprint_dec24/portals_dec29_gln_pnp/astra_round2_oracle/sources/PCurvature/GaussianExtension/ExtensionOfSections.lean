import PCurvature.GaussianExtension.ScalarMultipleExtension
import PCurvature.GaussianExtension.WeylAlgebra

noncomputable section
namespace PCurvatureTheory.Gain
open Polynomial Matrix Finset
open scoped PowerSeries
variable {P : Finset ℂ} {e : ℕ} (ι : Type) [Fintype ι] [DecidableEq ι]

theorem BoundedByPow.det {B : ℝ} {m : ℕ} (hB : 2 ≤ B) {A : Matrix ι ι ℂ} (h : ∀ a b, ‖A a b‖ ≤ B ^ m) :
    BoundedByPow B ‖A.det‖ (#(univ : Finset (Equiv.Perm ι)) + 1 * (1 * m * Fintype.card ι)) := by
  rw [det_apply]
  refine (BoundedByPow.nat hB _).norm_sum fun σ _ => (((BoundedByPow.self hB).pow m).pow _).anti (norm_nonneg _) ?_
  rw [norm_units_zsmul, norm_prod, ← card_univ, ← prod_const]
  gcongr
  apply h

theorem exists_cramer (h₀ : 0 ∉ P) (he : 0 < e) (C₁ : ℕ) : ∃ D : ℕ, ∀ c : ℕ, ∃ C : ℕ, ∀ (M : Cochain P (Matrix ι ι ℂ)) (k : ℕ) (G : Matrix ι ι ℂ⟦X⟧),
    IsRep e M → (∀ i j a b, ‖M i j a b‖ ≤ 2 ^ k) → 0 < k → G.map PowerSeries.constantCoeff = 1 → (∀ b, (G · b) ∈ germs M (far · ^ (C₁ * k))) →
    ∃ p : ℂ[X], p.natDegree ≤ D * k ∧ p.coeff 0 = 1 ∧ ∀ y ∈ germs M (far · ^ (c * k)),
      ∃ v : ι → ℂ[X], (∀ b z, BoundedByPow (far z ^ k) ‖(v b).eval z‖ C) ∧ (p : ℂ⟦X⟧) • y = ∑ b, (v b : ℂ⟦X⟧) • (G · b) := by
  obtain ⟨C₂, frame⟩ := Germ.exists_frame h₀ he ι
  refine ⟨Fintype.card ι * (C₁ + C₂), fun c => ⟨#(univ : Finset (Equiv.Perm ι)) + 1 * (1 * (Fintype.card ι + 1 * (C₁ + c + C₂)) * Fintype.card ι),
    fun M k G hM le hk one hG => ?_⟩⟩
  obtain ⟨G', H', inv, one', hG', -⟩ := frame _ k hM.dual (fun i j a b => le j i b a) hk
  have pair {l} (hl : l ≤ C₁ + c) {y} (hy : y ∈ germs M (far · ^ (l * k))) (a) : ∃ p : ℂ[X], p.natDegree ≤ l * k + C₂ * k ∧
      (∀ z, ‖p.eval z‖ ≤ (far z ^ k) ^ (Fintype.card ι + 1 * (C₁ + c + C₂))) ∧ (G'ᵀ *ᵥ y) a = p := by
    obtain ⟨p, d, le, eq⟩ := Germ.pairing h₀ (c := 1) (c' := 1) (M := M) (k := l * k) (k' := C₂ * k) (y := y) (y' := (G' · a)) (by simpa) (by simpa using hG' a)
    exact ⟨p, d, fun z => le_trans (by simpa using le z) ((BoundedByPow.nat (BoundedByPow.two_pow (two_le_far z) hk) _).mul
      ((BoundedByPow.self (two_le_far z)).raise (l := l * k + C₂ * k) hk (by rw [add_mul]; gcongr))).le, eq⟩
  choose B dB hB eB using fun a b => pair (by omega) (hG b) a
  have eq : (of B).map coeToPowerSeries.ringHom = G'ᵀ * G := Matrix.ext fun a b => (eB a b).symm
  refine ⟨(of B).det, ?_, ?_, fun y hy => ?_⟩
  · rw [det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
      (sum_le_sum fun a _ => dB (σ a) a).trans (le_of_eq (by simp; ring))
  · have := (PowerSeries.constantCoeff.comp coeToPowerSeries.ringHom).map_det (of B)
    rw [RingHom.mapMatrix_apply, RingHom.coe_comp, ← Matrix.map_map, eq, Matrix.map_mul, transpose_map, one, one'] at this
    simpa using this
  choose v _ hv ev using pair (by omega) hy
  refine ⟨(of B).cramer v, fun b z => ?_, ?_⟩
  · rw [cramer_apply, ← coe_evalRingHom, RingHom.map_det]
    refine BoundedByPow.det ι (BoundedByPow.two_pow (two_le_far z) hk) fun a b' => ?_
    simp only [RingHom.mapMatrix_apply, map_apply, updateCol_apply]
    split_ifs
    exacts [hv a z, hB a b' z]
  have : G'ᵀ *ᵥ ((((of B).det : ℂ[X]) : ℂ⟦X⟧) • y) = G'ᵀ *ᵥ G *ᵥ (coeToPowerSeries.ringHom ∘ (of B).cramer v) := by
    funext a
    rw [mulVec_mulVec, ← eq, ← RingHom.map_mulVec, mulVec_cramer, mulVec_smul]
    simp [ev]
  have := congr(H'ᵀ *ᵥ $this)
  rw [mulVec_mulVec, mulVec_mulVec _ H'ᵀ, ← transpose_mul, inv, transpose_one, one_mulVec, one_mulVec] at this
  rw [this]
  funext a
  simp [mulVec, dotProduct, mul_comm]

def cost (P : Finset ℂ) (R k : ℕ) (z : ℂ) : ℝ := 2 ^ (R ^ 2 * k) * pole P z ^ k

section
variable {R k m : ℕ} {x : ℝ} {z : ℂ}

theorem BoundedByPow.of_two (h : BoundedByPow (2 ^ (R ^ 2 * k)) x m) : BoundedByPow (cost P R k z) x m :=
  h.base (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pole P z)))

theorem BoundedByPow.of_pole (h : BoundedByPow (pole P z ^ k) x m) : BoundedByPow (cost P R k z) x m :=
  h.base (le_mul_of_one_le_left (pow_pos (pole_pos P z) k).le (one_le_pow₀ one_le_two))

theorem BoundedByPow.of_far (h : BoundedByPow (far z ^ k) x m) : BoundedByPow (cost P R k z) x m := .of_pole (h.base (pow_le_pow_left₀ (far_pos z).le (far_le_pole P z) k))

theorem cost_gaussianBound_pow : cost P R k z ^ m = (2 ^ (R ^ 2 * k)) ^ m * pole P z ^ (m * k) := by rw [cost, mul_pow, pow_mul' (pole P z)]

end

theorem exists_ideal (h₀ : 0 ∉ P) (he : 0 < e) : ∃ D : ℕ, ∀ c : ℕ, ∃ C : ℕ, ∀ (M : ℂ → Cochain P (Matrix ι ι ℂ)) (k R : ℕ),
    0 < k → 0 < R → IsFamily e M (R * k) → (∀ i j a b, ‖M 0 i j a b‖ ≤ 2 ^ k) → ∃ Q : ℂ[X], Q.natDegree < D * k ∧ 1 ≤ 2 ^ k * Q.mahlerMeasure ∧
      ∀ y ∈ germs (M 0) (pole P · ^ (c * k)), Extends M (cost P R k · ^ C) ((Q : ℂ⟦X⟧) • y) := by
  obtain ⟨C₁, frame⟩ := Germ.exists_frame h₀ he ι
  obtain ⟨C₂, mult⟩ := exists_multiple ι h₀ he C₁
  obtain ⟨D, cramer⟩ := exists_cramer ι h₀ he C₁
  obtain ⟨C₃, clear⟩ := exists_punctures_mul_pole_le P
  refine ⟨D + 2, fun c => ?_⟩
  obtain ⟨C₄, cramer⟩ := cramer (C₃ * c)
  refine ⟨1 * c + (#(univ : Finset ι) + (C₄ + (1 * C₂ + 1 * (C₁ + 1)))), fun M k R hk hR hM le => ?_⟩
  obtain ⟨G, H, inv, one, hG, hH⟩ := frame _ k (hM.rep 0) le hk
  obtain ⟨h, dh, ⟨j, hj⟩, ext⟩ := mult M k R G H hk hR hM inv hG hH
  obtain ⟨p, dp, p₀, hp⟩ := cramer _ k G (hM.rep 0) le hk one hG
  refine ⟨h * p, natDegree_mul_le.trans_lt (by linarith), ?_, fun y hy => ?_⟩
  · rw [mahlerMeasure_mul, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (hj.trans (norm_coeff_le_mahler h j dh)) (by simpa [p₀] using norm_coeff_le_choose_mul_mahlerMeasure 0 p)
  obtain ⟨v, hv, eq⟩ := hp _ <| Germ.mono (Germ.mul_mem h₀ hy (punctures P ^ (c * k))) fun z hz => by
    rw [eval_pow, norm_pow, ← mul_pow, mul_assoc, pow_mul (far z)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pole_pos P z).le) (clear z hz) _
  have bound (b z) := (hv b z).of_far.mul <| (BoundedByPow.of_two (P := P) (z := z) ((BoundedByPow.self (BoundedByPow.two_pow le_rfl (by positivity : 0 < R ^ 2 * k))).pow C₂)).mul
    ((BoundedByPow.self (two_le_far z)).raise (c := C₁ + 1) hk le_rfl).of_far
  have := Extends.sum h₀ (s := univ) fun b _ => ((ext b).mul h₀ (v b)).mono fun z _ => (bound b z).le
  simp only [smul_comm ((v _ : ℂ[X]) : ℂ⟦X⟧) (h : ℂ⟦X⟧)] at this
  rw [← smul_sum, ← eq, smul_smul, smul_comm, Polynomial.coe_pow, ← Polynomial.coe_mul] at this
  refine (this.div h₀).mono fun z _ => ?_
  have h₁ := BoundedByPow.of_pole (R := R) ((BoundedByPow.self (two_le_pole P z)).raise (c := c) hk le_rfl)
  exact (h₁.mul ((BoundedByPow.nat h₁.two _).mul ⟨h₁.two, ((BoundedByPow.self h₁.two).pow _).nonneg, le_rfl⟩)).le

theorem exists_extends (h₀ : 0 ∉ P) (he : 0 < e) : ∃ C : ℕ, ∀ (M : ℂ → Cochain P (Matrix ι ι ℂ)) (k R : ℕ),
    0 < k → 0 < R → IsFamily e M (R * k) → (∀ i j a b, ‖M 0 i j a b‖ ≤ 2 ^ k) →
      ∀ y ∈ germs (M 0) (pole P · ^ k), Extends M (cost P R k · ^ C) y := by
  obtain ⟨D, ideal⟩ := exists_ideal ι h₀ he
  obtain ⟨C₁, inner⟩ := Germ.hasse_mem h₀
  obtain ⟨C₂, outer⟩ := Extends.hasse h₀ ι
  obtain ⟨C₃, ideal⟩ := ideal (Fintype.card ι + 1 + 2 * 1 + C₁ * (1 + D) + 1 * (1 + D))
  let C₄ := Fintype.card ι + 1 + 1 * 1 + 1 * C₃ + C₂ * (C₃ + D) + 1 * (C₃ + D)
  let C₅ := 1 * D + (D + 1 * C₄)
  refine ⟨2 * 1 + D + (D + 1 * C₅), fun M k R hk hR hM le y hy => ?_⟩
  obtain ⟨Q, dQ, big, ext⟩ := ideal M k R hk hR hM le
  obtain ⟨a, ha, big'⟩ := exists_mahler_le Q dQ
  have T := two_le_pole P
  have hn : 0 < R ^ 2 * k := by positivity
  have two (z) : BoundedByPow (pole P z ^ k) (2 ^ k) (2 * 1) := (BoundedByPow.nat (T z) 2).raise hk (by omega)
  have self (z m) := (BoundedByPow.self (BoundedByPow.of_pole (R := R) (two z)).two).pow m
  have term (i j) (h : j + i < D * k) : Extends M (cost P R k · ^ C₄) fun b => Germ.hasse j (Q * Germ.hasse i (y b)) := by
    have := ext _ <| Germ.mono (inner ι (M 0) ((Fintype.card ι + 1 : ℕ) * 2 ^ k) 1 k ((NormLE.of_entries le (by positivity)).mono (by gcongr; omega))
      (one_le_norms _ _) y (by simpa) i) fun z _ => by
        rw [mul_one, pow_mul']
        exact ((((BoundedByPow.nat (two z).two _).mul (two z)).mul ((BoundedByPow.nat (T z) C₁).raise hk (by linarith))).mul ((BoundedByPow.self (T z)).raise hk (by linarith))).le
    simp only [cost_gaussianBound_pow] at this
    exact (outer M _ _ _ _ hM this j).mono fun z _ => (((BoundedByPow.of_two (((BoundedByPow.nat (BoundedByPow.two_pow le_rfl hn) _).mul
      ((BoundedByPow.self le_rfl).raise hn (by rw [one_mul]; gcongr; nlinarith))).mul ((BoundedByPow.self (BoundedByPow.two_pow le_rfl hn)).pow C₃))).mul
        ((BoundedByPow.nat (T z) C₂).raise hk (by linarith)).of_pole).mul ((BoundedByPow.self (T z)).raise hk (by linarith)).of_pole).le
  have row (n) (hn : n ∈ range (D * k)) : Extends M (cost P R k · ^ C₅) ((((C a - X) ^ n * hasseDeriv n Q : ℂ[X]) : ℂ⟦X⟧) • y) := by
    rw [mem_range] at hn
    have := Extends.sum h₀ (s := HasAntidiagonal.antidiagonal n) (w := (cost P R k · ^ C₄)) fun p hp =>
      ((term p.2 p.1 (by rwa [HasAntidiagonal.mem_antidiagonal.1 hp])).smul ((-1) ^ p.2)).mono (by simp)
    convert (this.mul h₀ ((C a - X) ^ n)).mono (w' := (cost P R k · ^ C₅)) fun z _ => ?_ using 1
    · funext b
      simp only [Pi.smul_apply, smul_eq_mul, Polynomial.coe_mul, mul_assoc, hasseDeriv_mul_eq, Finset.sum_apply]
    refine ((((BoundedByPow.self (two_le_far z)).raise hk hn.le).anti (norm_nonneg _) ?_).of_far.mul ((BoundedByPow.cast (T z) hk (by simpa)).of_pole.mul (self z C₄))).le
    simp only [eval_pow, norm_pow, eval_sub, eval_C, eval_X, far]
    gcongr
    linarith [norm_sub_le a z]
  have lo : 1 ≤ 2 ^ k * (D * k : ℕ) * ‖Q.eval a‖ := big.trans (by rw [mul_assoc]; gcongr)
  have ne : Q.eval a ≠ 0 := fun h => by norm_num [h] at lo
  convert ((Extends.sum h₀ row).smul (Q.eval a)⁻¹).mono fun z _ =>
    ((((two z).mul (BoundedByPow.cast (c := D) (T z) hk le_rfl)).anti (norm_nonneg _) ?_).of_pole.mul ((BoundedByPow.cast (c := D) (T z) hk (by simp)).of_pole.mul (self z C₅))).le using 1
  · simp only [← sum_smul, ← coeToPowerSeries.ringHom_apply, ← map_sum, ← C_eval_eq Q a dQ]
    funext b
    simp [← PowerSeries.smul_eq_C_mul, ne]
  · rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ne)]

end PCurvatureTheory.Gain
