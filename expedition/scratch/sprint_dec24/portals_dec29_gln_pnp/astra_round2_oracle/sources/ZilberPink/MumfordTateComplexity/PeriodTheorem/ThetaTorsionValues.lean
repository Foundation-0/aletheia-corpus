import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma expTwoPiI_add₈ (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma expChar_add_int (t : ℝ) (k : ℤ) : ee (t + k) = ee t := by
  rw [expTwoPiI_add₈]
  have : ee k = 1 := by
    unfold ee
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma expChar_neg_mul_self (t : ℝ) : ee (-t) * ee t = 1 := by
  rw [← expTwoPiI_add₈, neg_add_cancel]; unfold ee; simp

private lemma omegaForm_add_left (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E (x + y) z = om E x z + om E y z := by
  simp [om, add_dotProduct]

private lemma omegaForm_add_right (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E x (y + z) = om E x y + om E x z := by
  simp [om, mulVec_add, dotProduct_add]

private lemma omegaForm_smul_left (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    om E (c • x) y = c * om E x y := by
  simp [om, smul_dotProduct]

private lemma omegaForm_smul_right (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    om E x (c • y) = c * om E x y := by
  simp [om, mulVec_smul, dotProduct_smul]

private lemma omegaForm_swap_eq_neg {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : om E x y = -om E y x := by
  unfold om
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma omegaForm_intVecCast (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    om E (zv a) (zv b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [om, zv, dotProduct, mulVec]

private lemma theta_add_intVec {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : Tr E (zv a) θ = s • θ) (q : ι → ℝ) :
    θ (q + zv a) = s * ee (-om E (zv a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [Tr, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination ee (-(om E (zv a) q / 2)) * h - θ (q + zv a) * expChar_neg_mul_self (om E (zv a) q / 2)

private lemma theta_add_two (hA : A1) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : IsNormalThetaFunction E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • zv μ) = ee (-om E (zv μ) p) * θ p := by
  have hT : Tr E (zv μ) (Tr E (zv μ) θ) = θ := by
    rcases hθ.per μ with h | h <;> rw [h]
    · exact h
    · have : Tr E (zv μ) (-θ) = -Tr E (zv μ) θ := by funext x; simp [Tr]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (zv μ) (zv μ) θ
  have h0 : om E (zv μ) (zv μ) = 0 := by
    have := omegaForm_swap_eq_neg hθ.pol.skew (zv μ) (zv μ); linarith
  rw [hT, h0, zero_div, show ee 0 = 1 by unfold ee; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [Tr] at h3
  rw [omegaForm_add_left, show (om E (zv μ) p + om E (zv μ) p) / 2 = om E (zv μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, expChar_neg_mul_self, one_mul]

omit [Fintype ι] in
private lemma val_red (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((red N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [red]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma tr_fr_periodic (hA : A1) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : IsNormalThetaFunction E J θ) (N : ℕ) (hN : 0 < N) (a b ca cb : ι → ℤ) :
    Tr E (fr N (a + (2 * (N : ℤ) ^ 2) • ca)) θ (fr N (b + (2 * (N : ℤ) ^ 2) • cb)) =
      Tr E (fr N a) θ (fr N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      fr N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • zv u + (2 * N : ℝ) • zv c := by
    intro u c; funext i; simp [fr, zv]; field_simp
  have hf : ∀ u : ι → ℤ, fr N u = (N : ℝ)⁻¹ • zv u := by
    intro u; funext i; simp [fr, zv, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (ca i + cb i)
  have hμ : zv μ = (N : ℝ) • (zv ca + zv cb) := by funext i; simp [μ, zv]
  have harg : (N : ℝ)⁻¹ • zv b + (2 * N : ℝ) • zv cb + ((N : ℝ)⁻¹ • zv a + (2 * N : ℝ) • zv ca)
      = ((N : ℝ)⁻¹ • zv b + (N : ℝ)⁻¹ • zv a) + (2 : ℝ) • zv μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [Tr]
  rw [harg, theta_add_two hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← expChar_add_int _ (a ⬝ᵥ (E *ᵥ cb) + 2 * (N : ℤ) ^ 2 * (ca ⬝ᵥ (E *ᵥ cb))
    - ca ⬝ᵥ (E *ᵥ a) - cb ⬝ᵥ (E *ᵥ b) - cb ⬝ᵥ (E *ᵥ a))]
  rw [← expTwoPiI_add₈, hμ]
  congr 1
  simp only [omegaForm_add_left, omegaForm_add_right, omegaForm_smul_left, omegaForm_smul_right, omegaForm_intVecCast]
  push_cast
  field_simp
  ring

private lemma twistedTranslate_add_intVec {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : Tr E (zv a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : om E y (zv a) = k) :
    Tr E y θ (p + zv a) = s * ee (-om E (zv a) p / 2) * Tr E y θ p := by
  simp only [Tr]
  rw [add_right_comm, theta_add_intVec hs]
  have key : ee (om E y (p + zv a) / 2) * ee (-om E (zv a) (p + y) / 2)
      = ee (-om E (zv a) p / 2) * ee (om E y p / 2) := by
    conv_rhs => rw [← expTwoPiI_add₈, ← expChar_add_int _ k]
    rw [← expTwoPiI_add₈]; congr 1
    rw [omegaForm_add_right, omegaForm_add_right, omegaForm_swap_eq_neg hE (zv a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem C2a_of : A1 → C2a := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨ca, hca⟩ := val_red N hN a
    obtain ⟨cb, hcb⟩ := val_red N hN b
    have ea : (fun i => (((red N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • ca := by
      funext i; simp [hca i]
    have eb : (fun i => (((red N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • cb := by
      funext i; simp [hcb i]
    simp only [Phi]
    rw [ea, eb]
    exact tr_fr_periodic hA hθ N hN a b ca cb
  · rcases hθ.per a with h | h
    · refine ⟨1 * ee (-om E (zv a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact twistedTranslate_add_intVec hθ.pol.skew (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * ee (-om E (zv a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact twistedTranslate_add_intVec hθ.pol.skew (by rw [h, neg_one_smul]) p y k hk
  · have hEE : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.pol.uni
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix hEE
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, om E y (zv (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have hv : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = zv z := by
      funext j
      have hs : zv (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [zv, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [zv] at hz ⊢
      rw [← hz j]
      change _ = om E y (zv (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, omegaForm_smul_right]
      unfold om
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = zv (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = zv (vecMul z E⁻¹) := by
            rw [hv]; funext k; simp [zv, vecMul, dotProduct]
    have hN'' : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [fr]
    rw [← show (zv (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end MumfordTateComplexity
