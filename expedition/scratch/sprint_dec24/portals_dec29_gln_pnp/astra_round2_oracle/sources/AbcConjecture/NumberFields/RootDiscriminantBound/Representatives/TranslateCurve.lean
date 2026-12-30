import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.Fiber.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

namespace CurveOfTranslatesRep

variable {A : Host} {n : ℕ} {K : Ctx A n}

theorem sqrt_errors_le (hK : K.Nums) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.er 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.er 60 / 3 := by
  obtain ⟨hkQ, -⟩ := hK.nodes
  obtain ⟨hρQ, hρ₁, -, hρe⟩ := hK.slim
  have hQ := hK.Q_ge'
  have hq60 := hK.pow_pos' 60
  have hkQ' : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hkQ
  have hk1 : (1 : ℝ) ≤ K.k := (hK.one_le_pow 122).trans hkQ'
  have he := hK.geomScale_pos 60
  have hρ0 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.er 60 ^ 2 := by
    have h6 := Real.sq_sqrt hρ0
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.η_pos
  have hη1 := hK.eta_le_one
  have hkE : 0 ≤ K.k * K.er 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hkE, ?_⟩, Real.sqrt_le_iff.2 ⟨hkE, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.er 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hlam : K.lam = (K.Q : ℝ) ^ 60 * K.er 60 := by
      rw [hK.pow_mul_geomScale (a := 60) (i := 0) (j := 60) rfl, Ctx.Nums.geomScale_zero]
    have hnk := hK.n_mul_kap_le
    rw [hlam] at hnk
    have e122 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hQ2 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hE2 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.er 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.er 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.er 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.er 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.er 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.er 60 ^ 2 := by rw [e122]
        _ ≤ K.k * K.er 60 ^ 2 := by gcongr
    have hk0 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.er 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.er 60 / 3) ^ 2 := by ring

theorem lost_le (hK : K.Nums) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, hkρ, -, -, -, -, -, hρJ⟩ := hK.nodes
  have hkρ' : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast hkρ
  push_cast at hkρ'
  have hη := K.S.η_pos
  have hη1 := hK.eta_le_one
  have hD := hK.D₀_pos
  have hJD := hK.low.2.2.1
  have hlost := hK.lost.2.2
  have hQ20 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.mul_pow_le (i := 0) (j := 20) (by norm_num)
  have hρ0 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.mu_nonneg
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hρQ, hρ₁, -⟩ := hK.slim
      exact_mod_cast le_trans hρ₁ (le_trans (Nat.le_mul_of_pos_left _ (hK.nat_one_le_pow 45)) hρQ)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hρD : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hQ20 (mul_nonneg hρ0 hD.le)).trans hlost
  have hημ : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hη1
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hJ := hK.J_pos
      nlinarith
    nlinarith
  linarith

end CurveOfTranslatesRep

open CurveOfTranslatesRep in
theorem curveRpOf : TranslateCurveRepOf := by
  intro most _ moves fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hne hil hinj hNle hslim
    hrep hframe hmv
  obtain ⟨hfin, hlab, hDy⟩ := hslim
  obtain ⟨hkQ, hkρ, hkD, hpmin, -, hmarg, hρJ2, hρJ⟩ := hK.nodes
  have hk1 : 1 ≤ K.k := le_trans (hK.nat_one_le_pow 122) hkQ
  have hzD : ∀ v, A.D (g v • y) = A.D y := fun v => A.D_mv (g v) hfin
  obtain ⟨C⟩ := K.S.laws.curve.exist K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNle hk1
    fun v => ⟨hfin.mv (g v), TameOperations.intLab_mv hlab (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hzD]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hJ := hK.one_le_J
  have hD₀ := hK.D₀_pos
  have hJD := hK.low.2.2.1
  have hρ1 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.one_le_rho
  have hkρ' : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hkρ
  have hkρ0 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hkD' : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hDy (Nat.cast_nonneg _)).trans hkD
  have hecke_le₂ : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hρQ, hρ₁, -⟩ := hK.slim
      exact_mod_cast le_trans hρ₁ (le_trans (Nat.le_mul_of_pos_left _ (hK.nat_one_le_pow 45)) hρQ)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.laws.curve.height C s hsN
    refine ⟨hf, hl.mono (hkρ.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * lh s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hkρ0 hkρ' 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * fieldLoss A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hρρ : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJ0 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hρρ hJ0]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (hρ1.trans hρρ) hJ0]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hall : K.S.Most ((1 : ℕ) * K.μ) fun P => FrameAt P w' ∧ ∀ v, K.S.RepAt P Z
        (shearO (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.O)) w') a (g v • y) (K.er 60)
          ((99 : ℕ) * K.π) :=
      (most K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (moves K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (hmv v).1 (hmv v).2⟩
    have hinj2 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl
    have hmass : ∑ _β : Unit, (mass n K.S.κ (fun j => a (α, j)) - mass n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (AbcNumberFields.E.Fiber.fiberLemmas.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.κ_nonneg hil).2
    have hX : ∑ v, A.D (g v • y) + curveMargin K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : lh s + K.k + 1 ≤ 5 * K.J := by linarith
    have hrep' := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.er 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hinj2 (fun _ => hil) hmass hsN hpmin hX hT
      hall
    obtain ⟨hη₁, hη₂⟩ := sqrt_errors_le hK
    have hm := lost_le hK
    refine (most K.S).mono hrep' ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.er 60 := mul_nonneg (Nat.cast_nonneg _) (hK.geomScale_pos 60).le
      linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
