import AbcConjecture.NumberFields.FieldSide.LetterMap

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality MvPolynomial
open AbcFoundations.WittJets.PrimeClasses (ex)

namespace PointElementBounds
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r)

theorem M₁_cast : (R.M₁ : 𝓞 F) = (R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.na * R.nb * R.nc := by
  simp only [M₁]; push_cast; ring

theorem μ_cast : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem kA : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have ea : (R.na : 𝓞 F) * R.a = R.U * R.a₂ := R.ea
  have hz : R.ζ ^ r * R.α ^ r = (R.sa : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [M₁_cast]; simp only [a₁]
  linear_combination (R.U * (R.sb : 𝓞 F) ^ r * R.nb * R.nc * R.a₂) * hz -
    ((R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.nb * R.nc) * ea

theorem kB : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have eb : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.eb
  have hx : R.ξ ^ r * R.β ^ r = (R.sb : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [M₁_cast]; simp only [b₁]
  linear_combination (R.V * (R.sa : 𝓞 F) ^ r * R.na * R.nc * R.b₂) * hx -
    ((R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.na * R.nc) * eb

theorem kC : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have ec : (R.nc : 𝓞 F) * R.c = R.W * R.c₂ := R.ec
  rw [M₁_cast]; simp only [c₁]
  linear_combination -((R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.na * R.nb) * ec

end PointElementBounds

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r)

theorem letterMap_alpha : letterMap R FieldLetter.al = R.α := rfl
theorem letterMap_beta : letterMap R FieldLetter.be = R.β := rfl
theorem zOf_a0 : letterMap R FieldLetter.a0 = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem zOf_b0 : letterMap R FieldLetter.b0 = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem zOf_a : letterMap R FieldLetter.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem zOf_b : letterMap R FieldLetter.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem zOf_c : letterMap R FieldLetter.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem zOf_m : letterMap R FieldLetter.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem zOf_s : letterMap R FieldLetter.s = R.t₀ := rfl
theorem zOf_t : letterMap R FieldLetter.t = R.s₀ + R.t₀ := rfl
theorem zOf_psi : letterMap R FieldLetter.psi = R.φ := rfl
theorem zOf_q0 : letterMap R (FieldLetter.q 0) = R.t' * R.c₁ := rfl
theorem zOf_q1 : letterMap R (FieldLetter.q 1) = R.s' * R.c₁ := rfl
theorem zOf_q2 : letterMap R (FieldLetter.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_letterMap_pw_zero : aeval (letterMap R) (pw r 0) = R.U := by
  simp only [pw, map_prod, map_pow, aeval_X]; rfl
theorem aeval_letterMap_pw_one : aeval (letterMap R) (pw r 1) = R.V := by
  simp only [pw, map_prod, map_pow, aeval_X]; rfl
theorem aeval_letterMap_pw_two : aeval (letterMap R) (pw r 2) = R.W := by
  simp only [pw, map_prod, map_pow, aeval_X]; rfl
theorem ev_gain : aeval (letterMap R) (gain r) = R.φ := by
  simp only [gain, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_letterMap_rel_zero : aeval (letterMap R) (rel r 0) = 0 := by
  have e : rel r 0 = X FieldLetter.a0 - pw r 0 * (pw r 2 * X (FieldLetter.q 1) + X FieldLetter.be ^ r * pw r 1 * X (FieldLetter.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_letterMap_pw_zero, aeval_letterMap_pw_one, aeval_letterMap_pw_two, zOf_a0, zOf_q1,
    zOf_q2, letterMap_beta, PointElementBounds.s', PointElementBounds.t']
  linear_combination (R.U * R.a₁) * R.μ_cast - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.eM -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.kC + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.kB

theorem aeval_letterMap_rel_one : aeval (letterMap R) (rel r 1) = 0 := by
  have e : rel r 1 = X FieldLetter.b0 - pw r 1 * (pw r 2 * X (FieldLetter.q 0) - X FieldLetter.al ^ r * pw r 0 * X (FieldLetter.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_letterMap_pw_zero, aeval_letterMap_pw_one, aeval_letterMap_pw_two, zOf_b0, zOf_q0,
    zOf_q2, letterMap_alpha, PointElementBounds.s', PointElementBounds.t']
  linear_combination (R.V * R.b₁) * R.μ_cast - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.eM -
    (R.V * R.t₀ * R.b₁) * R.kC + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.kA

theorem aeval_letterMap_rel_two : aeval (letterMap R) (rel r 2) = 0 := by
  have e : rel r 2 = X FieldLetter.a - X FieldLetter.al ^ r * X FieldLetter.a0 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, zOf_a, letterMap_alpha, zOf_a0]
  linear_combination (-(R.μ : 𝓞 F)) * R.kA

theorem aeval_letterMap_rel_three : aeval (letterMap R) (rel r 3) = 0 := by
  have e : rel r 3 = X FieldLetter.b - X FieldLetter.be ^ r * X FieldLetter.b0 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, zOf_b, letterMap_beta, zOf_b0]
  linear_combination (-(R.μ : 𝓞 F)) * R.kB

theorem aeval_letterMap_rel_four : aeval (letterMap R) (rel r 4) = 0 := by
  have e : rel r 4 = X FieldLetter.c - (X FieldLetter.a + X FieldLetter.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, zOf_a, zOf_b, zOf_c]
  ring

theorem aeval_letterMap_rel_five : aeval (letterMap R) (rel r 5) = 0 := by
  have e : rel r 5 = X FieldLetter.m - (X FieldLetter.s * X FieldLetter.b + X FieldLetter.t * X FieldLetter.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, zOf_m, zOf_s, zOf_t, zOf_a, zOf_b]
  linear_combination (R.μ : 𝓞 F) * R.μ_cast - ((R.μ : 𝓞 F) * R.M₁) * R.eM

theorem aeval_letterMap_rel_six : aeval (letterMap R) (rel r 6) = 0 := by
  have e : rel r 6 = X FieldLetter.psi - gain r := rfl
  rw [e]
  simp only [map_sub, aeval_X, zOf_psi, ev_gain, sub_self]

end

theorem letterRelations : LetterRelations := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_letterMap_rel_zero R, aeval_letterMap_rel_one R, aeval_letterMap_rel_two R, aeval_letterMap_rel_three R, aeval_letterMap_rel_four R, aeval_letterMap_rel_five R, aeval_letterMap_rel_six R]

end AbcNumberFields.F
