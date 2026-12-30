module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace AbcFoundations.JetTheory.FrameAlgebra

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def wedge (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem wedge_rep_eq_zero {s t : OnePoint K} : wedge (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [wedge, sub_eq_zero]

theorem wedge_smul_left (r : K) (x y : Fin 2 → K) : wedge (r • x) y = r * wedge x y := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul]
  ring

theorem wedge_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    wedge (M *ᵥ x) (M *ᵥ y) = M.det * wedge x y := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem mulVec_rep (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem smul_eq_of_mulVec {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := mulVec_rep γ c
  have hw : wedge (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, wedge_smul_left]
    simp [wedge, mul_comm]
  rw [wedge_smul_left] at hw
  exact wedge_rep_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem exists_std_triple {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : wedge (rep s) (rep t) ≠ 0 := fun h => h₁ (wedge_rep_eq_zero.1 h)
  have ha : wedge (rep u) (rep t) ≠ 0 := fun h => h₃ (wedge_rep_eq_zero.1 h).symm
  have hb : wedge (rep s) (rep u) ≠ 0 := fun h => h₂ (wedge_rep_eq_zero.1 h)
  set a := wedge (rep u) (rep t) with ha'
  set b := wedge (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have hdet : M.det ≠ 0 := by
    have : M.det = a * b * wedge (rep s) (rep t) := by
      simp only [M, det_fin_two_of, wedge]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hdet, smul_eq_of_mulVec (r := a) ?_,
    smul_eq_of_mulVec (r := b) ?_, smul_eq_of_mulVec (r := wedge (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', wedge] <;> ring

theorem exists_triple {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := exists_std_triple h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := exists_std_triple h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end AbcFoundations.JetTheory.FrameAlgebra
