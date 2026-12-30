module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.LiftSum
open HCone

variable {A : Arith} (d : Degree A) {y z : A.M.F}

theorem exists_round_smul (fy : A.Fin' y) {r : ℝ} (hy : y.Within r) (t : ℝ≥0) :
    ∃ y', A.Fin' y' ∧ HarderNarasimhan.IsIntegerLabel y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_round (fy.smul t) one_pos
  refine ⟨((t • y).round 1 θ one_pos).addConst (-θ), ((fy.smul t).round θ one_pos).addConst _,
    TameOperations.intLab_round (hy.smul t) hθ, ?_, ?_⟩
  · rw [TameOperations.D_addConst, ← d.D_smul t 0 y, Fil.addConst_zero]
    exact hD
  · have shift := Fil.dist_addConst_self (TameOperations.mass_one A) ((t • y).round 1 θ one_pos) (-θ)
    have round := Fil.dist_round (θ := θ) one_pos (t • y)
    rw [TameOperations.mass_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).round 1 θ one_pos).addConst (-θ)) ((t • y).round 1 θ one_pos) (t • y), hθ.2]

theorem D_box_add_col {C : ℝ} (hA : d.HeightLaws C) {r : ℕ} (hr : 1 ≤ r) (fy : A.Fin' y) (fz : A.Fin' z)
    (hy : HarderNarasimhan.IsIntegerLabel y r) (hz : HarderNarasimhan.IsIntegerLabel z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.col P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := mesh_iff_intLab.2 hy
  have mz := mesh_iff_intLab.2 hz
  have box := hA.box y z 1 r one_pos hr' fy fz my mz
  have part := (d.summable_col one_pos fy fz my mz).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (Arith.col_nonneg ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have margin := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [Degree.colInf, div_one] at box
  simp only [mul_comm (A.col _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure IsSum (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.Fin' Y
  mean : Y.mean = ∑ l ∈ s, (y l).mean
  err_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.reduceFiltration P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.reduceFiltration P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem exists_isSum {C : ℝ} (hA : d.HeightLaws C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.Fin' (y l))
    (lab : ∀ l, HarderNarasimhan.IsIntegerLabel (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, HarderNarasimhan.IsIntegerLabel Y (s.card * r) ∧ IsSum d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, HarderNarasimhan.IsIntegerLabel.zero.of_le (Nat.zero_le _), .zero, by simp [Fil.mean_zero], fun _ => le_rfl,
      fun T => by simp [d.D_zero], fun P W _ f a f₀ _ => ?_⟩
    have : A.reduceFiltration P 0 = 0 := by simpa using Arith.reduceFil_smul P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, labY, h⟩ := ih (by omega)
    have lab₁ : HarderNarasimhan.IsIntegerLabel (y l) ρ := (lab l).of_le (by omega)
    have lab₂ : HarderNarasimhan.IsIntegerLabel Y ρ := labY.of_le (by omega)
    have col := fun P => Arith.col_nonneg P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.col P (y l) Y + err P, ((lab l).box_mesh labY).of_le ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.err_nonneg P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [Fil.mean_box, h.mean, Finset.sum_cons]
    · have step := D_box_add_col d hA hρ (fin l) h.fin lab₁ lab₂ T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.red_box one_pos (fin l) h.fin (mesh_iff_intLab.2 lab₁) (mesh_iff_intLab.2 lab₂) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.col P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.col P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.err_nonneg P)))
      have old := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := dist_box (A.reduceFiltration P (y l)) (A.reduceFiltration P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have tri := dist_triangle (A.reduceFiltration P (y l ⊞₂ Y)) (A.reduceFiltration P (y l) ⊞₂ A.reduceFiltration P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end AbcFoundations.Heights.LiftSum
