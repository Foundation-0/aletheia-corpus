module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.JetSurjectivity
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.Pencil

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev Line : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev Point : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def lineAt : Point p → OnePoint (ZMod p) → Line p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem lineAt_injective (x : Point p) : Function.Injective (lineAt x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [lineAt]

theorem sum_lineAt (f : Line p → ℝ) : ∑ x, ∑ t, f (lineAt x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, lineAt, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def lineFirstRowMatrix (l : Line p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => lineMat p x.1 x.2

theorem det_lineFirstRowMatrix_ne_zero (l : Line p) : (lineFirstRowMatrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [lineFirstRowMatrix]
  · induction j using OnePoint.rec <;> simp [lineFirstRowMatrix, lineMat, Matrix.det_fin_three]

variable (K) in
def frame : Point p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem det_frame (x : Point p) : (frame K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [frame, Matrix.det_fin_three]
  · simp [frame, Matrix.det_fin_three]

theorem line_frame (x : Point p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (lineFirstRowMatrix K (lineAt x t) 0) (frame K x) =
    ![c * nodeMat (rat p t) 0 0, c * nodeMat (rat p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [lineFirstRowMatrix, lineAt, frame, rat, nodeMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [lineFirstRowMatrix, lineMat, lineAt, frame, rat, nodeMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [lineFirstRowMatrix, lineMat, lineAt, frame, rat, nodeMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [lineFirstRowMatrix, lineMat, lineAt, frame, rat, nodeMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem exists_sep_lin {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem frame_apart (x y : Point p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (frame K x) 2 = 1 ∧ Matrix.vecMul l (frame K y) 2 = 0 := by
  refine exists_sep_lin ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [frame]
  · induction j using OnePoint.rec <;> simp [frame] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [frame] at h₁ h₂
  · simp_all [frame, Prod.ext_iff]

theorem lower [Infinite K] {z : Line p → M.F} {R : ℕ} (hz : ∀ l, IsIntegerLabel (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * ∑ l, firstBinomialMoment (z l) R - p * ∑ l, secondBinomialMoment (z l) R +
      ∑ x, secondBinomialMoment (hFin (allRationalNodes p K) (onRat p fun t => z (lineAt x t)) R OnePoint.infty) ((p + 1) * R) ≤
    lg (⨅ l, lineCond (lineFirstRowMatrix K l) (z l) R n : M.Sub (Mon n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (Point p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := exists_jet_inv (det_frame (K := K)) frame_apart q hn
  have key := sum_cokernel_colength_le (fun l => lineCond (lineFirstRowMatrix K l) (z l) R n) lineAt lineAt_injective
    (fun x => ternaryJetMatrix (frame K x) q n) S hS (fun x t => binCond (nodeMat (rat p t)) (z (lineAt x t)) R q)
    fun x t => map_lineCond_le (by rw [det_nodeMat]; exact one_ne_zero) (line_frame x t).choose_spec _ R q n
  have line : ∀ l, colength₂ (lineCond (lineFirstRowMatrix K l) (z l) R n) = (n + 1) * firstBinomialMoment (z l) R - secondBinomialMoment (z l) R := fun l =>
    length_top_sub_length_lineCond (det_lineFirstRowMatrix_ne_zero l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => cokernel_pencil_eq (fun t => hz (lineAt x t)) le_rfl, Finset.sum_sub_distrib,
    sum_lineAt fun l => secondBinomialMoment (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, colength₂, length_top_eq, card_Mon] at key
  linarith

end PlaneLowerBound
end AbcFoundations.JetTheory
