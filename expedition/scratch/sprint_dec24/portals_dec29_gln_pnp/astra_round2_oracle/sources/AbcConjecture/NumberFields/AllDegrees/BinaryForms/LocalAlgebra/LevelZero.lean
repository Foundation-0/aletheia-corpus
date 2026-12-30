import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.LevelZeroForms

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open MvPolynomial AbcNumberFields.DegreeFree.Form

namespace LevelZeroOne

theorem rename_aeval {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem letterEmb_numer (r : ℕ) : letterEmb r BinaryForm.Letter.numer = Letter.numer := rfl

theorem letterEmb_denom (r : ℕ) : letterEmb r BinaryForm.Letter.denom = Letter.denom := rfl

theorem letterEmb_bezoutA (r : ℕ) : letterEmb r BinaryForm.Letter.bezoutA = Letter.bezoutA := rfl

theorem letterEmb_bezoutB (r : ℕ) : letterEmb r BinaryForm.Letter.bezoutB = Letter.bezoutB := rfl

end LevelZeroOne

open LevelZeroOne in
theorem levelZeroOne : LevelZeroOne := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    AbcNumberFields.BinaryForm.AlgebraAtPrime.levelZeroForms K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => letterEmb r y.1) Q₁, rename (fun y => letterEmb r y.1) Q₂,
    rename (fun y => letterEmb r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : BinaryForm.Letter r × Fin 1 => letterEmb r y.1)) hQ
  simp only [AbcNumberFields.BinaryForm.AlgebraAtPrime.binFormAt, AbcNumberFields.BinaryForm.AlgebraAtPrime.bezoutAt, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, rename_aeval, letterEmb_numer, letterEmb_denom, letterEmb_bezoutA,
    letterEmb_bezoutB] at hR
  have hv : (fun i => rename (fun y : BinaryForm.Letter r × Fin 1 => letterEmb r y.1)
      (![X (BinaryForm.Letter.numer, 0), X (BinaryForm.Letter.denom, 0)] i)) =
      ![(X Letter.numer : MvPolynomial (Letter r) K), X Letter.denom] := by
    funext i
    fin_cases i <;> simp [letterEmb_numer, letterEmb_denom]
  rw [hv] at hR
  exact hR

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
