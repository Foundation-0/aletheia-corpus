module
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem changeTowers_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    changeTowers p K ι d n c ((uni p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (uni p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (uni p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [uni]
    simp [h0]
  · have hX : (uni p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : Var fun _ : ι × Fin d => n) := by
      simp [uni, hn]
      try rfl
    rw [hX, changeTowers, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem change_towers_bar : ChangeTowersBar := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, bar p (fun _ : ι × Fin d => n) K (X m) =
      (uni p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [bar, aeval_X]
  rw [hb, map_pow, changeTowers_coeff_zero, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, bar, aeval_C, algebraMap_eq, map_pow]

end AbcNumberFields
