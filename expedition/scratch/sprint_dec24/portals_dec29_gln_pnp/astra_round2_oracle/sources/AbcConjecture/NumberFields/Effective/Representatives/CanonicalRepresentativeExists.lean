import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.ExistsK
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem existsK_of : ExistsK_of := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSum, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZ hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y (⌈(a x : ℝ) * S.ρL⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.aL) ∧
      ∀ P ∈ S.W, ∀ E, HatAt ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single x (a x))) ≤ a x * (S.eL + S.fano (S.πL + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZ x.1).1 (hZ x.1).2 hπ
  choose y fy ly Dy ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.Rm := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, labY, hY⟩ := exists_isSum d y S.hA (r := r) S.one_le fy (fun x => (ly x).of_le (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at labY
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.Rm : ℝ) ^ 2) ≤ htK S z a := by
    rw [Finset.card_univ, htK]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => Dy x
    linarith
  have hY0 := d.D_nonneg hY.fin
  have hM := hSum S err (htK S z a) S.η hY.err_nonneg S.η_pos fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, labY, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have herr := hgood P hP hPB
  have hz := S.isZeta P hP
  have f0 : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) f0
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have hterm : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.fano (S.πL + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.Rm : ℝ) * err P) ≤ S.tr :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left herr (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have red' : dist (A.reduceFiltration P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.Rm : ℝ) * err P) := red
  rw [Finset.card_univ] at red'
  calc dist (A.reduceFiltration P Y) (S.ζ P E a) ≤ _ := red'
    _ ≤ _ := add_le_add hterm hcs
    _ = _ := by ring

end AbcNumberFields.E.Rep.RepresentativeProofs.ExistsK
