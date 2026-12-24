/- Reading edition
Gives computable bounds for characterizing realizability of algebraic theta tables through
conditions on selected coordinates and finitely many table entries.
-/

import P.Periods.T.ThetaCertificateCorrespondences
import P.Periods.E.EncodedThetaValueTableRelations

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois diagonalEqualizer.K

theorem exists_computable_theta_table : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgNumbers) (y : ℕ → AlgNumbers)
    (ζ : AlgNumbers) (e : AlgNumbers →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g j) (secondTorsionDigit M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), CellAssignment Ω ∧ κ ≠ 0 ∧ ∀ (l : LayeredIndex (Fin g) (N * M)) (b : LayeredIndex (Fin g) N),
        trivialAbelianVariety N Ω (scaledShiftPoint M (up l)) b = κ * e (W (torsionPairIndex l) (torsionPairIndex b))) ↔
      ((HoldsOnEveryCoset fun b => y (clampIndex g M b) ≠ 0) ∧ SatisfiesThetaRelations ζ (D (g + M)) (T (g + M)) fun b => y (clampIndex g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, ThetaTableEntryRelation g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := exists_computable_relation_degree
  obtain ⟨A, hA, -, hABound⟩ := IsFormulaDefinable.vanishing_of_bounded_relations
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ hNormOne10 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : LayeredIndex (Fin g) M) : thetaChar Ω (Torsion5.withTensor (Torsion5.hpq2 c)) = thetaNullValue M Ω c :=
    congrArg _ (by ext <;> simp [point2, Torsion5.withTensor, Torsion5.hpq2])
  have rule {κ} (hKappaNe6 : κ ≠ 0) (L B) :
      ThetaTableEntryRelation g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ ThetaTableEntryRelation g N M ζ W L B := by
    simp only [ThetaTableEntryRelation]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' hKappaNe6, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, hKappaNe6, w⟩ => ?_, fun ⟨⟨hOmegaMem, hKappaSpec⟩, w⟩ => ?_⟩
  · have col (r : LayeredIndex (Fin g) M) : thetaNullValue M Ω r = κ * e (W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g (torsionPairIndex r))
        (secondTorsionDigit M g (torsionPairIndex r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [theta_const_eq_translate h, translateWitt, show point2 (0 : LayeredIndex (Fin g) N) = 0 by ext <;> simp [point2], ← encode_digits_eq_torsion_pair_index (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (torsion_pair_index_digits r),
        ← encode_digits_eq_torsion_pair_index (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (thetaChar Ω) (torsionPoint_eq_inv_smul r)).trans (.trans (b := thetaChar Ω (scaledShiftPoint M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, encodeTorsionDigits, ex] using this
    have v (r : LayeredIndex (Fin g) M) : thetaChar Ω (Torsion5.withTensor (Torsion5.hpq2 r)) = κ * e (y (clampIndex g M r)) := by
      rw [val, hy _ (clampIndex g M r).2]
      exact col r
    refine ⟨⟨fun b => (IsFormulaDefinable.thetaNull_torsion_nonvanishing (hNormOne10.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := hABound g M l (.trans (by decide) (hNormOne10.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, diagonalEqualizer.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [IsFormulaDefinable.thetaNullVector, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => hKappaNe6))
    · obtain ⟨l, hl⟩ := (clampIndex g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (clampIndex g N).surjective ⟨B, hB⟩
      obtain rfl : torsionPairIndex l = L := congrArg Fin.val hl
      obtain rfl : torsionPairIndex b = B := congrArg Fin.val hb
      exact (rule hKappaNe6 _ _).1 (z ▸ (table_relation_iff_theta_value hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, hKappaNe6, h, v⟩ := null g M AlgNumbers e ζ z (hNormOne10.trans hM) M₀ _ hOmegaMem fun l le x hx => hKappaSpec l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, hKappaNe6, fun l b => (table_relation_iff_theta_value (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (clampIndex g M r).2)))) l b).1 (z ▸ (rule hKappaNe6 _ _).2 (w _ (clampIndex g _ l).2 _ (clampIndex g _ b).2))⟩

theorem IsThetaValueTable2.exists_period_matrix_of_lattice {ζ : AlgNumbers} {g N M : ℕ} {w : LayeredIndex (Fin g) (N * M) → LayeredIndex (Fin g) N → AlgNumbers}
    (h : IsThetaValueTable2 ζ (M := M) w) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ N) (hM : N ∣ M) {e : AlgNumbers →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), CellAssignment Ω ∧ κ ≠ 0 ∧ ∀ l b, trivialAbelianVariety N Ω (scaledShiftPoint M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := exists_computable_theta_table
  obtain ⟨e', Ω, κ, hSpec, k⟩ := h
  have inj (s : ℕ) : Function.Injective (torsionPairIndex : LayeredIndex (Fin g) s → ℕ) :=
    Fin.val_injective.comp (clampIndex g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → AlgNumbers, ∀ l b, w l b = W (torsionPairIndex l) (torsionPairIndex b) :=
    ⟨Function.extend torsionPairIndex (fun l => Function.extend torsionPairIndex (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ hNormOne10 hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ hNormOne10 hM hSpec fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end PeriodLatticeRealization
