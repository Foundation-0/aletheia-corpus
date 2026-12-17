/- Reading edition
Defines an explicit rational left inverse to the shift matrix with entries at most 1/Q.
Uses it with an entropy dimension estimate to show that shifting by Q lowers the Frobenius
score by about dim·log Q.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.L.LocalDefectsAndMatrixVolumeIdentities
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace ShiftMatrixScore

def inverseShiftEntry (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def inverseShiftMatrix (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => inverseShiftEntry Q i j

theorem inverseShift_mul_shift {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    inverseShiftMatrix Q e * LocalModels.shiftMatrix (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [inverseShiftMatrix, LocalModels.shiftMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => inverseShiftEntry Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold inverseShiftEntry
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem abs_inverseShift_le {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((inverseShiftMatrix (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQGeOne : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQGeOne
  simp only [inverseShiftMatrix, inverseShiftEntry]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem entropy_dim_bound (d e : ℕ) (hd : 1 ≤ d) :
    2 * sizeLogCost ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold sizeLogCost
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem frobeniusScore_shift_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.Generated S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.normalizedDegreeScore (S.map (LocalModels.shiftMatrix (1 : L) (-(Q : L)) e)) ≤
      h.normalizedDegreeScore S - FiniteRankModel.size2 S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have hCardPos : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast hCardPos
  have hQNeZero : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hInvQPos : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := LocalModels.shiftMatrix (1 : L) (-(Q : L)) e with hm
  have hMEq : m = (LocalModels.shiftMatrix (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [LocalModels.map_shiftMatrix]; simp [hm]
  set shiftMatO : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := LocalModels.shiftMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e with hAux30
  have hMEqToF : m = toF shiftMatO := by
    simp only [toF, hAux30]; rw [LocalModels.map_shiftMatrix]; simp [hm]
  have hShiftCast : shiftMatO = (LocalModels.shiftMatrix (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [LocalModels.map_shiftMatrix]; simp [hAux30]
  obtain ⟨sZ, hInverse⟩ := IntegralEvaluation.exists_left_inverse_shiftMatrix (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set invFactor := reg2 h.ω shiftMatO with hMBound4
  have hsplit : reg2 h.ω (sZ.map (Int.castRingHom (𝓞 L))) * invFactor = 1 := by
    rw [hMBound4, ← reg_mul, hShiftCast, ← Matrix.map_mul, hInverse, Matrix.map_one _ (map_zero _) (map_one _), reg_one]
  set M := reg2 h.b m with hM
  have hMFormula : M = intMatrixCast ℚ invFactor := by rw [hM, hMEqToF]; exact reg_toF_eq_map_intCast h.ω h.b h.b_eq shiftMatO
  set T := reg2 h.b ((inverseShiftMatrix (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have hTMulM : T * M = 1 := by
    rw [hT, hM, ← reg_mul, hMEq, ← Matrix.map_mul, inverseShift_mul_shift hQNeZero,
      Matrix.map_one _ (map_zero _) (map_one _), reg_one]
  have hTBound : entriesBoundedBy T (1 / (Q : ℝ)) := by
    intro p q
    have hTEntry : T p q = inverseShiftMatrix (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (inverseShiftMatrix (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := abs_inverseShift_le hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [hTEntry, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) hInvQPos.le
      _ = _ := mul_one _
  have hw1 := h.generated_e S hS
  have hAdmissibleMap : h.A.Generated ((h.e (Fin e) S).map M) := ArithmeticModel.generated_map M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.rationalVolume_mul_add_kernel hw1 T M
  rw [hTMulM, SubmoduleModel.Sub.comap_one, inf_bot_eq, h.deg.rationalVolume_one hw1,
    h.deg.rationalVolume_eq_zero_of_map_bot ArithmeticModel.generated_bot (SubmoduleModel.Sub.map_bot2 M)] at hmul
  have hDegFormula : h.deg.rationalVolume (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have hInfBot : h.e (Fin e) S ⊓ SubmoduleModel.Sub.comap2 M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc SubmoduleModel.Sub.comap2 M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ SubmoduleModel.Sub.comap2 M (SubmoduleModel.Sub.comap2 T ⊥) := SubmoduleModel.Sub.comap_mono2 M bot_le
        _ = ⊥ := by rw [SubmoduleModel.Sub.comap_comap2, hTMulM, SubmoduleModel.Sub.comap_one]
    rw [hMFormula, h.deg.rationalVolume_intMatrixCast hw1]
    unfold DegreeTheory.volume3
    simp only [ArithmeticModel.mapIntMatrix, ArithmeticModel.infKer]
    rw [← hMFormula, hInfBot, h.deg.deg_bot, MatrixAndDegreeTheory.tau_zero_of_left_inverse hsplit]
    ring
  have hle := h.deg.rationalVolume_le_of_entriesBoundedBy hAdmissibleMap hInvQPos hTBound
  rw [SubmoduleModel.Sub.map_map2, hTMulM, SubmoduleModel.Sub.map_one2, h.eqMap] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := entropy_dim_bound (Fintype.card h.D) e hCardPos
  unfold Ext.normalizedDegreeScore
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.rationalVolume ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end ShiftMatrixScore
end ZeroEstimates.Field
