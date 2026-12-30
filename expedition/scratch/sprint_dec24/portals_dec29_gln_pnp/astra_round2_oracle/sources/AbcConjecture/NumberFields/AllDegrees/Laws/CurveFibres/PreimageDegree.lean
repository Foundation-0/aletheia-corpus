import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace DegComap

variable (A : Host)

theorem permMatrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    bijectionMatrix A.F e * bijectionMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [bijectionMatrix, Ne.symm hk])
    (by simp)]
  simp [bijectionMatrix, Matrix.one_apply, eq_comm]

theorem map_permMatrix_top {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (bijectionMatrix A.F e) = ⊤ :=
  PP.Sub.map_top (permMatrix_mul_symm A e)

theorem deg_top_congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← map_permMatrix_top A e, A.dg.reindex e ⊤ (PP.Word.top ι)]

theorem deg_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← PP.Sub.oplus_top, A.dg.oplus _ _ (PP.Word.top ι) (PP.Word.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.deg_top
  rw [unit, add_zero]

theorem deg_top_fin (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_top_sum_unit, deg_top_congr A (Equiv.emptySum (Fin 0) Unit)]
    exact A.deg_top
  | succ n ih =>
    rw [← deg_top_congr A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      deg_top_sum_unit, ih]

theorem deg_top (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [deg_top_congr A (Fintype.equivFin ι), deg_top_fin]

theorem summable_tau {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toLeveledPartitionPartyModel.Word S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.tauAtE ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem natAbs_fromCols_neg_one_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : supNorm t ≤ N) (k : κ) (j : ι ⊕ κ) : (SectionHeight.gate t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [SectionHeight.gate, Matrix.one_apply, h] using hN
    · simp [SectionHeight.gate, h]

end DegComap

open DegComap in
theorem degComap (volume : VolumeBound) (graph : DegGraph) : DegComap := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toLeveledPartitionPartyModel.Word ((⊤ : A.M.Sub ι).oplus Λ) := PP.Word.oplus (PP.Word.top ι) hΛ
  have vol := volume A (SectionHeight.gate t) _ N hS (by omega) (natAbs_fromCols_neg_one_le hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).oplus Λ) ⊓ PP.Sub.comap (intCastMatrix₂ A.F (SectionHeight.gate t)) ⊥ =
      SectionHeight.graph (intCastMatrix₂ A.F t) Λ := by
    rw [SectionHeight.castM_gate_eq_gate_castM]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).oplus Λ) = A.dg.deg Λ := by
    rw [A.dg.oplus _ _ (PP.Word.top ι) hΛ, deg_top, zero_add]
  have rank : FiniteLengthSystem.lg (((⊤ : A.M.Sub ι).oplus Λ).map (intCastMatrix₂ A.F (SectionHeight.gate t))) ≤ Fintype.card κ :=
    (FiniteLengthSystem.length_mono₂ le_top).trans_eq (by rw [FiniteLengthSystem.length_top_eq, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.tauAtE ℓ (SectionHeight.gate t) ((⊤ : A.M.Sub ι).oplus Λ)).toReal ≤
      A.B.tau (SectionHeight.gate t) ((⊤ : A.M.Sub ι).oplus Λ) :=
    (summable_tau A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : mg (Fintype.card ι + Fintype.card κ) ≤ mg (Fintype.card ι + 2 * Fintype.card κ) := margin_mono₂ (by omega)
  rw [ker, split, sizes] at vol
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
