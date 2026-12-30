import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.ReductionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace RedSupInf

theorem intMatrixCast_fromCols_one (K : Type) [CommRing K] :
    intCastMatrix₂ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem tauAtE_ne_top (A : Host) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.Word U) (h' : A.Word U') :
    A.B.tauAtE P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U') (PP.Word.oplus h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem tauAtE_eq (A : Host) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.tauAtE P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U') =
      (A.B.pl P).T.rel (A.B.bar P (U ⊔ U')) (A.B.bar P U ⊔ A.B.bar P U') := by
  rw [ArithOver.tauAtE, intMatrixCast_fromCols_one, PP.Sub.map_fromCols, A.B.bar_oplus, PP.Sub.map_fromCols]
  simp only [PP.Sub.map_one]

theorem d1_sup_eq (A : Host) (P : A.FieldPair) (U U' : A.M.Sub Unit) :
    ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') =
      ((A.res P).M.rel (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U')).toReal := by
  have le : A.red P U ⊔ A.red P U' ≤ A.red P (U ⊔ U') := (A.red P).mono.le_map_sup U U'
  rw [FiniteLengthSystem.d1_of_le le, FiniteLengthSystem.toReal_rel_of_le le]

theorem d1_inf_eq (A : Host) (P : A.FieldPair) (U U' : A.M.Sub Unit) :
    ValLat.d1 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') =
      ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') := by
  have le₁ : A.red P U ⊔ A.red P U' ≤ A.red P (U ⊔ U') := (A.red P).mono.le_map_sup U U'
  have le₂ : A.red P (U ⊓ U') ≤ A.red P U ⊓ A.red P U' := (A.red P).mono.map_inf_le U U'
  rw [ValLat.d1_comm, FiniteLengthSystem.d1_of_le le₁, FiniteLengthSystem.d1_of_le le₂]
  have above := ValLat.modular U U'
  have below := ValLat.modular (A.red P U) (A.red P U')
  simp only [FiniteLengthSystem.val_eq_length, A.reduction_length] at above below ⊢
  linarith

theorem sum_le (A : Host) {U U' : A.M.Sub Unit} (h : A.Word U) (h' : A.Word U') (P : Nat.Primes)
    (s : Finset (A.O →+* Witt P)) :
    ∑ τ ∈ s, ValLat.d1 (A.red ⟨P, τ⟩ (U ⊔ U')) (A.red ⟨P, τ⟩ U ⊔ A.red ⟨P, τ⟩ U') ≤ A.dim * A.B.supDef P U U' := by
  have bound := A.B.red_map P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U')
  have fin := tauAtE_ne_top A P h h'
  rw [← ArithOver.tauAtE] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteLengthSystem.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    tauAtE_eq] at real
  simp only [intMatrixCast_fromCols_one, PP.Sub.map_fromCols, A.B.red_oplus, PP.Sub.map_one] at real
  rw [Finset.sum_congr rfl fun τ _ => d1_sup_eq A ⟨P, τ⟩ U U']
  exact real

end RedSupInf

open RedSupInf in
theorem redSupInf : RedSupInf := by
  intro A U U' h h'
  have sup : A.Below (fun P => ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U')) (fun ℓ => A.B.supDef ℓ U U') :=
    ⟨fun P => by simp only [d1_sup_eq]; exact ENNReal.toReal_nonneg, sum_le A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [d1_inf_eq] using sup

end AbcNumberFields.DegreeFree.Laws.Box
