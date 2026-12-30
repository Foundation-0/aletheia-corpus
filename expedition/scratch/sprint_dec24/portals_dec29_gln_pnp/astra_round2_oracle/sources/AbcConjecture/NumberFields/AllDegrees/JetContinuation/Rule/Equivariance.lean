import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.LawsStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace RuleEquivariant

variable {p : ℕ} [Fact p.Prime]

theorem moveVariables_mul {Γ : Type} (a b : GG) (Z : NameSampleSpace → Γ) : variableMap₂ (a * b) Z = variableMap₂ a (variableMap₂ b Z) :=
  rfl

theorem moveVec_one {m : ℕ} (v : WittVec p) : moveVec (1 : FinitaryGLZModPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : Witt p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold moveVec
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [liftVec, eA, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem rowVec_zero {A : Type} [Fintype A] (r : A → Witt p) : rowVec r 0 = 0 := by
  simp [rowVec, Finsupp.finsetSum_apply, nameOf]

theorem rowVec_name {A : Type} [Fintype A] (r : A → Witt p) (k : A) : rowVec r (nameOf A k) = r k := by
  simp only [rowVec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((nameOf A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem exists_name_of_rowVec_ne_zero {A : Type} [Fintype A] (r : A → Witt p) (l : ℕ) (h : rowVec r l ≠ 0) :
    ∃ k, nameOf A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [rowVec, Finsupp.finsetSum_apply, hl]

theorem rowVec_unimodular {A σ : Type} [Fintype A] {w : Matrix σ A (Witt p)} (hw : IsFrame w) (α : σ) :
    (rowVec (w α)).Unimodular := by
  have hne : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  exact ⟨nameOf A l, by rw [rowVec_name]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end RuleEquivariant

open RuleEquivariant in
theorem ruleEqui : RuleEquivariant := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZ hw
  have hZ' : Unif (fun ω α => variableMap₂ g (fun ω α => Z α ω) ω α) := hZ.variableMap₃ g
  have line : ∀ α (j : Fin (m + 1)), (g * carrier m Z) • homFiltration R.hφ (R.Λ.line (rowVec (w α)) ((j : ℕ) + 1)) =
      carrier m (fun α => variableMap₂ g (Z α)) • homFiltration R.hφ (R.Λ.line (rowVec (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (carrier m fun α => variableMap₂ g (Z α)) (g * carrier m Z) 1 (rowVec (w α))
      ((j : ℕ) + 1) (rowVec_zero _) (rowVec_unimodular hw α) (by omega) rfl (mv_one _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_name_of_rowVec_ne_zero _ l hl
        rw [moveVariables_mul, hC p m Z hZ k]
        exact (hC p m (fun α => variableMap₂ g (Z α)) hZ' k).symm)
    rwa [moveVec_one] at key
  unfold ruleOf
  rw [smul_smul, JetTheory.renaming_smul_finsetBoxSum, JetTheory.renaming_smul_finsetBoxSum]
  congr 1
  funext α
  rw [JetTheory.renaming_smul_finsetBoxSum, JetTheory.renaming_smul_finsetBoxSum]
  congr 1
  funext j
  rw [smul_comm (g * carrier m Z), smul_comm (carrier m _), line α j]

end AbcNumberFields.DegreeFree.Continued
