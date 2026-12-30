module

public import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.Pair
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.Add
open HCone JetTheory ShiftOrder
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def turn (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem isNormalPoint_smul₂ {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (c : ℝ≥0) : IsNormalPoint fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.inN E hE).smul c⟩

variable [W.IsDense] {x y : (NameSampleSpace → Γ) → W.M.F}
theorem condProj_box_eq_meet_box_meet (hx : IsNormalPoint x) (hy : IsNormalPoint y) (c : ℝ≥0) (hx' : IsNormalPoint (meet W c x)) (hy' : IsNormalPoint (meet W c y))
    {E E' V V' : NameSampleSpace → Γ} (h : Unif (pair (pair E E') (pair V V'))) :
    prZ (pair E V) ((x E' ⊞₂ c • FZ W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • FZ W fun ω => V ω + V' ω)) =
      meet W c x E ⊞₂ meet W c y V := by
  obtain ⟨u, u', ind⟩ := unif_pair_iff.1 h
  have hF : IsNormalPoint fun E : NameSampleSpace → Γ => c • FZ W E := isNormalPoint_smul₂ isNormalPoint_FZ c
  have fix : ∀ {z : (NameSampleSpace → Γ) → W.M.F} {A A' : NameSampleSpace → Γ}, Eqv z → Unif (pair A A') →
      Fix (pair A A') (z A' ⊞₂ c • FZ W fun ω => A ω + A' ω) := fun hz hA =>
    ((eqv_two hz hF.eqv).comp (balanced_equiv (turn Γ).toEquiv)).fix hA
  have near := dist_proj_pair_box_sq_le_of_variables ind (funOf_fst E E') (funOf_fst V V') (fix hx.eqv u) (fix hy.eqv u')
    (normal_box_of_unif_pair hx hF (u.add_fun id).swap) (meet_eq hx.eqv c u ▸ hx'.inN E u.fst)
  rw [← meet_eq hx.eqv c u, ← meet_eq hy.eqv c u', (inInvariantPolarCone_iff _).1 (hy'.inN V u'.fst), nrm_zero, mul_zero] at near
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm near (sq_nonneg _)))

theorem le_meet (hx : IsNormalPoint x) (hy : IsNormalPoint y) (c : ℝ≥0) (hx' : IsNormalPoint (meet W c x)) (hy' : IsNormalPoint (meet W c y))
    (h : ShiftLe x y) : ShiftLe (meet W c x) (meet W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := exists_indep (Γ × Γ) hE.1
  have all : Unif (pair (pair E fun ω => (B ω).1) (pair V fun ω => (B ω).2)) :=
    unif_cross (unif_pair_iff.2 ⟨hE, (hB :), ind.symm⟩ : Unif (pair (pair E V) B))
  have moved : Unif (pair (pair (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (pair V fun ω => (B ω).2)) :=
    all.add_fun id
  have hF : IsNormalPoint fun E : NameSampleSpace → Γ => c • FZ W E := isNormalPoint_smul₂ isNormalPoint_FZ c
  rw [← condProj_box_eq_meet_box_meet hx hy c hx' hy' all, ← condProj_box_eq_meet_box_meet hx hy c hx' hy' moved, condProj_pair_shear]
  have fixed := le_equiv (turn Γ) (le_two hx hF hy.eqv hF.eqv h (varFiltration_le_self.smul c)) _ _ all
  exact congrArg (prZ (pair E V)) fixed

end AbcFoundations.WittJets.Add
