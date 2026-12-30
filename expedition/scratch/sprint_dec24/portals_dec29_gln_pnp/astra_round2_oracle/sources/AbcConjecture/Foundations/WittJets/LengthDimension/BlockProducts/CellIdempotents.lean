module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Subquotient
public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.BlockOperators

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open AbcFoundations.JetTheory

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {κ : ℝ}

namespace Geo
variable (X : Geo p Ω j κ) {E : Set (Lv B)}

theorem e_idem (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.e_spec.2.1 E E hE hE, Set.inter_self]

theorem im_e (hE : MeasurableSet E) : im (X.e E) = X.C.cell E := X.e_spec.2.2.2.1 E hE

theorem im_one_sub_e (hE : MeasurableSet E) : im (1 - X.e E) = X.C.cell Eᶜ := by
  rw [← X.e_spec.1, ← Set.union_compl_self E, X.e_spec.2.2.1 E _ hE hE.compl disjoint_compl_right,
    add_sub_cancel_left, X.im_e hE.compl]

theorem commute_e (hE : MeasurableSet E) {φ : End Ω} (h : Stab φ (X.C.cell E)) (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute_of_stab (X.e_idem hE) (X.im_e hE ▸ h) (X.im_one_sub_e hE ▸ h')

theorem e_eq_cfn_indicator (hE : MeasurableSet E) : X.e E = cfn X.C (E.indicator 1) := by
  have im_ind : ∀ F : Set (Lv B), MeasurableSet F → im (cfn X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [im_cellCalculus (.indicator hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl : 1 - cfn X.C (E.indicator 1) = cfn X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← cellCalculus_add (.indicator hE.compl) (.indicator hE), Set.indicator_compl_add_self, cellFunction_one]
  refine PP.idem_unique (X.e_idem hE) ?_ ((X.im_e hE).trans (im_ind E hE).symm) ?_
  · rw [← cellCalculus_mul (.indicator hE) (.indicator hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.im_one_sub_e hE).trans (im_ind _ hE.compl).symm

theorem e_list_inter {σ : Type} {F : σ → Set (Lv B)} (hF : ∀ β, MeasurableSet (F β)) (l : List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.e_spec.1
  | cons β l ih =>
    have meas : MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.e_spec.2.1 _ _ (hF β) meas]
    exact congrArg _ (Set.ext fun ω => by simp)

theorem isL2_fst (β : B) : IsL2 X.C fun ω => (ω β).1 where
  meas := by fun_prop
  mem := by
    rw [X.law, gl]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))

theorem e_lvl {N : B → Lvl Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (dn : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).dn.step a) (D : ℕ) (k : B → ℤ) :
    X.e (lvl (p := p) D k) = orderedBlockProd fun β => (N β).pr p D (k β) := by
  have line : ∀ i, MeasurableSet {a | flr p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have meas : ∀ β, MeasurableSet {ω : Lv B | flr p D (ω β).1 = k β} := fun β => (X.isL2_fst β).meas (line _)
  have one : ∀ β, (N β).pr p D (k β) = X.e {ω | flr p D (ω β).1 = k β} := fun β => by
    rw [← cellLevel_eq (X.isL2_fst β) (up β) (dn β), Lvl.pr, cellLevel_fn _ (.indicator (line _)), X.e_eq_cfn_indicator (meas β)]
    rfl
  simp only [one]
  rw [orderedBlockProd, ← X.e_list_inter meas]
  exact congrArg _ (Set.ext fun ω => by simp [lvl, flr])
end Geo

end AbcFoundations.WittJets.AutomorphicFormDictionary
