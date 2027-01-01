import Foundations.TowerReduction
import Foundations.Companions
import Foundations.CommonHeights

/-! Remaining obligations for this route, all explicit. The theorems
in this file are conditional and do not discharge the named inputs. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing
variable {M : Z} {δ : Ord}

def Persistence :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W →
    ∀ δ, ExtendibleIn W δ → ∃ s : OrdinaryTower W δ, RepresentsAll s ∧
      ∀ P R t g, Forcing.Base W P R → IsTop P R t → LiteralClosed W P R →
        max P.rank R.rank < δ → Generic W P R g →
          ∃ u : OrdinaryTower (extension W g) δ, Persists s u N

def Approximation :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W → ApproxInput W N

theorem comparison (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : UnboundedExtendibles M) (h : TowerTheorem) (p : Persistence) : ComparisonInput M N := by
  have u := unbounded_supercompacts m.1 large
  have w := h _ m cnt u
  intro δ e
  have sc := supercompact_of_extendible m.1 e
  obtain ⟨s,r,k⟩ := p _ m cnt large δ e
  obtain ⟨t,v⟩ := w _ sc
  refine ⟨s,r,?_,k⟩
  intro S a
  have b : OrdSet M S := ⟨sub M a.1,a.2⟩
  exact (Cross.canonical_iff m cnt u w.hereditary sc s r b).mp
    ((canonical_iff_inner m cnt u w.hereditary sc t v.1.reps v.2.1 v.comparison b).mpr a.1)

theorem literature (h : TowerTheorem) (p : Persistence) (a : Approximation) :
    Successor.Literature N language :=
  fun M m cnt large => ⟨search m cnt large h,comparison m cnt large h p,a M m cnt large⟩

theorem main_conditional (h : TowerTheorem) (p : Persistence) (a : Approximation)
    (n : NeemanAtExtendibles) : MainStatement :=
  main_of_berkeley_neeman ⟨N,language,literature h p a⟩ n

open Construction UniversalDet.Bound in
theorem final_conditional (h : TowerTheorem) (p : Persistence) (a : Approximation)
    (n : NeemanAtExtendibles) {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  final_of_berkeley_neeman ⟨N,language,literature h p a⟩ n v

end
end UniversalDet.Foundations.Berkeley
