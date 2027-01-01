import UniversalDet.SearchSmallness

/-!
# The exact small parameter for the full collapse

The external Solovay step is Sakai and Tanno, *Perfect set dichotomy
theorem in generalized Solovay model* (2026), DOI 10.60866/CAM.289,
Fact 5 on p. 235, in the notation of pp. 232, 234. Its input x is
specialized to a ground-generic filter g. Thus the intermediate model
M[x] is the full set forcing extension M[g]. No game appears here.
-/
namespace UniversalDet.Search.Code
noncomputable section
open ZFSet
variable {M P R g V H : Z} {δ : Ord}

/-- A transitive set containing all members of g, with an enumeration
strictly shorter than δ. This bounds the transitive closure of g. -/
def HereditarilySmall (H : Z) (δ : Ord) (g : Z) :=
  ∃ T ∈ H, T.IsTransitive ∧ g ⊆ T ∧ ∃ β < δ, ∃ f ∈ H, Onto β.toZFSet T f

/-- Fact 5 at an inaccessible of M, restricted to generic filters. -/
def SolovayAt (M : Z) (δ : Ord) :=
  ∀ H, FullCollapse M δ H → ∀ g ∈ H, HereditarilySmall H δ g →
    ∀ P R, GroundOrder M P R → Forcing.Generic M P R g →
      FullCollapse (Forcing.extension M g) δ H

theorem generic_small (m : ModelsZFC M) (h : ExtendibleIn M δ) (p : GroundOrder M P R)
    (small : P.rank < δ) (gen : Forcing.Generic M P R g) (sub : M ⊆ H) :
    HereditarilySmall H δ g := by
  obtain ⟨β,hβ,f,hf,surj⟩ := Bounds.small_rank m h small
  refine ⟨rankIn M P.rank,sub (m.1.rank_mem (m.1.rankOrdinal p.conditions)),
    rankIn_trans m.1.trans _,?_,β,hβ,f,sub hf,surj⟩
  intro x hx
  have hx' := gen.cond _ hx
  exact rankIn_iff.mpr ⟨m.1.trans _ p.conditions hx',rank_lt_of_mem hx'⟩

theorem small_absorption (m : ModelsZFC M) (h : ExtendibleIn M δ)
    (sol : SolovayAt M δ) : SmallAbsorption M δ := by
  intro P R p small _ g gen V _ ev H full inside
  rw [Small.extension_eq (Iteration.raw_valuation ev m.1.trans).universe_eq]
  exact sol _ full g inside (generic_small m h p small gen full.1) P R p gen

theorem preserves_zfc (m : ModelsZFC M) (p : GroundOrder M P R) :
    Small.PreservesZFC M P R :=
  fun _ gen => (show Forcing.Base M P R from ⟨m.1,p⟩).zfc gen m.2

end
end UniversalDet.Search.Code
