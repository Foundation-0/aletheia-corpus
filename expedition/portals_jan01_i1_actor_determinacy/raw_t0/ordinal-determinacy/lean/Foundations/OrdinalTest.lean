import Foundations.ProbeLeast
import Foundations.CardinalTransfer

/-! An elementary predicate with a separate ordinal bound for each test.
No tower, generic, or representation witness occurs in the predicate. -/
namespace UniversalDet.Foundations.GHCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor Limit.Hierarchy
variable {M S Y : Z} {δ : Ord} {ι : Type}

def BoundedTest (M w A E S Y : Z) :=
  ∃ B ∈ M, Space M w A Y B ∧ ∃ R ∈ M, Edges M w Y B R ∧
    ∀ p ∈ B, Least M w Y B R E p → Chosen true M w Y p S ∨ Chosen false M w Y p S

def AtHeight (M d S : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ A ∈ M, Value M d A ∧ ∃ E ∈ M, (¬ ∃ z ∈ E, z = z) ∧
    ∀ Y ∈ M, OrdinalTest Y → (∃ z ∈ Y, z = z) → BoundedTest M w A E S Y

def Canonical (M S : Z) :=
  (∀ z ∈ S, OrdinalTest z) ∧ ∃ d ∈ M, CardinalCode.Test M d ∧ AtHeight M d S

theorem bounded_code (w a e s y : ι) :
    Expressible (fun M v => BoundedTest M (v w) (v a) (v e) (v s) (v y)) := by
  unfold BoundedTest
  apply Expressible.bound
  apply Expressible.conj (space_code _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (edges_code _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (least_code _ _ _ _ _ _)
  apply Expressible.disj
  · apply chosen_code
  apply chosen_code

theorem height_code (d s : ι) :
    Expressible (fun M v => AtHeight M (v d) (v s)) := by
  unfold AtHeight
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (code_value _ _)
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.univ
  apply Expressible.impl
  · unfold OrdinalTest
    firstOrder
  apply Expressible.impl
  · firstOrder
  apply bounded_code

theorem canonical_code (s : ι) :
    Expressible (fun M v => Canonical M (v s)) := by
  unfold Canonical
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (CardinalCode.code _)
  apply height_code

theorem height_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M) :
    AtHeight M δ.toZFSet S ↔
      ∀ Y ∈ M, Y.IsOrdinal → Y.Nonempty → BoundedTest M omegaZ (rankIn M δ) ∅ S Y := by
  constructor
  · rintro ⟨w,_,ow,A,ha,v,E,_,k,h⟩
    obtain rfl := Seed.omega_iff.mp ow
    obtain rfl := value_eq m.trans ha v
    have e : E = ∅ := by
      ext x
      exact iff_of_false (fun hx => k ⟨_,hx,rfl⟩) (notMem_empty _)
    subst E
    rintro Y hy o ⟨x,hx⟩
    exact h _ hy (ordinal_iff.mpr o) ⟨_,hx,rfl⟩
  intro h
  obtain ⟨ha,v⟩ := built m hd
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,ha,v,_,m.empty,by simp,?_⟩
  rintro Y hy o ⟨x,hx,_⟩
  exact h Y hy (ordinal_iff.mp o) ⟨x,hx⟩

theorem bounded_iff (b : Board M Y δ M) (hd : δ.toZFSet ∈ M)
    (reps : RepresentsAll b.tower) :
    BoundedTest M omegaZ (rankIn M δ) ∅ S Y ↔
      ∀ f : Probe M Y δ, f.Visible M → b.Constant f → Tests true M f S ∨ Tests false M f S := by
  have m := b.ground
  constructor
  · rintro ⟨B,hb,v,R,hr,t,h⟩ f hf c
    exact (h _ (visible m hb v hf) ((least_iff b hb v hr t hd reps hf).mpr c)).imp
      (chosen_iff true m hf).mp (chosen_iff false m hf).mp
  intro h
  obtain ⟨B,hb,v⟩ := make_space m hd b.bound
  obtain ⟨R,hr,t⟩ := make_edges m b.bound hb
  refine ⟨_,hb,v,_,hr,t,?_⟩
  intro p hp l
  obtain ⟨f,hf,rfl⟩ := (v.mem m hb).mp hp
  exact (h _ hf ((least_iff b hb v hr t hd reps hf).mp l)).imp
    (chosen_iff true m hf).mpr (chosen_iff false m hf).mpr

end
end UniversalDet.Foundations.GHCode
