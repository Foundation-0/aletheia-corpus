import Foundations.TwoInputs

/-! Equality of the expanded canonical models from equality of the
alphabets, common ordinals, old plays and stationary correctness.
Only the trace of each club filter on the smaller universe is needed. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

def StationaryBelow (D V : Z) (δ : Ord) :=
  ∀ X ∈ D, X.rank < δ → ∀ A ∈ D, A ⊆ CountableIn D X → OnClub V X A → OnClub D X A

structure Agreement (D V : Z) : Prop where
  small : ModelsZF D
  big : ModelsZF V
  sub : D ⊆ V
  ords : ∀ α : Ord, α.toZFSet ∈ V → α.toZFSet ∈ D
  old : OldPlays D V
  correct : ∀ X ∈ D, ∀ A ∈ D, A ⊆ CountableIn D X → OnClub V X A → OnClub D X A
  letters : ∀ η : Ord, η.toZFSet ∈ D → sets D η.toZFSet = sets V η.toZFSet

namespace Agreement
variable (a : Agreement D V)
include a

theorem trace (he : η.toZFSet ∈ D) :
    Berkeley.filter V η.toZFSet ∩ D = Berkeley.filter D η.toZFSet := by
  have hx := sets_in a.small he
  ext A
  rw [mem_inter,mem_filter,mem_filter,← a.letters _ he,same_countable a.small a.sub a.old hx]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,a.correct _ hx _ h.2 h.1.1.1 h.1.2⟩,fun h =>
    ⟨⟨⟨h.1.1,a.sub h.1.2⟩,Persist.club_up a.small a.sub a.old hx h.2⟩,h.1.2⟩⟩

theorem levels (he : η.toZFSet ∈ D) (ha : α.toZFSet ∈ D) :
    level V η.toZFSet α = level D η.toZFSet α := by
  have h := filter_in a.small he
  rw [← a.trace he] at h
  unfold level
  rw [← a.letters _ he,Construct.stage_restrict a.small (base_in a.small (sets_in a.small he)) h ha,
    a.trace he]

theorem carrier_eq : (N D).carrier = (N V).carrier := by
  ext z
  rw [mem_iff a.small,mem_iff a.big]
  constructor
  · rintro ⟨η,he,α,ha,k⟩
    exact ⟨η,a.sub he,α,a.sub ha,by rwa [a.levels he ha]⟩
  rintro ⟨η,he,α,ha,k⟩
  have d := a.ords _ he
  have r := a.ords _ ha
  exact ⟨η,d,α,r,by rwa [← a.levels d r]⟩

theorem pair_flag (hx : X ∈ D) (ha : A ∈ D) : Flag D (pair X A) ↔ Flag V (pair X A) := by
  rw [flag_iff a.small,flag_iff a.big,and_iff_right hx,and_iff_right (a.sub hx)]
  apply and_congr_right
  intro o
  rw [← o.toZFSet_rank_eq] at hx ⊢
  rw [← a.trace hx,mem_inter,and_iff_left ha]

theorem expanded : N D = N V := by
  have p : (N D).predicate = (N V).predicate := by
    funext z
    apply propext
    change z ∈ (N D).carrier ∧ Flag D z ↔ z ∈ (N V).carrier ∧ Flag V z
    rw [← a.carrier_eq]
    apply and_congr_right
    intro t
    have u := Berkeley.sub D t
    by_cases h : ∃ x y, z = pair x y
    · obtain ⟨x,y,rfl⟩ := h
      exact a.pair_flag (fst_in a.small.trans u) (snd_in a.small.trans u)
    have no (M : Z) : ¬Flag M z := by
      rintro ⟨d,_,_,_,_,_,A,_,k⟩
      exact h ⟨d,A,k⟩
    exact iff_of_false (no D) (no V)
  exact congrArg₂ Expanded.mk a.carrier_eq p

end Agreement
end
end UniversalDet.Foundations.Sealing
