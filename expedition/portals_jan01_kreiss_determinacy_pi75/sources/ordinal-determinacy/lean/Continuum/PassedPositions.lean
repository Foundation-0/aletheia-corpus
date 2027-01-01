import Continuum.LeastPositions
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j k t z : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet

namespace Scores
variable {v : Z → κ → UniversalDet.Ord} (s : Scores F P R v)
include s

theorem least_of_fixed (a : f ∈ F) (l : Constant v f)
    (p : ∀ h ∈ F, Constant v h → pair h f ∈ P → h ∈ U) :
    Least F P R U f := by
  intro g b k
  apply (s.weak _ a _ b).mpr
  intro i
  by_contra w
  obtain ⟨h,t,d,j,e,u⟩ := s.lower _ a l _ b ⟨i,lt_of_not_ge w⟩
  have low := (s.strict h t f a).mpr fun r => by rw [d r j,l r j,e]; exact u
  exact e.not_lt ((s.strict _ t _ b).mp (k h (p h t d low) low) j)

theorem sufficient (m : ModelsZF M) (t : F ∈ M) (b : P ∈ M) (c : R ∈ M)
    (a : f ∈ F) (l : Constant v f) : Pass M F P R f := by
  obtain ⟨i⟩ := s.index
  suffices ∀ α : UniversalDet.Ord, ∀ f ∈ F, v f i = α → Constant v f → Pass M F P R f
    from this _ f a rfl l
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rintro g k rfl d
    refine ⟨_,m.adjoin (m.trans _ t k) (accepted_mem m t b c),
      mem_insert_iff.mpr (.inl rfl),adjoin valid k (s.least_of_fixed k d ?_)⟩
    intro h z q w
    exact accepted_iff.mpr (ih _ ((s.strict _ z _ k).mp w i) h z rfl q)

theorem exact (m : ModelsZF M) (t : F ∈ M) (b : P ∈ M) (c : R ∈ M) (a : f ∈ F) :
    Pass M F P R f ↔ Constant v f :=
  ⟨s.necessary,s.sufficient m t b c a⟩

theorem agreement (m : ModelsZF M) (d : ModelsZF D)
    (t : F ∈ M) (b : P ∈ M) (c : R ∈ M) (j : F ∈ D) (p : P ∈ D) (r : R ∈ D) :
    accepted M F P R = accepted D F P R := by
  ext f
  rw [accepted,accepted,mem_sep,mem_sep]
  exact and_congr_right fun a => (s.exact m t b c a).trans (s.exact d j p r a).symm

theorem independent {κ' : Type*} {w : Z → κ' → UniversalDet.Ord}
    (q : Scores F P R w) (m : ModelsZF M) (t : F ∈ M) (b : P ∈ M) (c : R ∈ M)
    (a : f ∈ F) : Constant v f ↔ Constant w f :=
  (s.exact m t b c a).symm.trans (q.exact m t b c a)
end Scores
end
end CanonicalContinuum.Positions
