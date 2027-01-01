import Continuum.TerminalResult
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j k t z : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet

/-- A witness U consists of functions. Each member f is least among the
functions strictly above all members of U strictly below f. No choice of
representatives or internal wellorder of the quotient is needed. -/
def Least (F P R U f : Z) :=
  ∀ g ∈ F, (∀ h ∈ U, pair h f ∈ P → pair h g ∈ P) → pair f g ∈ R

def Valid (F P R U : Z) :=
  ∀ f ∈ U, f ∈ F ∧ Least F P R U f

def Pass (M F P R f : Z) :=
  ∃ U ∈ M, f ∈ U ∧ Valid F P R U

def accepted (M F P R : Z) := F.sep (Pass M F P R)

theorem pass_code (a b c d : ι) :
    Expressible (fun M v => Pass M (v a) (v b) (v c) (v d)) := by
  unfold Pass Valid Least
  firstOrder

theorem accepted_iff : f ∈ accepted M F P R ↔ Pass M F P R f := by
  rw [accepted,mem_sep]
  exact ⟨And.right,fun a => ⟨by obtain ⟨U,_,e,t⟩ := a; exact (t _ e).1,a⟩⟩

theorem accepted_mem (m : ModelsZF M) (a : F ∈ M) (b : P ∈ M) (c : R ∈ M) :
    accepted M F P R ∈ M :=
  (pass_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep
    m a ![F,P,R] (by intro i; fin_cases i; exact a; exact b; exact c)

theorem valid : Valid F P R (accepted M F P R) := by
  intro f i
  obtain ⟨U,a,l,t⟩ := accepted_iff.mp i
  refine ⟨(t _ l).1,fun g j h => (t _ l).2 _ j ?_⟩
  exact fun z k => h _ (accepted_iff.mpr ⟨U,a,k,t⟩)

theorem adjoin (v : Valid F P R U) (a : f ∈ F) (k : Least F P R U f) :
    Valid F P R (insert f U) := by
  intro g x
  have h : g ∈ F ∧ Least F P R U g := by
    rcases mem_insert_iff.mp x with rfl|e
    · exact ⟨a,k⟩
    exact v _ e
  exact ⟨h.1,fun y e p => h.2 _ e (fun z i => p z (mem_insert_iff.mpr (.inr i)))⟩

def Constant (v : Z → κ → UniversalDet.Ord) (f : Z) := ∀ i j, v f i = v f j

/-- Only ordinal scores, club comparisons, and two instances of local
agreement are needed. The scoring map is external to the test model. -/
structure Scores (F P R : Z) (v : Z → κ → UniversalDet.Ord) : Prop where
  index : Nonempty κ
  strict : ∀ f ∈ F, ∀ g ∈ F, pair f g ∈ P ↔ ∀ i, v f i < v g i
  weak : ∀ f ∈ F, ∀ g ∈ F, pair f g ∈ R ↔ ∀ i, v f i ≤ v g i
  touch : ∀ g ∈ F, ∃ f ∈ F, Constant v f ∧ ∃ i, v f i = v g i
  lower : ∀ f ∈ F, Constant v f → ∀ g ∈ F, (∃ i, v g i < v f i) →
    ∃ h ∈ F, Constant v h ∧ ∃ i, v h i = v g i ∧ v g i < v f i

namespace Scores
variable {v : Z → κ → UniversalDet.Ord} (s : Scores F P R v)
include s

theorem fixed_of_least (a : f ∈ F) (l : Least F P R U f)
    (t : ∀ h ∈ U, h ∈ F) (p : ∀ h ∈ U, pair h f ∈ P → Constant v h) :
    Constant v f := by
  have minor (g) (b : g ∈ F) (c : Constant v g) (i) (e : v g i = v f i) :
      ∀ j, v f j ≤ v g j := by
    apply (s.weak _ a _ b).mp
    apply l _ b
    intro h k w
    have d := (s.strict _ (t _ k) _ a).mp w i
    exact (s.strict _ (t _ k) _ b).mpr fun j => by rw [p _ k w j i,c j i,e]; exact d
  obtain ⟨g,b,c,i,e⟩ := s.touch _ a
  have eq (j) : v f j = v g j := by
    apply le_antisymm (minor g b c i e j)
    by_contra w
    obtain ⟨h,k,d,r,z,u⟩ := s.lower g b c f a ⟨j,lt_of_not_ge w⟩
    have y := minor h k d r z i
    rw [d i r,z,← e,c i r] at y
    exact u.not_ge y
  exact fun i j => (eq i).trans ((c i j).trans (eq j).symm)

theorem necessary (p : Pass M F P R f) : Constant v f := by
  obtain ⟨U,_,z,b⟩ := p
  obtain ⟨i⟩ := s.index
  suffices ∀ α : UniversalDet.Ord, ∀ f ∈ U, v f i = α → Constant v f from this _ f z rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rintro f a rfl
    apply s.fixed_of_least (b _ a).1 (b _ a).2 (fun _ x => (b _ x).1)
    exact fun h k w => ih _ ((s.strict _ (b _ k).1 _ (b _ a).1).mp w i) _ k rfl

end Scores
end
end CanonicalContinuum.Positions
