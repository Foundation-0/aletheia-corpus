import Continuum.FirstSigns
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ

def Meets (M X A : Z) :=
  ∀ C, ClosedUnbounded M X C → ∃ x ∈ C, x ∈ A

/-- Simultaneous reflection with a prescribed initial segment. Stationarity
on D uses the same sets of samples, now intersected with [D]^ω. -/
def Reflects (M I : Z) :=
  ∀ X ∈ M, I ⊆ X →
    ∀ A ∈ M, A ⊆ CountableIn M X → Meets M X A →
    ∀ B ∈ M, B ⊆ CountableIn M X → Meets M X B →
    ∃ D ∈ M, I ⊆ D ∧ D ⊆ X ∧ (∃ e ∈ M, Onto I D e) ∧ Meets M D A ∧ Meets M D B

theorem stationary_seed (m : ModelsZFC M) (l : Order.IsSuccLimit δ) (s : OrdinaryTower M δ)
    (i : X ∈ M) (h : X.rank < δ) (a : A ∈ M) :
    Meets M X A ↔ ∃ k, imageSupport (s.images k).map X ∈ (s.images k).map A := by
  constructor
  · intro t
    by_contra! b
    let U := CountableIn M X
    have u := countable_in m.1 i
    have z : U \ A ∈ M := by
      have c : Expressible (fun _ (v : Option (Fin 1) → Z) => v none ∉ v (some 0)) := by
        firstOrder
      exact c.sep m.1 u ![A] (by intro j; fin_cases j; exact a)
    have c : OnClub M X (U \ A) := by
      apply (seed_iff m i l h s z (fun _ x => (mem_sdiff.mp x).1)).mpr
      intro k
      let j := s.images k
      have e : Expressible (fun _ (v : Fin 3 → Z) =>
          ∀ x ∈ v 0, x ∉ v 1 → x ∈ v 2) := by firstOrder
      have w : InModel M ![U,A,U \ A] := by
        intro j; fin_cases j; exact u; exact a; exact z
      exact (e.transfer j.elem m.1.trans j.trans _ w).mp (fun _ f g => mem_sdiff.mpr ⟨f,g⟩)
        _ (s.domain _ i h k) (b k)
    obtain ⟨C,q,d⟩ := c
    obtain ⟨x,f,g⟩ := t _ q
    exact (mem_sdiff.mp (d f)).2 g
  rintro ⟨k,r⟩ C c
  let j := s.images k
  have e : Expressible (fun _ (v : Fin 2 → Z) => ∃ x ∈ v 0, x ∈ v 1) := by firstOrder
  have w : InModel M ![C,A] := by intro i; fin_cases i; exact c.member; exact a
  exact (e.transfer j.elem m.1.trans j.trans _ w).mpr ⟨_,seed_club m i l h s k c,r⟩

theorem sub_seed (m : ModelsZF M) (s : OrdinaryTower M δ)
    (x : X ∈ M) (d : D ∈ M) (b : D ⊆ X) (k : D.rank < δ) (i : s.Index) :
    imageSupport (s.images i).map D ∈ (s.images i).map (CountableIn M X) := by
  let j := s.images i
  have e : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
  have w : InModel M ![CountableIn M D,CountableIn M X] := by
    intro u; fin_cases u; exact countable_in m d; exact countable_in m x
  have a : CountableIn M D ⊆ CountableIn M X := fun _ h =>
    count_of_lists m (countable_parts h).1 (fun _ t => b ((countable_parts h).2 t)) (lists_of_count m h)
  exact (e.transfer j.elem m.trans j.trans _ w).mp (fun _ t => a t) _ (s.domain _ d k i)

end
end CanonicalContinuum.Seeds
