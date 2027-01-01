import Intrinsic.Basic

/-! All counterexamples are looked for in the full internal relation
algebra. A surjection p from L onto I lets us capture a single lift
of the first coordinate without selecting lifts of H. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

namespace Reverse
variable {L Z₀ p d M W K T f a r : Z}


def sectionAt (L p E t : Z) := L.sep fun a => pair (ev p a) t ∈ E
def sections (J L p A : Z) :=
  graphOn A (fun E => graphOn J (sectionAt L p E))
def event (J L p F E : Z) := J.sep fun t => sectionAt L p E t ∈ ev F t
def failures (J L p A H V F : Z) :=
  A.sep fun E => ¬ (E ∈ H ↔ event J L p F E ∈ V)

theorem sections_in (m : ModelsZF D) (hj : J ∈ D) (hl : L ∈ D) (hp : p ∈ D)
    (ha : A ∈ D) : sections J L p A ∈ D := by
  unfold sections sectionAt
  apply graph_mem m ha
  model

theorem lookup {g : Z → Z} (h : Hull B X) (q : graphOn A g ∈ B)
    (iB : i ∈ B) (iA : i ∈ A) : g i ∈ B :=
  h.entry q iB (fun _ _ _ u v => (pair_graphOn.mp u).2.trans (pair_graphOn.mp v).2.symm)
    (pair_graphOn.mpr ⟨iA,rfl⟩)

theorem section_in (h : Hull B X) (table : sections J L p A ∈ B)
    (e : E ∈ B) (l : E ∈ A) (k : t ∈ B) (j : t ∈ J) : sectionAt L p E t ∈ B :=
  lookup h (lookup h table e l) k j

theorem search (h : Hull M W) (v : A ∈ M) (ne : A.Nonempty) :
    ∃ E ∈ M, E ∈ A := by
  have e : Expressible (fun _ (w : Option (Fin 1) → Z) => w none ∈ w (some 0)) := by
    firstOrder
  obtain ⟨E,t⟩ := ne
  exact h.reflect e ![A] (by intro j; fin_cases j; exact v) ⟨_,h.trans _ (h.sub v) t,t⟩

theorem prepare_tests (m : ModelsZF D) (dc : DC D)
    (hj : J ∈ D) (hl : L ∈ D) (hp : p ∈ D) (ha : A ∈ D) (hx : X ∈ D)
    (hh : H ∈ D) (hv : V ∈ D) :
    Prepare D (fun W M => Hull M W → ∀ F ∈ M, F ∈ X →
      (∀ E ∈ M, E ∈ A → event J L p F E ∈ M ∧ event J L p F E ∈ powers D J) ∧
      ((∀ E ∈ M, E ∈ A → (E ∈ H ↔ event J L p F E ∈ V)) →
        ∀ E ∈ A, E ∈ H ↔ event J L p F E ∈ V)) := by
  let events := graphOn X fun F => graphOn A (event J L p F)
  let bad := graphOn X (failures J L p A H V)
  have u : events ∈ D := by
    unfold events event sectionAt
    apply graph_mem m hx
    model
  have b : bad ∈ D := by
    unfold bad failures event sectionAt
    apply graph_mem m hx
    model
  apply (Prepare.both m dc (Prepare.named m u) (Prepare.named m b)).refine_of
  rintro W w _ M _ _ ⟨q,k⟩ h F f t
  constructor
  · intro E e l
    have inside := lookup h (lookup h q f t) e l
    exact ⟨inside,mem_powers.mpr ⟨m.trans _ w (h.sub inside),sep_subset⟩⟩
  intro agree E e
  by_contra no
  obtain ⟨S,s,r⟩ := search h (lookup h k f t) ⟨E,mem_sep.mpr ⟨e,no⟩⟩
  exact (mem_sep.mp r).2 (agree S s (mem_sep.mp r).1)

end Reverse

end
end UniversalDet.Intrinsic
