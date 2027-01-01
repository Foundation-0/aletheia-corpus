import Literature.Determined
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


def CodesCuts (D I P : Z) :=
  P ∈ D ∧ IsFunc (Cantor D) (powers D I) P ∧ powers D I ⊆ im (Cantor D) (ev P)

theorem coded (m : ModelsZF D) (ad : AD D) (t : Theta D K) (i : I ∈ K) (ne : I.Nonempty) :
    ∃ P, CodesCuts D I P := by
  obtain ⟨P,p,f,d⟩ := coding m ad (m.trans _ t.1 i) (t.2.1.mem i) (t.2.2.2.2 _ i ne)
  exact ⟨_,p,f,fun _ x => im_iff.mpr (d _ x)⟩

theorem undetermined (m : ModelsZF D) (ad : AD D) (t : Theta D K)
    (i : I ∈ K) (b : ¬Available D I) :
    (∃ P, CodesCuts D I P) ∧ ∀ P, CodesCuts D I P → ¬ Determined D I P := by
  have v := m.trans _ t.1 i
  have h : I.Nonempty := by
    by_contra x
    have l : I = ∅ := (eq_empty _).mpr (fun _ y => x ⟨_,y⟩)
    exact b (countable m (K := K) (by rw [l]; exact empty_small m))
  exact ⟨coded m ad t i h,fun _ z d => b (of_determined m ad v (t.2.1.mem i) z.1 z.2.2 d)⟩

theorem games (m : ModelsZF D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal)
    (d : ∀ j ∈ I, j ∉ CountableIn D I → ∃ P, CodesCuts D j P ∧ Determined D j P) :
    ∀ j ∈ I, Available D j := by
  intro j a
  by_cases e : j ∈ CountableIn D I
  · exact countable m e
  obtain ⟨_,p,t⟩ := d _ a e
  exact of_determined m ad (m.trans _ i a) (o.mem a) p.1 p.2.2 t

theorem base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I) (idx : Pullback.Indexed D)
    (d : ∀ j ∈ I, j ∉ CountableIn D I → ∃ R, CodesCuts D j R ∧ Determined D j R)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (h : ∀ U, IsMeasure D I U → Pullback.Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Fusion.Labels.Family D L U P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I :=
  Fusion.Labels.base w lr ad t b a idx
    (games lr.1.1 ad (lr.1.1.trans _ t.1 b) (t.2.1.mem b) d) p onto h

end Cuts
end
end UniversalDet.Literature
