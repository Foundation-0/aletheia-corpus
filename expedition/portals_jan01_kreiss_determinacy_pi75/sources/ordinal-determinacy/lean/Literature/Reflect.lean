import Literature.Dependent
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


def Below (D K X L U V : Z) :=
  ∃ F ∈ D, IsFunc K L F ∧ ∀ A ∈ X, A ∈ U ↔ ∃ B ∈ V, TestSpec K L F A B

def Connected (D K X L : Z) :=
  ∀ U ∈ L, ∀ V ∈ L, U = V ∨ Below D K X L U V ∨ Below D K X L V U

theorem below_iff (v : IsMeasure D K V) :
    Below D K (powers D K) (measures D K) U V ↔ Ketonen D K U V := by
  unfold Below Ketonen
  simp only [tested v]

theorem connected_iff :
    Connected D K (powers D K) (measures D K) ↔ Total D K := by
  constructor
  · intro h U V u v
    have e := h _ (measures_iff.mpr u) _ (measures_iff.mpr v)
    rwa [below_iff v,below_iff u] at e
  intro h U u V v
  rw [below_iff (measures_iff.mp v),below_iff (measures_iff.mp u)]
  exact h _ _ (measures_iff.mp u) (measures_iff.mp v)

theorem reflect_total {j' : Z → Z} (h : Pullback.Hit D N I U P G j' x)
    (t : Total D I) : Total N (j' I) := by
  have p : Expressible (fun W (v : Fin 3 → Z) => Connected W (v 0) (v 1) (v 2)) := by
    unfold Connected Below TestSpec At Slice
    firstOrder
  have m := h.zf
  have a := dom h.base
  have e : Connected N (j' I) (j' (powers D I)) (j' (measures D I)) :=
    (p.transfer h.elem m.trans h.trans ![I,powers D I,measures D I]
      (by intro i; fin_cases i; exact a; exact m.power _ a; exact measures_internal m a)).mp
      (connected_iff.mpr t)
  rw [h.power a,h.measure_image a,connected_iff] at e
  exact e

def Applies (D F i y : Z) :=
  (∀ x ∈ y, ∃ b ∈ D, pair i b ∈ F ∧ x ∈ b) ∧
  ∀ b ∈ D, pair i b ∈ F → ∀ x ∈ b, x ∈ y

theorem applies (m : ModelsZF D) (f : F ∈ D) : Applies D F i y ↔ ev F i = y := by
  constructor
  · intro e
    ext z
    rw [ev,mem_sUnion]
    constructor
    · rintro ⟨_,b,t⟩
      have a := (mem_sep.mp b).2
      exact e.2 _ (snd_in m.trans (m.trans _ f a)) a _ t
    intro t
    obtain ⟨b,_,p,q⟩ := e.1 z t
    exact ⟨_,mem_sep.mpr ⟨mem_sUnion.mpr ⟨({i,b} : Z),mem_sUnion.mpr ⟨_,p,by simp [pair]⟩,
      by simp⟩,p⟩,q⟩
  rintro rfl
  constructor
  · intro x a
    obtain ⟨b,v,t⟩ := mem_sUnion.mp a
    have r := (mem_sep.mp v).2
    exact ⟨_,snd_in m.trans (m.trans _ f r),r,t⟩
  intro b _ p x t
  exact mem_sUnion.mpr ⟨b,mem_sep.mpr ⟨mem_sUnion.mpr ⟨({i,b} : Z),
    mem_sUnion.mpr ⟨_,p,by simp [pair]⟩,by simp⟩,p⟩,t⟩

end ComparisonStep

end
end UniversalDet.Literature
