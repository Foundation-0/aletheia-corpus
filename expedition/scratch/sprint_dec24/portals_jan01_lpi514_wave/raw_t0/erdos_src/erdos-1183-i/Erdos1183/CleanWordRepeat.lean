import Erdos1183.CleanWordFresh

/-!
Cardinalities of repeated literal rows after their auxiliary witnesses
are fixed. A main-letter repeat or a disclosed additional main letter
is charged at the coarse rate. Two other W letters and five old fast
positions suffice for the fine interpolation count.
-/
namespace Erdos1183.Word.Layout.Rows
open Finset Erdos1183.Row
open scoped Classical
noncomputable section

variable {α β ι : Type*} [Fintype ι] {U : Layout} {C : Fast.Channel} {T : Finset α}
    {H a e i g M B s : ℕ} {z : α → ℕ × ℕ} {X Y : α → ℤ} {tag : α → β} {t : ι → ℤ}

def repeatCost (U : Layout) (a e i g M n : ℕ) :=
  max (budget U a e i g n M (fun j => pairCost U e j n M))
    (budget U a e i g n M (fun j => secondCost U e j n M))

def fineCost (U : Layout) (a e i g M n : ℕ) :=
  budget U a e i g n M (fun j => jointCost U e j n M)

def repeatedOrOld (U : Layout) (H a i : ℕ) (T : Finset α)
    (t : ι → ℤ) (X Y : α → ℤ) :=
  (∃ u v, t u ≠ t v ∧ ∀ x ∈ T,
    stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y x v) ∨
  (∃ u, t u ≠ 0 ∧ Fixed T (fun x => stream (U.V H a i) t X Y x u))

def otherTwo (U : Layout) (H : ℕ) (T : Finset α) (t : ι → ℤ) (X Y : α → ℤ) :=
  ∃ u v, t u ≠ 0 ∧ t v ≠ 0 ∧ t u ≠ t v ∧
    Fixed T (fun x => stream (U.W H 0) t X Y x u) ∧
    Fixed T (fun x => stream (U.W H 0) t X Y x v)

theorem repeated_few (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → repeatedOrOld U H a i S t X Y) :
    Few T (plain U H e tag t X Y) (B * repeatCost U a e i g M (Fintype.card ι)) := by
  apply hf.tagged
  intro S hS hfix
  have r := hs _ hS hfix
  rcases he _ hS hfix with ⟨u,v,huv,hp⟩|⟨u,hu,hp⟩
  · exact (r.repeated huv hp).mono (le_max_left _ _)
  · exact (r.extra_main hu hp).mono (le_max_right _ _)

theorem repeated_count (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → repeatedOrOld U H a i S t X Y)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex s (z x))) ↑T) :
    T.card ≤ B * repeatCost U a e i g M (Fintype.card ι) * C.coarseLoss :=
  h.coarse_count (repeated_few hf hs he) hi

theorem interpolated (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → otherTwo U H S t X Y ∧ C.oldFive s z S)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex s (z x))) ↑T) :
    T.card ≤ B * fineCost U a e i g M (Fintype.card ι) * C.fiveLoss s := by
  refine h.five_count (f := plain U H e tag t X Y) ?_ ?_ hi
  · apply hf.tagged
    intro S hS hfix
    obtain ⟨u,v,hu,hv,huv,hw,hw'⟩ := (he _ hS hfix).1
    exact (hs _ hS hfix).two_other hu hv huv hw hw'
  · intro S hS hfix
    exact (he _ hS (fun x hx y hy => congrArg Prod.fst (hfix x hx y hy))).2

end
end Erdos1183.Word.Layout.Rows
