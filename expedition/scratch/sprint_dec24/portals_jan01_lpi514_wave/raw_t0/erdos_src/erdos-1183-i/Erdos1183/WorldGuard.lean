import Erdos1183.WorldDraw
import Erdos1183.WorldBlend

/-! Deterministic exclusion from the auxiliary witness, stable
under all subsequent sign assignments and a bounded number of
edits at witness sites. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

def laterSigns (P : World) (S : Finset ℕ) (g : ∀ j, P.Signs S j → Bool)
    (I : Finset ℕ) (x : ℕ) := blend I fun j => g j (entry S (P.refined j) x)

def ThroughMain (P : World) (S : Finset ℕ) (i : ℕ) (z : ℕ → Bool) :=
  ∀ x ∈ S, ∀ y ∈ S, P.coarse i x = P.coarse i y → z x = z y

theorem through_later {I : Finset ℕ} (g : ∀ j, P.Signs S j → Bool)
    (hI : ∀ j ∈ I, i < j) : P.ThroughMain S i (P.laterSigns S g I) := by
  intro x hx y hy he
  apply blend_congr
  intro j hj
  have hh := hI j hj
  exact congrArg (g j) ((entry_eq hx hy).mpr (Layout.later he (back_mono hh.le) hh))

theorem ThroughMain.factor {z : ℕ → Bool} (h : P.ThroughMain S i z) :
    ∃ f : P.book.Alphabet P.top (back i) → Bool, ∀ x ∈ S, f (P.coarse i x) = z x := by
  refine ⟨fun v => decide (∃ y ∈ S, P.coarse i y = v ∧ z y = true),?_⟩
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨y,hy,he,hz⟩ => (h y hy x hx he).symm.trans hz,fun hz => ⟨x,hx,rfl,hz⟩⟩

theorem protects.excludes {r : Ray} {w z : ℕ → Bool} {y : P.Signs S r.i → Bool}
    (h : P.protects S r.i w y) (hz : P.ThroughMain S r.i z)
    (hr : r.Fits P S) (hd : r.Deficient P) {c : Cut} (hc : c ∈ cuts r.n)
    {E : Finset ℕ} (he : E.card ≤ Kit.damage r.i)
    (ha : ∀ j ∈ r.witness P, j ∉ E →
      ((w (r.point j) ^^ y (entry S (P.refined r.i) (r.point j))) ^^ z (r.point j)) =
        cutBit c j) : False := by
  obtain ⟨f,hf⟩ := hz.factor
  apply (h.errors rfl hr hd hc f).not_ge
  refine (card_le_card ?_).trans he
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  by_contra hj'
  have ht := ha j hj hj'
  have hu := (mem_range.mp (hd.picked_sites.sub hj)).le.trans hr.bound
  rw [Ray.main_at hu,hf _ (hr.legal _ hu),Ray.letter,aim,min_eq_left hu] at hn
  change y (entry S (P.refined r.i) (r.point j)) ≠
    ((cutBit c j ^^ w (r.point j)) ^^ z (r.point j)) at hn
  rw [← ht] at hn
  revert hn
  generalize w (r.point j) = a
  generalize y (entry S (P.refined r.i) (r.point j)) = b
  generalize z (r.point j) = u
  cases a <;> cases b <;> cases u <;> decide
end World
end
end Erdos1183
