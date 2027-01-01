import Erdos1183.CleanYPlane

/-!
A current W name determines every high slab. Different representatives
of the same W letter give identical equivalence classes. Higher disclosures project to the same slabs
at all earlier epochs.
-/
namespace Erdos1183.Near.Schedule.Phase
open Finset Law Remote Growth Erdos1183.Word
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {J u v b c : ℕ}

theorem legal {p : Phase} (w : p.Alphabet S u 0) : ∃ x : S, p.key S u 0 x = w := by
  obtain ⟨x,hx,he⟩ := mem_image.mp w.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

variable (p : Phase)

def representative (w : p.Alphabet S u 0) : S := Classical.choose (legal w)

theorem represents (w : p.Alphabet S u 0) : p.key S u 0 (p.representative w) = w :=
  Classical.choose_spec (legal w)

def high (u b x : ℕ) : Set ℕ :=
  {y | p.book.key p.top b 0 (p.exacted u) (p.place x) =
    p.book.key p.top b 0 (p.exacted u) (p.place y)}

theorem high_eq {x y : ℕ} : p.high u b x = p.high u b y ↔
    p.book.Agree p.top b 0 (p.exacted u) (p.place x) (p.place y) := by
  rw [← Layout.key_eq]
  refine ⟨fun h => (show y ∈ p.high u b x from h.symm ▸ (show y ∈ p.high u b y from rfl)),?_⟩
  intro h
  unfold high
  rw [h]

def roof (b : ℕ) (w : p.Alphabet S u 0) := p.high u b (p.representative w).val

theorem roof_key (b : ℕ) (x : S) : p.roof b (p.key S u 0 x) = p.high u b x.val := by
  exact p.high_eq.mpr ((Layout.w_eq.mp (p.zero.mp (key_eq.mp
    (p.represents (p.key S u 0 x))))).mono (Nat.zero_le b) le_rfl le_rfl)

theorem roof_lower (hu : u ≤ v) (hb : b ≤ c)
    {x y : S} (he : p.roof b (p.key S v 0 x) = p.roof b (p.key S v 0 y)) :
    p.roof c (p.key S u 0 x) = p.roof c (p.key S u 0 y) := by
  rw [p.roof_key,p.roof_key,p.high_eq] at he ⊢
  exact he.mono hb le_rfl (p.monotone hu)

theorem roof_card {H : ℕ} (a : Near.Opening.Ready J)
    (v : Growth.Design.Kit H) (hv : p.book = v.book)
    (he : p.start J ≤ J) (hb : b ≤ J/16) (t : Set ℕ) :
    (univ.filter (fun w : p.Alphabet S J 0 => p.roof b w = t)).card ≤ 2^(2^(J/16)+1) := by
  let T := S.filter fun x => p.high J b x = t
  have hr : p.Region T b := by
    intro x hx y hy
    have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact (p.high_eq.mp hh).mono le_rfl le_rfl (Nat.zero_le _)
  apply Near.Opening.slab_card a v hv he hr hb
  intro w hw
  exact mem_image.mpr ⟨(p.representative w).val,
    mem_filter.mpr ⟨(p.representative w).property,(mem_filter.mp hw).2⟩,
    congrArg Subtype.val (p.represents w)⟩

end
end Erdos1183.Near.Schedule.Phase
