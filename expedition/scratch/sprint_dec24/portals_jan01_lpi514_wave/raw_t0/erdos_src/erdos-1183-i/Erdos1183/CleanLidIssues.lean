import Erdos1183.CleanLidList

/-!
General deduplication of literal time sets. A populated slip
has a supporting ray. A list of raw descriptions suffices to
bound all slips through a fixed key even after a slab restriction.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open Word Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {J i n m e : ℕ} {A : Type*}
    {w : P.phase.Alphabet S J 0} {r q : Ray}

structure Pool (P : World) (S : Finset ℕ) where
  height : ℕ
  amount : ℝ
  rows : Finset Ray
  times : Ray → Finset ℕ
  band : ∀ r ∈ rows, r.i = height
  fits : ∀ r ∈ rows, r.Fits P S
  within : ∀ r ∈ rows, times r ⊆ range r.n

namespace Pool
variable (d : Pool P S) {X : Set (P.phase.Alphabet S J 0)}
    {Q : Finset (Slip (P.phase.Alphabet S J 0))} {T : Finset Q}
    {u : Slip (P.phase.Alphabet S J 0)}

def issues (J : ℕ) (X : Set (P.phase.Alphabet S J 0)) :=
  (d.rows.attach.filter fun x =>
    ((d.fits x.val x.property).piece J (d.times x.val) X).Nonempty).image
    fun x => (d.fits x.val x.property).slip J (d.times x.val) d.amount X

theorem mem :
    u ∈ d.issues J X ↔ ∃ r, ∃ hr : r ∈ d.rows,
      ((d.fits r hr).piece J (d.times r) X).Nonempty ∧
        (d.fits r hr).slip J (d.times r) d.amount X = u := by
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x.val,x.property,(mem_filter.mp hx).2,rfl⟩
  rintro ⟨r,hr,hx,rfl⟩
  exact mem_image.mpr ⟨⟨r,hr⟩,mem_filter.mpr ⟨mem_attach ..,hx⟩,rfl⟩

theorem specs (hu : u ∈ d.issues J X) (n : ℕ) :
    u.height = d.height ∧ u.amount = d.amount ∧
    0 < (u.test n).length ∧ Double (u.test n).key ∧
    ∃ r ∈ d.rows, (u.test n).length ≤ (d.times r).card := by
  obtain ⟨r,hr,hv,rfl⟩ := d.mem.mp hu
  refine ⟨d.band r hr,rfl,?_,(d.fits r hr).double (d.within r hr),r,hr,?_⟩
  · rw [Ray.Fits.size]
    exact card_pos.mpr hv
  rw [Ray.Fits.size]
  exact card_le_card (filter_subset _ _)

def hitBy (w : P.phase.Alphabet S J 0) :=
  d.rows.filter fun r =>
    ∃ j < r.n, raw P (P.phase.exacted J) d.height r j = w.val.1

theorem anchored (w : P.phase.Alphabet S J 0) :
    Anchor P S J d.height w (d.hitBy w) :=
  ⟨fun _ h => d.band _ (mem_filter.mp h).1,fun _ h => d.fits _ (mem_filter.mp h).1,
    fun r h => by
      obtain ⟨hr,j,hj,he⟩ := mem_filter.mp h
      refine ⟨j,?_,he⟩
      rw [← d.band r hr]
      exact hj.le.trans (d.fits r hr).bound⟩

theorem anchor (h : u ∈ d.issues J X) (hw : w ∈ (u.test n).test.scope) :
    ∃ r, ∃ hr : r ∈ d.rows, r ∈ d.hitBy w ∧
      (d.fits r hr).slip J (d.times r) d.amount X = u := by
  obtain ⟨r,hr,_,rfl⟩ := d.mem.mp h
  obtain ⟨j,hj,he⟩ := (d.fits r hr).touches hw
  have ht := mem_range.mp (d.within r hr hj)
  refine ⟨r,hr,mem_filter.mpr ⟨hr,j,ht,?_⟩,rfl⟩
  rw [← d.band r hr,← value (d.fits r hr),he]

theorem through {code : Ray → A}
    (hc : Few (d.hitBy w) code m)
    (hs : ∀ r ∈ d.rows, ∀ q ∈ d.rows, code r = code q →
      d.times r = d.times q ∧ ∀ j ∈ d.times r,
        raw P (P.phase.exacted J) d.height r j = raw P (P.phase.exacted J) d.height q j)
    (ht : ∀ u ∈ T, u.val ∈ d.issues J X ∧ w ∈ (u.val.test n).test.scope) :
    T.card ≤ m := by
  have hv (x : T) := d.anchor (ht _ x.property).1 (ht _ x.property).2
  choose f hf hh using hv
  have hinj : Function.Injective (fun x => code (f x)) := by
    intro x y he
    obtain ⟨hi,hl⟩ := hs _ (hf x) _ (hf y) he
    apply Subtype.ext
    apply Subtype.ext
    rw [← (hh x).2,← (hh y).2]
    have hlit (j : ℕ) (hj : j ∈ d.times (f x)) :
        (d.fits _ (hf x)).name J j = (d.fits _ (hf y)).name J j := by
      refine Subtype.ext (P.phase.zero.mpr ?_)
      have he := hl j hj
      have hx := value (d.fits _ (hf x)) (J := J) j
      have hy := value (d.fits _ (hf y)) (J := J) j
      rw [d.band _ (hf x)] at hx
      rw [d.band _ (hf y)] at hy
      exact hx.trans (he.trans hy.symm)
    have hp : (d.fits _ (hf x)).piece J (d.times (f x)) X =
        (d.fits _ (hf y)).piece J (d.times (f y)) X := by
      rw [← hi,Ray.Fits.piece,Ray.Fits.piece]
      exact filter_congr fun j hj => by rw [hlit _ hj]
    unfold Ray.Fits.slip
    rw [d.band _ (hf x),d.band _ (hf y)]
    congr 1
    rw [← hp]
    ext ⟨j,k⟩
    rw [Graph.member,Graph.member]
    exact and_congr_right fun hj => by rw [hlit j (mem_filter.mp hj).1]
  rw [← card_attach,← card_image_of_injective _ hinj]
  refine (card_le_card ?_).trans hc.card
  exact image_subset_iff.mpr fun x _ => mem_image_of_mem _ (hh x).1

end Pool
end
end Erdos1183.World.Lid
