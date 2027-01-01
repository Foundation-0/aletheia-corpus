import Erdos1183.TreeShortStop
import Erdos1183.TreeClockStop

/-! A single primitive bound at a reached address produces the common
horizontal start required by both branches. All events use the actual
colour on the address region, independent of any rank realization. -/

namespace Erdos1183.Tree
open Finset Address Terminal Terminal.Run Growth Growth.Design Word Remote
open scoped Classical BigOperators
noncomputable section

namespace Address
variable {H m e n A t L : ℕ} {v : Kit H} {U : Layout} {r : Address}
    {w : ℕ → Bool} {b : Bool} {S : Finset ℕ}

def sites (r : Address) (w : ℕ → Bool) (b : Bool) :=
  r.region.filter fun x => w x = b

def sample (r : Address) (j : ℕ) := r.shifts.image fun t => r.x+t+j

theorem sample_inside (hj : t < r.n) : r.sample t ⊆ r.region := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact region_mem.mpr ⟨a,ha,t,hj,rfl⟩

def labels (r : Address) (U : Layout) (m e j : ℕ) :=
  (r.sample j).image fun x : ℕ => U.W m e x

def violations (r : Address) (U : Layout) (m e : ℕ) (S : Finset ℕ) (A : ℕ) :=
  (range r.n).filter fun j => r.sample j ⊆ S ∧ A < (r.labels U m e j).card

def Sparse (r : Address) (U : Layout) (m e : ℕ) (S : Finset ℕ) (A : ℕ) : Prop :=
  (r.violations U m e S A).card^12 < r.n

def Padded (r : Address) (S : Finset ℕ) (d K : ℕ) : Prop :=
  ∀ t ∈ r.shifts, RectangleFree (S.filter fun z =>
    |(z:ℤ) - (r.x+t:ℕ)| ≤ (d:ℤ)+r.n) K

def Tiny (r : Address) (w : ℕ → Bool) (b : Bool) (k l : ℕ) : Prop :=
  ∀ t ∈ r.shifts, Many.SmallFree (Dyadic.colour w b (r.x+t) r.n) k (2^l)

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {Q : Node α} {wt : α → ℕ} {K d j : ℕ}

theorem labels_eq (s : Tree.Stage α) (wt : α → ℕ) (U : Layout) (m e j : ℕ) :
    (s.label wt).labels U m e j =
      (s.P.shifts wt).image (Remote.labels U m e s.P j) := by
  unfold labels sample
  rw [image_image]
  apply image_congr
  intro y _
  unfold Remote.labels
  change U.W m e ((s.P.base+y+j:ℕ):ℤ) = _
  simp

theorem Padded.node (h : (s.label wt).Padded S d K) (hs : s.P.places wt ⊆ S) :
    Remote.Padded s.P wt d K := by
  intro t ht a Y X hy hx ha
  refine h t ht a Y X hy hx ?_
  intro y hyv x hxv
  obtain ⟨hm,hd⟩ := mem_filter.mp (ha y hyv x hxv)
  exact mem_filter.mpr ⟨hs hm,hd⟩

theorem Sparse.few (h : (s.label R.wt).Sparse U m e S A)
    (hp : R.Pending e₀ L s) (hs : s.P.places R.wt ⊆ S) (ha : 0 < A) :
    Few U m e s.P R.wt A := by
  rcases hp.reached.population with h₀|h₁
  · have hz : 0 ∈ s.P.levels R.wt := mem_image.mpr ⟨_,trace_empty _,by simp [weight]⟩
    refine ⟨0,hz,card_image_le.trans ((Node.shift_card _ _).trans ?_)⟩
    rw [h₀]
    change (Node.root α R.offset).copies ≤ A
    simpa only [Node.copies,Node.root,Node.traces_nil,card_singleton] using (show 1 ≤ A from ha)
  unfold Few
  by_contra! hx
  have hy : s.P.levels R.wt ⊆ (s.label R.wt).violations U m e S A := by
    intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr (Node.level_lt hj),?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hs (Node.place hy hj)
    rw [labels_eq]
    exact hx j hj
  have hl := s.P.active_le R.pos
  rw [Fintype.card_coe] at hl
  exact h.not_ge (h₁.trans (Nat.pow_le_pow_left (hl.trans (card_le_card hy)) _))

theorem actual (h : R.Reached s) :
    s.P.places R.wt ⊆ (s.label R.wt).sites R.word R.color := by
  rw [sites,Stage.label,region_eq]
  exact h.feasible.homogeneous

end Address
end
end Erdos1183.Tree

