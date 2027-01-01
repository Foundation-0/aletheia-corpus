import Erdos1183.TreeTop

/-! Bound the incoming rank count before either heavy or light
classification. A single good horizontal start and padded rectangle
tests at the individual copies suffice. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L m e H c B K j n x y Q : ℕ} {U : Layout} {p : Kit H}
    {P : Node α} {wt : α → ℕ} {S : Finset ℕ} {w : ℕ → Bool} {b : Bool} {N : ℕ}

def labels (U : Layout) (m e : ℕ) (P : Node α) (j t : ℕ) :=
  U.W m e (P.base+t+j)

def Few (U : Layout) (m e : ℕ) (P : Node α) (wt : α → ℕ) (B : ℕ) :=
  ∃ j ∈ P.levels wt, ((P.shifts wt).image (labels U m e P j)).card ≤ B

def Padded (P : Node α) (wt : α → ℕ) (d K : ℕ) :=
  ∀ t ∈ P.shifts wt, RectangleFree ((P.places wt).filter fun z =>
    |(z:ℤ) - (P.base+t:ℕ)| ≤ (d:ℤ)+P.length wt) K

theorem label_gap (ht : Truncated U m c (P.footprint wt))
    (hf : P.Feasible wt w b N) (hj : j ∈ P.levels wt)
    (hx : x ∈ P.shifts wt) (hy : y ∈ P.shifts wt)
    (he : labels U m e P j x = labels U m e P j y) :
    |(x:ℤ)-y| < U.D c := by
  have h₁ := (mem_filter.mp (hf.homogeneous (Node.place hx hj))).1
  have h₂ := (mem_filter.mp (hf.homogeneous (Node.place hy hj))).1
  have hv := ht.gap h₁ h₂ (e := e) (by simpa [labels] using he)
  rw [abs_lt] at hv ⊢
  omega

theorem Padded.few (ha : Padded P wt (U.D c) K)
    (hl : K < (P.levels wt).card)
    (ht : Truncated U m c (P.footprint wt))
    (hf : P.Feasible wt w b N) (hh : Few U m e P wt B) :
    (P.shifts wt).card ≤ B*K := by
  obtain ⟨j,hj,hb⟩ := hh
  let key := labels U m e P j
  let F := fun a => (P.shifts wt).filter fun x => key x = a
  let X := (P.shifts wt).image key
  have hs : P.shifts wt ⊆ X.biUnion F :=
    fun z hz => mem_biUnion.mpr ⟨_,mem_image_of_mem key hz,mem_filter.mpr ⟨hz,rfl⟩⟩
  apply (card_le_card hs).trans
  refine (Tree.union_cost X F ?_).trans (Nat.mul_le_mul_right _ hb)
  intro a ha'
  obtain ⟨t,ht',rfl⟩ := mem_image.mp ha'
  by_contra! he
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq he
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hl
  apply ha t ht' P.base A V hc hv
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp (hA hx)
  have hd := label_gap ht hf hj hx ht' he
  have hl := Node.level_lt (hV hy)
  refine mem_filter.mpr ⟨Node.place hx (hV hy),?_⟩
  rw [abs_lt] at hd
  rw [abs_le]
  omega


theorem shift_bound (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global p m R.F.c) R.wt Q s ≤ R.cross s)
    (hc : R.F.c ≤ c) (hr : limit R.B (s.P.length R.wt) ≤ rank c)
    (hk : K^12 < s.P.length R.wt) (hb : 0 < B*K)
    (ha : Padded s.P R.wt (p.book.D c) K) (hu : Few p.book m e s.P R.wt B) :
    (s.P.shifts R.wt).card ≤ B*K := by
  rcases hp.reached.population with hs|hs
  · subst s
    apply (Node.shift_card _ _).trans
    change (Node.root α R.offset).copies ≤ _
    simpa only [Node.copies,Node.root,Node.traces_nil,card_singleton] using (show 1 ≤ B*K by omega)
  apply ha.few _ (truncate hg hp hz hc hr) hp.reached.feasible hu
  refine lt_of_lt_of_le ?_ (s.P.active_le R.pos)
  rw [Fintype.card_coe]
  exact Nat.lt_of_not_ge fun h => hk.not_ge (hs.trans (Nat.pow_le_pow_left h _))

end
end Erdos1183.Tree.Remote


