import Erdos1183.TerminalOverlap
import Mathlib.Data.Finset.Prod

/-! A large family covered by long constant-weight Boolean intervals
forces either a pair of rows with small intersection or one long row.
The long row is covered by just two of the original intervals. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {e d r s z t b a n m : ℕ} {I G : Finset α}

omit [Fintype α] in
theorem Cube.site (h : Cube wt e I G) {x : ℕ} (hx : x ∈ row (weight wt I) e G.card) :
    ∃ J, I ⊆ J ∧ J ⊆ I ∪ G ∧ IsIdeal J ∧ weight wt J = x := by
  obtain ⟨j,hj,hx⟩ := mem_row.mp hx
  obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq hj
  have hi : I ∪ U ⊆ I ∪ G := union_subset_union (Subset.refl _) hu
  refine ⟨I ∪ U,subset_union_left,hi,h.ideal subset_union_left hi,?_⟩
  rw [add_weight wt (e := e) (Disjoint.mono_right hu h.disj) (fun x hx => h.equal x (hu hx)),hu',hx]

theorem Cube.pow_le (h : Cube wt e I G) : 2 ^ G.card ≤ (ideals α).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun U => I ∪ U) ?_ ?_
  · intro U hu
    exact mem_ideals.mpr (h.ideal subset_union_left
      (union_subset_union (Subset.refl _) (mem_powerset.mp hu)))
  · intro U hu V hv heq
    change I ∪ U = I ∪ V at heq
    have hdis : ∀ W ∈ G.powerset, ∀ x ∈ W, x ∉ I :=
      fun W hw _ h' hi => disjoint_left.mp h.disj hi (mem_powerset.mp hw h')
    ext x
    constructor
    · intro hx
      have hx' : x ∈ I ∪ U := mem_union.mpr (Or.inr hx)
      exact (mem_union.mp (heq ▸ hx' : x ∈ I ∪ V)).resolve_left (hdis U hu x hx)
    · intro hx
      have hx' : x ∈ I ∪ V := mem_union.mpr (Or.inr hx)
      exact (mem_union.mp (heq.symm ▸ hx' : x ∈ I ∪ U)).resolve_left (hdis V hv x hx)

def Attached (wt : α → ℕ) (e r b n : ℕ) : Prop :=
  ∃ I G, Cube wt e I G ∧ r ≤ G.card ∧ weight wt I = b ∧ G.card = n

theorem Attached.pow_le (h : Attached wt e r b n) : 2 ^ n ≤ (ideals α).card := by
  obtain ⟨I,G,hc,-,-,rfl⟩ := h
  exact hc.pow_le

omit [Fintype α] in
theorem Attached.site (h : Attached wt e r b n) {x : ℕ} (hx : x ∈ row b e n) :
    ∃ I G J, Cube wt e I G ∧ r ≤ G.card ∧ I ⊆ J ∧ J ⊆ I ∪ G ∧ IsIdeal J ∧ weight wt J = x := by
  obtain ⟨I,G,hc,hr,rfl,rfl⟩ := h
  exact ⟨I,G,_,hc,hr,(hc.site hx).choose_spec⟩


omit [DecidableEq α] in
/-- If all attached rows meet pairwise, every rank lies on a single
grid whose entire span is supplied by its extreme rows. -/
theorem attached_grid (he : 0 < e) (hn : ∃ b n, Attached wt e r b n)
    (hint : ∀ a n b m, Attached wt e r a n → Attached wt e r b m →
      (row a e n ∩ row b e m).Nonempty) :
    ∃ a N n b m, Grid wt e r a N ∧ Attached wt e r a n ∧ Attached wt e r b m ∧
      row a e N ⊆ row a e n ∪ row b e m := by
  let C := (ideals α ×ˢ (univ : Finset (Finset α))).filter
    (fun p => Cube wt e p.1 p.2 ∧ r ≤ p.2.card)
  let lo := fun p : Finset α × Finset α => weight wt p.1
  let hi := fun p : Finset α × Finset α => weight wt p.1 + p.2.card * e
  have hm : ∀ I G, Cube wt e I G → r ≤ G.card → (I,G) ∈ C := by
    intro I G hc hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_ideals.mpr hc.bottom,mem_univ _⟩,hc,hs⟩
  have hn' : C.Nonempty := by
    obtain ⟨_,_,I,G,hc,hr,-,-⟩ := hn
    exact ⟨_,hm _ _ hc hr⟩
  have ha : ∀ p ∈ C, Attached wt e r (lo p) p.2.card := by
    intro p hp
    obtain ⟨hc,hr⟩ := (mem_filter.mp hp).2
    exact ⟨_,_,hc,hr,rfl,rfl⟩
  obtain ⟨p,hp,hp'⟩ := exists_min_image C lo hn'
  obtain ⟨q,hq,hq'⟩ := exists_max_image C hi hn'
  obtain ⟨j,hj,hb⟩ := row_align he (hp' q hq) (hint _ _ _ _ (ha p hp) (ha q hq))
  refine ⟨lo p,j+q.2.card,p.2.card,lo q,q.2.card,?_,ha p hp,ha q hq,row_union hj hb⟩
  intro I G hc hr
  have hC := hm I G hc hr
  obtain ⟨i,-,hx⟩ := row_align he (hp' _ hC) (hint _ _ _ _ (ha p hp) (ha _ hC))
  have hhi := hq' _ hC
  change weight wt I + G.card * e ≤ lo q + q.2.card * e at hhi
  change weight wt I = lo p + i * e at hx
  rw [hx,hb,Nat.add_assoc,Nat.add_assoc,← Nat.add_mul,← Nat.add_mul] at hhi
  exact ⟨i,hx,Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hhi) he⟩


/-- A pair needing the two-row estimate. The parameter r is the minimum
number of gaps in each row. -/
def Separated (wt : α → ℕ) (ok : ℕ → Prop) (r : ℕ) : Prop :=
  ∃ e a n d b m, ok e ∧ ok d ∧ Attached wt e r a n ∧ Attached wt d r b m ∧
    2 * (row a e n ∩ row b d m).card ≤ max n m + 2

/-- A single row of t+1 gaps needing the one-row estimate.
Every site has an attached witness at the same step. -/
def Long (wt : α → ℕ) (ok : ℕ → Prop) (r t : ℕ) : Prop :=
  ∃ e a n b m, ok e ∧ Attached wt e r a n ∧ Attached wt e r b m ∧
    row a e (t+1) ⊆ row a e n ∪ row b e m

theorem rows_or_pair (hw : ∀ x, 0 < wt x) (ok : ℕ → Prop) (ho : ∀ e, ok e → 0 < e)
    (A : Finset (Finset α)) (ha : ∀ J ∈ A, ∃ e, ok e ∧ Covered wt e s J)
    (hsize : 2 ^ t < A.card) (hg : t ≤ s + z) (hlevels : r + (z + 1) * z ≤ s) :
    Separated wt ok r ∨ Long wt ok r t := by
  by_cases h : Separated wt ok r
  · exact Or.inl h
  right
  have hlarge : ∀ e d a b n m, ok e → ok d → Attached wt e r a n →
      Attached wt d r b m → max n m + 2 < 2 * (row a e n ∩ row b d m).card := by
    intro e d a b n m he hd ha hb
    exact lt_of_not_ge fun hn => h ⟨e,a,n,d,b,m,he,hd,ha,hb,hn⟩
  obtain ⟨J,hJ⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hsize)
  obtain ⟨e,he,I,G,hc,hs,-,-⟩ := ha J hJ
  have he' : Attached wt e r (weight wt I) G.card := ⟨I,G,hc,by omega,rfl,rfl⟩
  have hmeet : ∀ a n b m, Attached wt e r a n → Attached wt e r b m →
      (row a e n ∩ row b e m).Nonempty := by
    intro a n b m ha hb
    have := hlarge _ _ _ _ _ _ he he ha hb
    exact card_pos.mp (by omega)
  obtain ⟨a,N,n,b,m,g,hp,hq,hu⟩ := attached_grid (ho e he) ⟨_,_,he'⟩ hmeet
  have hN : t < N := by
    by_contra! hN
    have hcov : ∀ K ∈ A, Covered wt e s K := by
      intro K hK
      obtain ⟨d,hd,hcov⟩ := ha K hK
      suffices e = d by simpa [this] using hcov
      obtain ⟨U,H,hc',hs',-,-⟩ := hcov
      have hd' : Attached wt d r (weight wt U) H.card := ⟨U,H,hc',by omega,rfl,rfl⟩
      exact common_step (hlarge _ _ _ _ _ _ he hd he' hd')
    have hcount := g.family_count hw (ho e he) (hN.trans hg) hlevels A hcov
    exact Nat.not_le_of_gt hsize (hcount.trans (Nat.pow_le_pow_right (by decide) hN))
  exact ⟨e,a,n,b,m,he,hp,hq,(row_sub (Nat.succ_le_of_lt hN)).trans hu⟩

end Erdos1183.Terminal
