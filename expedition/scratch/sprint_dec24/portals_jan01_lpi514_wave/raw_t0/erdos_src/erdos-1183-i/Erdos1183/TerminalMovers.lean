import Erdos1183.TerminalGroup

/-! In the ordinary RUN case a single representative antichain works
for every boundary item and for every covered trace. The full family
varies on at most A sites by the common-grid mover bound. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {ok : ℕ → Prop}
variable {a b e m n r s z A : ℕ} {I J V : Finset α}

noncomputable def idealWeights (wt : α → ℕ) : Finset ℕ :=
  (ideals α).image (weight wt)

omit [DecidableEq α] in
@[simp] theorem mem_idealWeights {a : ℕ} :
    a ∈ idealWeights wt ↔ ∃ I, IsIdeal I ∧ weight wt I = a := by
  simp [idealWeights]

theorem Attached.subset (h : Attached wt e r b n) :
    row b e n ⊆ idealWeights wt := by
  intro x hx
  obtain ⟨_,_,J,-,-,-,-,hj,he⟩ := h.site hx
  exact mem_idealWeights.mpr ⟨J,hj,he⟩

def CommonMovers {α : Type*} (P : Finset α → Prop) (V : Finset α) : Prop :=
  ∀ I, P I → ∀ J, P J → ∀ x, x ∉ V → (x ∈ I ↔ x ∈ J)

omit [PartialOrder α] [Fintype α] in
theorem CommonMovers.equal {P : Finset α → Prop} (h : CommonMovers P V)
    (hi : P I) (hj : P J) (he : V ∩ I = V ∩ J) : I = J := by
  ext x
  by_cases hx : x ∈ V
  · have hh : x ∈ V ∩ I ↔ x ∈ V ∩ J := by rw [he]
    simpa [hx] using hh
  · exact h I hi J hj x hx

omit [PartialOrder α] in
theorem varies_hull (P : Finset α → Prop) : CommonMovers P (hull P \ core P) := by
  intro I hi J hj x hx
  constructor
  · intro hm
    by_contra hn
    exact hx (mem_sdiff.mpr ⟨subset_hull hi hm,fun hc => hn (core_subset hj hc)⟩)
  · intro hm
    by_contra hn
    exact hx (mem_sdiff.mpr ⟨subset_hull hj hm,fun hc => hn (core_subset hi hc)⟩)

theorem common_movers (hw : ∀ x, 0 < wt x) (ho : ∀ e, ok e → 0 < e)
    (hcap : ∀ e, ok e → RowBound (idealWeights wt) e A)
    (hg : A ≤ s+z) (hl : r+(z+1)*z ≤ s) (hn : ¬Separated wt ok r)
    (hcov : CoveredAt wt ok s J) :
    ∃ e G V, ok e ∧ Flat wt e G ∧ s ≤ G.card ∧ G ⊆ V ∧ V.card ≤ A ∧
      CommonMovers (CoveredAt wt ok s) V := by
  have hlarge : ∀ e d a b n m, ok e → ok d → Attached wt e r a n →
      Attached wt d r b m → max n m + 2 < 2 * (row a e n ∩ row b d m).card := by
    intro e d a b n m he hd ha hb
    exact lt_of_not_ge fun hh => hn ⟨e,a,n,d,b,m,he,hd,ha,hb,hh⟩
  obtain ⟨e,he,I,G,hc,hs,hJ,hJ'⟩ := hcov
  have he' : Attached wt e r (weight wt I) G.card := ⟨I,G,hc,by omega,rfl,rfl⟩
  have hmeet : ∀ a n b m, Attached wt e r a n → Attached wt e r b m →
      (row a e n ∩ row b e m).Nonempty := by
    intro a n b m ha hb
    have := hlarge _ _ _ _ _ _ he he ha hb
    exact card_pos.mp (by omega)
  obtain ⟨a,N,n,b,m,g,hp,hq,hu⟩ := attached_grid (ho e he) ⟨_,_,he'⟩ hmeet
  have hN := hcap e he (hu.trans (union_subset hp.subset hq.subset))
  let V := hull (Covered wt e s) \ core (Covered wt e s)
  have hcard : V.card ≤ A := (g.mover_count hw (ho e he) (hN.trans hg)
    hl (hc.bottom_covered hs)).trans hN
  have hsub : G ⊆ V := by
    intro x hx
    exact mem_sdiff.mpr ⟨subset_hull (hc.top_covered hs) (mem_union_right _ hx),
      fun h => disjoint_left.mp hc.disj (core_subset (hc.bottom_covered hs) h) hx⟩
  have hall : ∀ K, CoveredAt wt ok s K → Covered wt e s K := by
    rintro K ⟨d,hd,hcov⟩
    suffices e = d by simpa [this] using hcov
    obtain ⟨U,H,hc',hs',-,-⟩ := hcov
    have hd' : Attached wt d r (weight wt U) H.card := ⟨U,H,hc',by omega,rfl,rfl⟩
    exact common_step (hlarge _ _ _ _ _ _ he hd he' hd')
  exact ⟨e,G,V,he,hc.flat,hs,hsub,hcard,fun I hi J hj =>
    varies_hull _ I (hall I hi) J (hall J hj)⟩

end Erdos1183.Terminal
