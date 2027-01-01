import Erdos1183.TreeActive
import Erdos1183.TerminalRows

/-! Many arithmetic-progression starts. When a flat antichain remains
optional throughout a time block, adjoining its strict predecessors to
both required ideals produces two comparable cube bases. This avoids
having to isolate any convex-hull factor. -/

namespace Erdos1183.Tree.Active
open Finset Terminal
open scoped Classical BigOperators

/-- There are at most m/R eligible starts in any interval of m ranks
once the number of successes exceeds s. Rows contain h+1 sites. -/
def Starts (S : Finset ℕ) (h s R : ℕ) : Prop :=
  ∀ e, 0 < e → ∀ l m, ∀ U ⊆ range (m+1), s < U.card →
    (∀ u ∈ U, row (l+u) e h ⊆ S) → U.card * R ≤ m+1

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {I J G : Finset α} {a h e s R A b t : ℕ} {S : Finset ℕ} {wt : α → ℕ}

omit [Fintype α] in
theorem row_supported (hc : Cube wt e I G)
    (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S) (hg : h ≤ G.card) :
    row (a + weight wt I) e h ⊆ S := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  obtain ⟨J,_,_,hj,he⟩ := hc.site (mem_row.mpr ⟨j,hj.trans hg,rfl⟩)
  have h := hs J hj
  rwa [he,← Nat.add_assoc] at h

omit [Fintype α] in
theorem start_weight (hstarts : Starts S h s R) (hR : 0 < R)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (hl : Cube wt e I G) (hr : Cube wt e J G) (he : 0 < e) (hg : h ≤ G.card)
    (hn : s ≤ (J \ I).card) :
    s*R ≤ weight wt (J \ I) := by
  obtain ⟨U,hU⟩ := factor_exists hw hl.bottom hr.bottom hn
  have hu : U ⊆ range (weight wt (J \ I)+1) := by
    intro u hu
    obtain ⟨X,hx,_,rfl⟩ := hU.hit u hu
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (weight_mono wt hx))
  have h1 : ∀ u ∈ U, row (a+weight wt I+u) e h ⊆ S := by
    intro u hu
    obtain ⟨X,hx,hi,rfl⟩ := hU.hit u hu
    have hc : Cube wt e (I ∪ X) G :=
      ⟨hi,disjoint_union_left.mpr ⟨hl.disj,hr.disj.mono_left (hx.trans sdiff_subset)⟩,
       fun _ _ hxy hy => mem_union_left _ (hl.base hxy hy),hl.equal⟩
    have hd : Disjoint I X := disjoint_sdiff.mono_right hx
    have h2 := row_supported hc hs hg
    rwa [weight,sum_union hd,← Nat.add_assoc] at h2
  have h2 := hstarts e he _ _ U hu (by rw [hU.size];omega) h1
  rw [hU.size,Nat.succ_mul] at h2
  omega

noncomputable def base (G : Finset α) (t : ℕ) := required α t ∪ predSet G

theorem base_cube (hf : Flat wt e G) (hg : G ⊆ optional α t) :
    Cube wt e (base G t) G := by
  have h := hf.pred_cube
  have hd : Disjoint (required α t) G :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hg hy)).2 hx
  exact ⟨(required_ideal _ _).union h.bottom,disjoint_union_left.mpr ⟨hd,h.disj⟩,
    fun _ _ hxy hy => mem_union_right _ (h.base hxy hy),hf.equal⟩

theorem base_inside (hg : G ⊆ optional α t) : base G t ⊆ possible α t := by
  refine union_subset (required_possible _ le_rfl) ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_predSet.mp hx
  exact mem_possible.mpr
    ((first_strict.monotone hxy.le).trans (mem_optional.mp (hg hy)).1)

theorem base_diff (hl : G ⊆ optional α t) (ha : Cap α A) (ht : t+b ≤ Fintype.card α)
    (hs : s+2*A ≤ b) :
    s ≤ (base G (t+b) \ base G t).card := by
  have h1 := (card_le_card (base_inside hl)).trans (ha.gap (t := t) (by omega))
  have h2 := card_required α (show t ≤ Fintype.card α by omega)
  have h3 := (card_possible α ht).trans (ha.gap ht)
  have h4 : (required α (t+b)).card ≤ (base G (t+b)).card := card_le_card subset_union_left
  have he : base G t ⊆ base G (t+b) :=
    union_subset_union (required_mono α (Nat.le_add_right _ _)) Subset.rfl
  rw [card_sdiff_of_subset he]
  omega

theorem base_sub (G : Finset α) (t b : ℕ) :
    base G (t+b) \ base G t ⊆ required α (t+b) \ required α t := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨(mem_union.mp h1).resolve_right (fun h => h2 (mem_union_right _ h)),
    fun h => h2 (mem_union_left _ h)⟩

theorem block_weight (hu : Starts S h s R) (hR : 0 < R)
    (hw : ∀ x, 0 < wt x) (hs : ∀ J, IsIdeal J → a+weight wt J ∈ S)
    (ha : Cap α A) (ht : t+b ≤ Fintype.card α) (hb : s+2*A ≤ b)
    (he : 0 < e) (hf : Flat wt e G) (hn : h ≤ G.card)
    (hl : G ⊆ optional α t) (hr : G ⊆ optional α (t+b)) :
    s*R ≤ weight wt (required α (t+b) \ required α t) :=
  (start_weight hu hR hw hs (base_cube hf hl) (base_cube hf hr)
    he hn (base_diff hl ha ht hb)).trans (weight_mono wt (base_sub G t b))

end Erdos1183.Tree.Active

