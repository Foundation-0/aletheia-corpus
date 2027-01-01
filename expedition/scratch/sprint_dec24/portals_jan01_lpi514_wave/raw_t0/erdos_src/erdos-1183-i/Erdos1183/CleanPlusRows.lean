import Erdos1183.CleanPlusLoad

/-! The sign key projects to the fine key in any later band
above the retained prefix. Its row load therefore remains two. -/
namespace Erdos1183.Word.Layout
open Finset Erdos1183.Tree.Many Erdos1183.Tree.Dyadic Erdos1183.Terminal
open scoped Classical
noncomputable section

variable {U : Layout} {a i j r H M d n e₀ B : ℕ} {F : Profile B}

theorem Moving.sign_row (h : U.Moving H j M) (hd : U.Band j d)
    (ha : a ≤ j) (hi : i ≤ j) (τ : ℤ) (x : ℕ) :
    Loads (fun y : ℕ => U.plus H a i (τ+y)) (row x d M) 2 := by
  intro v
  have hh := h.twice (f := U.plus H a i) ha hd
    (fun _ _ he => key_eq.mpr ((key_eq.mp he).mono le_rfl hi le_rfl)) (τ+x) v
  apply le_trans _ hh
  refine le_trans ?_ (card_image_le (f := fun k : ℕ => x+k*d))
  apply card_le_card
  intro z hz
  obtain ⟨hs,he⟩ := mem_filter.mp hz
  obtain ⟨k,hk,rfl⟩ := mem_row.mp hs
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by simpa [add_assoc] using he⟩,rfl⟩

theorem sign_geometry (hh : r ≤ H) (hn : n ≤ U.D r)
    (hc : signLoad U a r ≤ 2^units (Nat.log 2 n) F.R)
    (hm : ∀ d, 0 < d → e₀ ≤ d → d < n →
      ∃ j, a ≤ j ∧ i ≤ j ∧ U.Band j d ∧ U.Moving H j (2*Nat.log 2 n))
    (τ : ℤ) (x : ℕ) :
    Profile.Geometry F (fun y : ℕ => U.plus H a i (τ+y))
      (interval x n) n e₀ (signLoad U a r) := by
  refine ⟨diameter _ _,(interval_card _ _).le,
    sign_load hh (Profile.fits_interval hn) a i τ,hc,?_⟩
  intro h hv d hd he y hy u
  by_cases ht : 0 < h
  · obtain ⟨j,ha,hi,hj,hg⟩ := hm d hd he (Profile.fits_step hy ht)
    exact (card_le_card (filter_subset_filter _ (row_sub hv))).trans (hg.sign_row hj ha hi τ y u)
  · exact (card_filter_le _ _).trans ((row_card hd).le.trans (by omega))

end
end Erdos1183.Word.Layout
