import Erdos1183.CleanLidEvent

/-!
Apply a terminal window to actual progressions, including rows
tested at lengths other than their caps. The resulting estimates
control the true dyadic length and the number of distinct signs.
-/
namespace Erdos1183.World.Lid.Window
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {n i a : ℕ} {r : Ray} {R : Record}
    {c : Cut} {b : Bool}

theorem cap_pos (hr : r.Fits P S) : 0 < r.size P := by
  have he : 2^r.i ≤ 2*r.size P := (hr.length ((channels (group r.i)).index r.d)).early
  have hp : 0 < 2^r.i := by positivity
  omega

variable (h : Window P S T n i R) (hi : i ≤ r.i)
    (hr : r.Fits P S) (ht : ∀ j < r.n, r.point j ∈ T)
include h hi hr ht

theorem size (hu : r.i < P.day (n+1))
    (he : ∀ j < r.n, R.output P (P.day n) (r.point j) = (b ^^ decide (a ≤ j))) :
    r.n < r.size P := by
  by_contra! hn
  let s := r.size P
  let q : Ray := {r with n := s}
  have hf : q.Full P S :=
    ⟨⟨hr.active,hr.top,hr.band,cap_pos hr,hn.trans hr.bound,hr.legal,hr.localize⟩,rfl⟩
  apply h.full q hi hu hf (fun j hj => ht j (hj.trans_le hn)) (min a s) (min_le_right ..) b
  intro j hj
  have hm : min a s ≤ j ↔ a ≤ j := by change j < s at hj; omega
  exact (he j (hj.trans_le hn)).trans (by simp only [hm])

theorem length (hu : r.i < P.day (n+1))
    (he : ∀ j < r.n, R.output P (P.day n) (r.point j) = (b ^^ decide (a ≤ j))) :
    r.n + budget r.i < lg r.d := by
  have hl : r.size P + budget r.i ≤ lg r.d :=
    (hr.length ((channels (group r.i)).index r.d)).above
  have hs := h.size hi hr ht hu he
  omega

theorem regular (hu : r.i < P.beginSign (n+1)) (hc : c ∈ cuts r.n)
    (he : ∀ j < r.n, R.output P (P.day n) (r.point j) = cutBit c j) :
    ¬r.Deficient P := fun hd => h.deficient _ hi hu hr hd ht _ hc he

theorem distinct (hu : r.i < P.beginSign (n+1)) (hc : c ∈ cuts r.n)
    (he : ∀ j < r.n, R.output P (P.day n) (r.point j) = cutBit c j) :
    ∃ I ⊆ range r.n, r.n < I.card + Kit.defect r.i ∧
      Set.InjOn (P.coarse r.i ∘ r.point) ↑I ∧ Set.InjOn (P.refined r.i ∘ r.point) ↑I ∧
      Set.InjOn (P.baseName ∘ r.point) ↑I := by
  have hh := lt_of_not_ge (h.regular hi hr ht hu hc he : ¬ (_ ≤ r.n))
  let F := Ray.main P r.i r
  obtain ⟨I,hs,hI,hv⟩ := ((range r.n : Set ℕ).surjOn_image F).exists_subset_injOn_image_eq
  lift I to Finset ℕ using (range r.n).finite_toSet.subset hs
  have hs' : I ⊆ range r.n := mod_cast hs
  have hm : (I.image F) = (range r.n).image F := coe_injective (by simpa using hv)
  have he' : ((range r.n).image F).card = I.card := hm.symm ▸ card_image_of_injOn hI
  have hg : Set.InjOn (P.coarse r.i ∘ r.point) ↑I := by
    intro j hj k hk he
    apply hI hj hk
    exact (Ray.main_at (r := r) ((mem_range.mp (hs' hj)).le.trans hr.bound)).trans
      (he.trans (Ray.main_at (r := r) ((mem_range.mp (hs' hk)).le.trans hr.bound)).symm)
  have hx : Set.InjOn (P.refined r.i ∘ r.point) ↑I :=
    fun _ hj _ hk he => hg hj hk (Layout.plus_V he)
  refine ⟨I,hs',?_,hg,hx,fun _ hj _ hk he => hx hj hk (Layout.w_plus he _ _)⟩
  rw [← he']
  exact hh

end
end Erdos1183.World.Lid.Window
