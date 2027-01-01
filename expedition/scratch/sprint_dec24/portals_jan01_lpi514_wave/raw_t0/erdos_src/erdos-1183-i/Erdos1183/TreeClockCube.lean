import Erdos1183.TreeClockPacket

/-! A forbidden binary cube already contains a forbidden rectangle
with disjoint directions. On the chosen scales this removes the
separate local cube event from the word obligations. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Word Terminal Growth Growth.Design Terminal.Run.Recipe.Tuning Filter
open scoped Classical BigOperators
noncomputable section

variable {p d K n B H m : ℕ} {S X : Finset ℕ} {r : Address}
    {w : ℕ → Bool} {b : Bool} {F : Dyadic.Profile B}

theorem cube (h : RectangleFree S K) (hd : 2*d ≤ p) (hk : K < 2^d) : CubeFree S p := by
  intro wt a hs hx
  have hsize (Y : Finset (Fin p)) (hy : d ≤ Y.card) :
      K+1 ≤ (Y.powerset.image (weight wt)).card := by
    have hi : Function.Injective (weight wt) :=
      fun I J he => hx _ (subset_univ _) _ (subset_univ _) he
    rw [card_image_of_injective _ hi,card_powerset]
    exact le_trans hk (Nat.pow_le_pow_right (by decide) hy)
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin p)).card from by simp;omega)
  have hz : d ≤ ((univ : Finset (Fin p)) \ Y).card := by
    rw [card_sdiff_of_subset hy,card_univ,Fintype.card_fin,hY]
    omega
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq (hsize Y hY.ge)
  obtain ⟨V,hv,hV⟩ := exists_subset_card_eq (hsize _ hz)
  apply h a U V hU hV
  intro x hux y hvy
  obtain ⟨I,hI,rfl⟩ := mem_image.mp (hu hux)
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp (hv hvy)
  have h₀ : Disjoint I J := Disjoint.mono (mem_powerset.mp hI) (mem_powerset.mp hJ)
    (disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 hy)
  simpa only [weight,sum_union h₀,Nat.add_assoc] using hs (I∪J)

theorem cube_large : ∀ᶠ n in atTop, 2*((padAt n)^2+1) ≤ uAt n := by
  have ht : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [ht.eventually (order_large.eventually (eventually_ge_atTop 24))] with n hn
  have hx : 2^(order (idx n)/3+2) ≤ powerIndex (idx n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hx
  have h₀ : 0 < 2^(order (idx n)/3) := Nat.pow_pos (by decide)
  have hp : 0 < (padAt n)^2 := by unfold padAt top;positivity
  apply le_trans (by omega : 2*((padAt n)^2+1) ≤ 4*(padAt n)^2)
  rw [padAt,top,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,uAt,parameter]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem padded_cube (h : r.Padded (r.sites w b) d (pad (padAt r.n))) (hx : 0 ∈ r.shifts)
    (hl : 2*((padAt r.n)^2+1) ≤ uAt r.n) :
    CubeFree (Dyadic.colour w b r.x r.n) (uAt r.n) := by
  have hf : RectangleFree (Dyadic.colour w b r.x r.n) (pad (padAt r.n)) := by
    intro a U V hu hv hs
    refine h 0 hx a U V hu hv ?_
    intro u hu v hv
    obtain ⟨hh,hb⟩ := mem_filter.mp (hs u hu v hv)
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    have := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Address.region_mem.mpr ⟨0,hx,i,this,by omega⟩,hb⟩,?_⟩
    rw [abs_le]
    omega
  exact cube hf hl (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end
end Erdos1183.Tree.Compare.Clock

