import Erdos1183.WordTwice

/-! Fixed-step frequency of rows with any repeated coarse reading.
The cost of the pair of time indices is explicit. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


def Pane.Rare (A : Pane) (Z : ℕ) :=
  ∀ {D a b N H : ℤ} {T : Finset ℤ}, 0 ≤ N → 0 ≤ H → 0 < D →
  (∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N) → |b-a| ≤ H*N →
  (∀ x ∈ T, A.rough ((x+b)/D) = A.rough ((x+a)/D)) →
  (∀ x ∈ T, ¬ (A.P:ℤ) ∣ travel D a b x) →
  (T.card : ℤ)*Z ≤ (16+56*H)*N

theorem Pane.Fits.rare {a m L w R z M Z : ℕ} [NeZero R] {banned : Finset ℕ}
    {S : Data a m L w R banned} (h : Pane.Fits S z) (hv : h.pane.Valid M)
    (hz : z*Z ≤ S.q) : h.pane.Rare Z := by
  intro D a b N H T hn hh hd hs ho he hg
  have he' := Data.count_starts (U := S) (z := z) (M' := M) hv
    (by have := h.ha; omega) h.hm h.hz h.hza h.hwide h.hw hn hh hd hs ho he hg
  have hv' : (z:ℤ)*Z ≤ S.q := by exact_mod_cast hz
  apply le_of_mul_le_mul_right _ (by exact_mod_cast h.hz : (0:ℤ) < z)
  rw [mul_assoc,mul_comm (Z:ℤ)]
  exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans he'

namespace Layout

variable {U : Layout} {H a i M Z : ℕ} {d N : ℤ} {s : Finset ℤ}

def echoes (U : Layout) (H a i M : ℕ) (x d : ℤ) :=
  ∃ r t : ℕ, r < t ∧ t ≤ M ∧ U.V H a i (x+t*d) = U.V H a i (x+r*d)

theorem Moving.repeats_rare (h : U.Moving H i M) (ha : a ≤ i) (hd : U.Band i d)
    (hz : U.P i ≠ 1 → (U.slot i).Rare Z) (hn : d ≤ N)
    (hs : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ N)
    (he : ∀ x ∈ s, U.echoes H a i M x d) :
    (s.card:ℤ)*Z ≤ ((M:ℤ)+1)^2*((16+56*(M:ℤ))*N) := by
  have hp := hd.pos
  have hp' := hp.trans_le hn
  rcases s.eq_empty_or_nonempty with h0|⟨x,hx⟩
  · rw [h0,card_empty,Nat.cast_zero,zero_mul]; positivity
  choose! r t hr ht hf using he
  let tag := fun x => (r x,t x)
  have hc : (s.image tag).card ≤ (M+1)^2 := by
    have hu : s.image tag ⊆ range (M+1) ×ˢ range (M+1) := image_subset_iff.mpr (by
      intro z hz
      have := hr z hz
      have := ht z hz
      dsimp only [tag]
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
    exact (card_le_card hu).trans_eq (by rw [card_product,card_range,sq])
  have hv (z : ℤ) (hz : z ∈ s) : U.Alias i (z+t z*d) (z+r z*d) := by
    obtain ⟨h1,h2⟩ := hd.dist (r := r z) (t := t z) (M := M) (by omega) (by exact_mod_cast hr z hz)
      (by exact_mod_cast ht z hz) z
    exact h.detect ha h1 h2 (hf z hz)
  have hu : ((s.image tag).card:ℤ) ≤ ((M:ℤ)+1)^2 := by exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (16+56*(M:ℤ))*N))
  apply fiber_count tag
  intro p hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
  have ho : |(t y:ℤ)*d-r y*d| ≤ (M:ℤ)*N := by
    have h1 := hr y hy
    have h2 := ht y hy
    rw [← sub_mul,abs_of_pos (mul_pos (by omega) hd.pos)]
    exact mul_le_mul (by omega) hn hd.pos.le (by positivity)
  have hw (z : ℤ) (hz : z ∈ s.filter fun z => tag z = tag y) :
      U.Alias i (z+t y*d) (z+r y*d) := by
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    rw [← h1,← h2]
    exact hv z hz
  exact hz (hv x hx).active hp'.le (Int.natCast_nonneg M)
    (by exact_mod_cast U.pos i : (0:ℤ) < U.D i)
    (fun _ h1 _ h2 => hs _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1) ho
    (fun z hz => (hw z hz).rough) (fun z hz => (hw z hz).nonwrap)

end Layout
end
end Erdos1183.Word
