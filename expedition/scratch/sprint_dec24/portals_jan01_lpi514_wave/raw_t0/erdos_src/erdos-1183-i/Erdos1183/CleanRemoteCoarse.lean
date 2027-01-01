import Erdos1183.CleanRemotePair

/-! A paired test may request a coarser fair key than the one used
to sample the sites. This also compares all single-row deficits. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Design Erdos1183.Tree Erdos1183.Tree.Remote
open Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Incoming
open scoped Classical
noncomputable section

variable {Ω β γ δ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {G : ℤ → β} {W : ℤ → γ} {G' : ℤ → δ} {A : Finset ℕ}
    {H H₀ B c e n J L q T b U d r C : ℕ} {v u : RunRow}

theorem deficit_mono (h : ∀ x y : ℕ, G x = G y → G' x = G' y) (v : RunRow) (j : ℕ) :
    deficit (fun x : ℕ => G x) v j ≤ deficit (fun x : ℕ => G' x) v j := by
  obtain ⟨R,hr,hi,he⟩ := representatives G' (v.sites j)
  have hv := card_le_card (image_mono (fun x : ℕ => G x) hr)
  rw [card_image_of_injOn (refined h hi)] at hv
  unfold deficit
  rw [← he,card_image_of_injOn hi]
  omega

theorem paired_restrict {S : Finset ℕ} {D : Slots}
    (h : ∀ x y : ℕ, G x = G y → G' x = G' y)
    (hp : Paired S n (fun x : ℕ => G x) (fun x : ℕ => W x) v u C r D) :
    Paired S n (fun x : ℕ => G' x) (fun x : ℕ => W x) v u C r D := by
  apply le_trans _ hp
  refine Nat.mul_le_mul_right _ (card_le_card ?_)
  intro j hj
  obtain ⟨hj,hv,hu,ht⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, Nat.eq_zero_of_le_zero ((deficit_mono h v j).trans hv.le),
    Nat.eq_zero_of_le_zero ((deficit_mono h u j).trans hu.le),ht⟩

theorem Tariff.remote_refined (h : Tariff μ E X A G W v (n-1) J L q (2^wAt n) T b U d)
    (hb : b ≤ n) (hd : 10*d ≤ 3*(v.gaps+1)) (hr : 2^r ≤ (2^wAt n)^20)
    (ho : Bits (jointOffsets v v u).card U) (hc : 2 ≤ C)
    (hg : Good H₀ B c n (uAt n) (wAt n) e (padAt n))
    (hv : v.gaps ≤ lg n) (hu : u.gaps ≤ lg n) (p : Kit H) (m : ℕ)
    (hh : ∀ x y : ℕ, G x = G y → G' x = G' y) :
    Costs μ E q (2*(n+1)) (fun ω =>
      Paired (X ω) (n-1) (fun x : ℕ => G' x) (fun x : ℕ => W x) v u C r
        ((Erdos1183.Tree.Remote.zone p m e B (n-1)).slots n)) :=
  (h.remote_pair hb hd hr ho hc hg hv hu p m).imply fun _ _ => paired_restrict hh

end
end Erdos1183.Terminal.Run
