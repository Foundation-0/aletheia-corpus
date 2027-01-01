import Erdos1183.TerminalBox

/-! Apply the same modular sweep to the two sides of an ideal.
Freeing the column first allows sweeping the entire remaining side. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {a e N Q T g A M : ℕ} {B U C V I J P X Y H : Finset α}

/-- Every step taken by the modular sweep fits inside the column width. -/
def Small (wt : α → ℕ) (B U : Finset α) (e Q N : ℕ) : Prop :=
  ∀ x ∈ U \ B, e ∣ Q * wt x ∧ Q * wt x ≤ N * e

omit [PartialOrder α] [Fintype α] in
theorem varying_sub (hl : B ⊆ C) (hu : V ⊆ U) : V \ C ⊆ U \ B := by
  intro x hx
  obtain ⟨hv,hc⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hu hv,fun hb => hc (hl hb)⟩

omit [PartialOrder α] [Fintype α] in
theorem Small.restrict (h : Small wt B U e Q N) (hl : B ⊆ C) (hu : V ⊆ U) (hm : N ≤ M) :
    Small wt C V e Q M := by
  intro x hx
  obtain ⟨hd,hc⟩ := h x (varying_sub hl hu hx)
  exact ⟨hd,hc.trans (Nat.mul_le_mul_right _ hm)⟩

omit [Fintype α] in
theorem dual_down (h : DownIn (α := αᵒᵈ) P X) : DownIn P (P \ X) := by
  refine ⟨sdiff_subset,?_⟩
  intro x y hx hy hxy
  obtain ⟨hpy,hny⟩ := mem_sdiff.mp hy
  exact mem_sdiff.mpr ⟨hx,fun hxx => hny (h.closed hpy hxx hxy)⟩

theorem Anchor.descend (h : Anchor wt S B U a e N) (hv : Valid B U)
    (he : 0 < e) (hQ : 0 < Q) (hs : Small wt B U e Q N)
    (hi : I ∈ box B U) (hdeg : ∀ x ∈ I \ B, (below Y x).card ≤ g)
    (hcost : ∀ y ∈ Y, T*e ≤ Q*weight wt (above (I \ B) y)) :
    ∃ k b, (Y.card - Q*g)*T ≤ Q*g*k ∧ b + k*e = a + weight wt I ∧
      row b e (k+N) ⊆ S := by
  obtain ⟨hi',hl,hu⟩ := mem_box.mp hi
  have hvalid : Valid B I := ⟨hv.lo,hi',hl⟩
  have hs' := hs.restrict (Subset.refl B) hu (le_refl N)
  obtain ⟨R,k,hk,hr⟩ := modular_sweep (wt := wt) (N := N) (I \ B) he hQ
    (fun x hx => (hs' x hx).1) (fun x hx => (hs' x hx).2)
  have hn := hk.displacement he hr hcost hdeg
  refine ⟨k,a + weight wt B + weight wt R,hn,?_,?_⟩
  · have hl' := weight_sdiff_add wt hl
    have := hk.total
    omega
  · apply hk.forward
    intro X hx
    have hh := h _ (box_sub (Subset.refl _) hu (hvalid.add_down hx))
    have hd : Disjoint B X :=
      disjoint_left.mpr fun _ hb hx' => (mem_sdiff.mp (hx.sub hx')).2 hb
    rwa [weight_union _ hd,← Nat.add_assoc] at hh

theorem Anchor.ascend (h : Anchor wt S B U a e N) (hv : Valid B U)
    (he : 0 < e) (hQ : 0 < Q) (hs : Small wt B U e Q N)
    (hi : I ∈ box B U) (hdeg : ∀ x ∈ U \ I, (above Y x).card ≤ g)
    (hcost : ∀ y ∈ Y, T*e ≤ Q*weight wt (below (U \ I) y)) :
    ∃ k, (Y.card - Q*g)*T ≤ Q*g*k ∧ row (a + weight wt I) e (k+N) ⊆ S := by
  obtain ⟨hi',hl,hu⟩ := mem_box.mp hi
  have hvalid : Valid I U := ⟨hi',hv.hi,hu⟩
  have hs' := hs.restrict hl (Subset.refl U) (le_refl N)
  obtain ⟨R,k,hk,hr⟩ := modular_sweep (α := αᵒᵈ) (wt := wt) (N := N) (U \ I) he hQ
    (fun x hx => (hs' x hx).1) (fun x hx => (hs' x hx).2)
  have hn := Sweep.displacement (α := αᵒᵈ) (Y := Y) (g := g) (T := T) hk he hr hcost hdeg
  refine ⟨k,hn,?_⟩
  apply Sweep.backward (α := αᵒᵈ) hk
  intro X hx
  have hh := h _ (box_sub hl (Subset.refl _) (hvalid.add_down (dual_down hx)))
  have hd : Disjoint I ((U \ I) \ X) :=
    disjoint_left.mpr fun _ hb hx' => (mem_sdiff.mp (mem_sdiff.mp hx').1).2 hb
  rwa [weight_union _ hd,← Nat.add_assoc] at hh


omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem noncostly {y : α} (hw : ∀ x, 0 < wt x) (hQ : 0 < Q)
    (hd : ∀ x ∈ X, e ∣ Q*wt x) (hy : y ∈ X)
    (hc : Q*weight wt X < T*e) :
    X.card ≤ T ∧ wt y ≤ T*e := by
  have hsize : X.card*e < T*e := by
    calc
      X.card*e = ∑ _x ∈ X, e := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, Q*wt x := sum_le_sum fun x hx =>
        Nat.le_of_dvd (Nat.mul_pos hQ (hw x)) (hd x hx)
      _ = Q*weight wt X := by rw [weight,Finset.mul_sum]
      _ < T*e := hc
  have hy' : wt y ≤ weight wt X := by
    simpa [weight] using weight_mono wt (singleton_subset_iff.mpr hy)
  exact ⟨(Nat.lt_of_mul_lt_mul_right hsize).le,
    hy'.trans ((Nat.le_mul_of_pos_left _ hQ).trans hc.le)⟩

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem RowBound.down_room {b c k n i : ℕ} (hc : RowBound S e A)
    (h : row a e n ⊆ S) (hm : A+i ≤ n+M) (hj : c = a+i*e)
    (hb : b+k*e = c) (hh : row b e (k+N) ⊆ S) : k ≤ M := by
  have := hc.cross hh h (Nat.le_add_right _ _) (hb.trans hj)
  omega

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem RowBound.up_room {c k n i : ℕ} (hc : RowBound S e A)
    (h : row a e n ⊆ S) (hm : A ≤ i+M) (hi : i ≤ n) (hj : a+i*e = c+N*e)
    (hh : row c e (k+N) ⊆ S) : k ≤ M := by
  have := hc.cross h hh hi hj
  omega

end Erdos1183.Terminal
