import Erdos1183.TerminalStrip

/-! Finite incompatible-item classification from horizontal tests and
the signed-bundle consequence at two lengths. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {wt : α → ℕ} {X Y : Finset α}
variable {S B : Finset ℕ} {a d s r K M C A m L Q h p : ℕ}

/-- Every sufficiently large sublist has a nonempty subset weight
occurring as the difference of a long horizontal progression. -/
def Bundles (wt : α → ℕ) (Y : Finset α) (B : Finset ℕ) (K m : ℕ) : Prop :=
  ∀ Z ⊆ Y, m ≤ Z.card → ∃ X ⊆ Z, X.Nonempty ∧ ∃ a, row a (weight wt X) K ⊆ B

omit [DecidableEq α] in
theorem Strip.heavy_count (hs : Strip S B d s r K M C A)
    (hb : Bundles wt Y B (M*K) L) (hx : X ⊆ Y) (hw : ∀ x ∈ X, r*d < M*wt x) :
    X.card < L := by
  by_contra! hn
  obtain ⟨Z,hz,⟨x,hx⟩,b,hrow⟩ := hb X hx hn
  have hle : wt x ≤ weight wt Z := by
    simpa [weight] using weight_mono wt (singleton_subset_iff.mpr hx)
  exact Nat.not_le_of_gt (hw x (hz hx)) ((Nat.mul_le_mul_left _ hle).trans (hs.stride hrow))

theorem Strip.large_order_count (hs : Strip S B d s r K M C A)
    (hm : 0 < m) (hC : 0 < C) (hM : M = 2*(m*(C+1)))
    (hb : Bundles wt Y B K m) (hx : X ⊆ Y) (hw : ∀ x ∈ X, M ≤ period d (wt x)) :
    X.card < M*m := by
  by_contra! hn
  have hD : 1 < m*(C+1) := by
    have h := Nat.le_mul_of_pos_left (C+1) hm
    omega
  rw [hM] at hn hw
  obtain ⟨j,_,Z,hz,hz',hgood⟩ := arc_select hs.pos hD hm hw hn
  obtain ⟨P,hp,hpn,b,hrow⟩ := hb Z (hz.trans hx) hz'.ge
  have hl := large_period_sum hs.pos hm hpn ((card_le_card hp).trans hz'.le)
    (fun _ h => hgood _ (hp h))
  exact Nat.not_le_of_gt hl (hs.horizontal_order hrow)

theorem Strip.middle_order_count (hs : Strip S B d s r K M C A)
    (hweights : ∀ Z ⊆ X, a+weight wt Z ∈ B)
    (hw : ∀ x ∈ X, M*wt x ≤ r*d ∧ C < period d (wt x) ∧ period d (wt x) ≤ M) :
    X.card ≤ (M+1)*(M*M) := by
  let E := fun b => X.filter fun x => period d (wt x) = b
  have hsub : X ⊆ (range (M+1)).biUnion E := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (hw x hx).2.2),
      mem_filter.mpr ⟨hx,rfl⟩⟩
  have hbound : ∀ b ∈ range (M+1), (E b).card ≤ M*M := by
    intro b hb
    have hbm := Nat.le_of_lt_succ (mem_range.mp hb)
    by_contra! hh
    have hn : (E b).Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt hh)
    obtain ⟨u,hu⟩ := hn
    have hbu := (mem_filter.mp hu).2
    have hpos : 0 < b := hbu ▸ period_pos hs.pos (wt u)
    have hd : ∀ x ∈ E b, d ∣ b*wt x := by
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact period_zero _ _
    obtain ⟨x,hx,Z,hz,hsize,hres⟩ := equal_group hpos hd
      ((Nat.mul_le_mul hbm hbm).trans hh.le)
    have hzx : Z ⊆ X := hz.trans (filter_subset _ _)
    obtain ⟨hxx,heq⟩ := mem_filter.mp hx
    have hlt := (hw x hxx).2.1
    have he : period d (wt x) ≤ Z.card := heq.le.trans hsize.ge
    have hle := hs.repetition (X := Z) (fun T ht => hweights T (ht.trans hzx))
      (hw x hxx).2.2 he (fun y hy => ⟨(hw y (hzx hy)).1,hres y hy⟩)
    exact Nat.not_le_of_gt hlt hle
  simpa using union_cost hsub hbound

theorem period_compatible (hd : 0 < d) (hM : 0 < M)
    (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q) (hh : Q*Q*r ≤ M*h)
    {w : ℕ} (hsmall : M*w ≤ r*d) (hlo : period d w ≤ C) :
    d ∣ Q*w ∧ Q*(Q*w) ≤ h*d := by
  refine ⟨(period_iff hd).mp (hQ _ (period_pos hd _) hlo),?_⟩
  apply Nat.le_of_mul_le_mul_left _ hM
  calc
    M*(Q*(Q*w)) = Q*Q*(M*w) := by ac_rfl
    _ ≤ Q*Q*(r*d) := Nat.mul_le_mul_left _ hsmall
    _ = Q*Q*r*d := by ac_rfl
    _ ≤ M*h*d := Nat.mul_le_mul_right _ hh
    _ = M*(h*d) := by ac_rfl

def incCost (M m L : ℕ) : ℕ := L + M*m + (M+1)*(M*M)

theorem Strip.incompatible_count [Fintype α] (hs : Strip S B d s r K M C A)
    (hm : 0 < m) (hC : 0 < C) (hM : M = 2*(m*(C+1)))
    (hQ : ∀ b, 0 < b → b ≤ C → b ∣ Q) (hh : Q*Q*r ≤ M*h)
    (hb : Bundles wt Y B K m) (hl : Bundles wt Y B (M*K) L)
    (hweights : ∀ Z ⊆ Y, a+weight wt Z ∈ B)
    (hy : Y ⊆ incompatible wt d Q h) : Y.card ≤ incCost M m L := by
  let H := Y.filter fun x => r*d < M*wt x
  let G := Y.filter fun x => M ≤ period d (wt x)
  let P := Y.filter fun x => M*wt x ≤ r*d ∧ C < period d (wt x) ∧ period d (wt x) ≤ M
  have hpos : 0 < M := hM.symm ▸ Nat.mul_pos (by decide) (Nat.mul_pos hm (Nat.succ_pos _))
  have hheavy : H.card < L := hs.heavy_count hl (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  have hlarge : G.card < M*m := hs.large_order_count hm hC hM hb (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2)
  have hmiddle : P.card ≤ (M+1)*(M*M) := hs.middle_order_count (X := P)
    (fun Z hz => hweights Z (hz.trans (filter_subset _ _))) (fun _ h => (mem_filter.mp h).2)
  have hu : Y ⊆ H ∪ G ∪ P := by
    intro x hx
    by_cases h₁ : r*d < M*wt x
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h₁⟩))))
    by_cases h₂ : M ≤ period d (wt x)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,h₂⟩))))
    have h₃ : C < period d (wt x) := lt_of_not_ge fun h =>
      (mem_incompatible.mp (hy hx)) (period_compatible hs.pos hpos hQ hh (le_of_not_gt h₁) h)
    exact mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨hx,le_of_not_gt h₁,h₃,le_of_not_gt (fun h => h₂ h.le)⟩))
  have hcard := card_le_card hu
  have hcard' := card_union_le H G
  have hcard'' := card_union_le (H ∪ G) P
  unfold incCost
  omega

end Erdos1183.Terminal
