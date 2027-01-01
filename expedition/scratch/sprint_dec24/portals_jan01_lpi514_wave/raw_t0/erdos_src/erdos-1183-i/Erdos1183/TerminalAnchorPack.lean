import Erdos1183.TerminalAnchorDegree

/-! Within each deterministically bounded contact set the existence
of a disjoint pack would expose many prescribed fair letters. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset
open scoped Classical
noncomputable section

variable {Ω β : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {X : Ω → Finset ℕ} {G : ℤ → β}
variable {v : RunRow} {M k g q r : ℕ} {A V : Finset ℕ} {D : Finset ℤ} {b : ℝ}

theorem pack_price (h : Only μ B X G A (k*g) b)
    (hb : 0 ≤ b) (hp : b*2^(r*k+q) ≤ 1) (hv : Bits V.card r)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ success (X ω) M [v], g ≤ keyCount G (v.sites j)) :
    Costs μ B q 1 (fun ω =>
      records (offsetKeys G (offsets v)) (V ∩ success (X ω) M [v]) k = ∅) := by
  let F (x : Fin k → ℕ) := univ.biUnion fun i => v.sites (x i)
  let R := records (offsetKeys G (offsets v)) V k
  have hc : Bits R.card (r*k) := (hv.pow k).sub (records_upper _ _ _)
  unfold Costs
  refine (mul_le_mul_of_nonneg_right (h.cover hb R F ?_) (by positivity)).trans ?_
  · rintro ω ⟨hω,he⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hm,hd⟩ := mem_records.mp hx
    have hs (i) := (mem_inter.mp (hm i)).2
    have hx' : F x ⊆ X ω := biUnion_subset.mpr
      fun i _ => (mem_success.mp (hs i)).2 _ (by simp)
    refine ⟨hω,x,records_mono inter_subset_left _ _ hx,hx'.trans (ha ω hω),?_,hx'⟩
    exact add_keys (fun _ _ h => h) hd (fun i => covered_row v (x i))
      (fun i => hg _ hω _ (hs i))
  rw [Nat.cast_one]
  calc
    _ ≤ (2:ℝ)^(r*k)*b*2^q := by
      gcongr
      exact_mod_cast hc.le
    _ = b*2^(r*k+q) := by rw [pow_add];ring
    _ ≤ _ := hp

theorem contacts_price (h : Only μ B X G A (k*g) b)
    (hb : 0 ≤ b) (hp : b*2^(r*k+q) ≤ 1)
    (hc : ∀ x, Bits (contacts G D M x).card r)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ success (X ω) M [v], g ≤ keyCount G (v.sites j)) :
    Costs μ B q (M+1) (fun ω => noPack G D v M k (X ω)) := by
  let f (x : ℕ) (ω : Ω) :=
    records (offsetKeys G (offsets v)) (neighbours G D v M (X ω) x) k = ∅
  have hh := Costs.all (range (M+1)) f (fun x _ => pack_price h hb hp (hc x) ha hg)
  rw [card_range,mul_one] at hh
  exact hh.imply (fun _ _ hf x hx => hf x (mem_range.mpr (Nat.lt_succ_of_le hx)))

end
end Erdos1183.Terminal.Run.Anchor
