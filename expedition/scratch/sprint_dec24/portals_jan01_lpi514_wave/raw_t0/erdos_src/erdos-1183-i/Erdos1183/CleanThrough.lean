import Erdos1183.CleanEvent
import Erdos1183.CleanFreshShort

/-!
The literal addresses of a post-Z path determine its mask and its
nominal product. Only the sites not classified as stale must have
independent path addresses.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J i t h s : ℕ} {R : ℝ} {ι : Type*} {κ : ℕ → ℕ → Type*}

theorem gate_product (hi : 16 ≤ i) (hh : h ≤ group i) (J : ℕ) (R : ℝ) :
    (∏ j ∈ range (h+1), gate J i R j) = density R i h / Zrate J := by
  induction h with
  | zero => simp [gate,firstRate]
  | succ h ih =>
    rw [prod_range_succ,ih (by omega),gate,div_mul_eq_mul_div,density_transition hi hh]

theorem Epoch.through_iff (p : Epoch s κ) (t h : ℕ) (j : Fin s) :
    j ∈ (p.masks t).through h ↔
      j ∈ p.Z ∧ ∀ k ≤ h, p.table t k (p.key t k j) = true := by
  induction h with
  | zero => simp [masks,draw]
  | succ h ih =>
    rw [Masks.through_succ,mem_inter,ih]
    change (_ ∧ _) ∧ j ∈ draw (p.key t (h+1)) (p.table t (h+1)) ↔ _
    constructor
    · rintro ⟨⟨hz,hp⟩,he⟩
      refine ⟨hz,fun k hk => ?_⟩
      rcases hk.eq_or_lt with rfl|hk
      · exact (mem_filter.mp he).2
      exact hp _ (by omega)
    rintro ⟨hz,hp⟩
    exact ⟨⟨hz,fun k hk => hp k (by omega)⟩,
      mem_filter.mpr ⟨mem_univ _,hp _ le_rfl⟩⟩

structure Through (J t h : ℕ) (R : ℝ) (sample : (ι → Bool) → Epoch s κ)
    (bank : Bank ι) (stale : Sites s) where
  tag : ℕ → Fin s → ι
  unique : ∀ j ∉ stale, ∀ l ∉ stale, ∀ a ≤ h, ∀ b ≤ h,
    tag a j = tag b l → j = l ∧ a = b
  rate : ∀ j ∉ stale, ∀ a ≤ h, (bank (tag a j)).1 = gate J t R a
  read : ∀ x, ∀ j ∉ stale, ∀ a ≤ h,
    (sample x).table t a ((sample x).key t a j) = x (tag a j)

namespace Through
variable [DecidableEq ι] {sample : (ι → Bool) → Epoch s κ}
    {bank : Bank ι} {stale : Sites s} (a : Through J t h R sample bank stale)

def slots (j : Fin s) := (range (h+1)).image (fun k => a.tag k j)

theorem sep : Separate (univ \ stale) a.slots := by
  intro j hj l hl hn
  apply disjoint_left.mpr
  intro k hk he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  obtain ⟨v,hv,hv'⟩ := mem_image.mp he
  have := mem_range.mp hu
  have := mem_range.mp hv
  exact hn (a.unique _ (mem_sdiff.mp hj).2 _ (mem_sdiff.mp hl).2
    _ (by omega) _ (by omega) hv'.symm).1

theorem product (ht : 16 ≤ t) (hh : h ≤ group t) (j : Fin s) (hj : j ∉ stale) :
    (∏ k ∈ a.slots j, (bank k).1) = density R t h / Zrate J := by
  rw [slots,prod_image,← gate_product ht hh]
  · exact prod_congr rfl fun k hk => a.rate _ hj k (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro k hk l hl he
    exact (a.unique _ hj _ hj _ (Nat.le_of_lt_succ (mem_range.mp hk))
      _ (Nat.le_of_lt_succ (mem_range.mp hl)) he).2

theorem admitted (x : ι → Bool) {j : Fin s} (hj : j ∉ stale) :
    j ∈ ((sample x).masks t).through h ↔ j ∈ (sample x).Z ∧ x ∈ passes (a.slots j) := by
  rw [Epoch.through_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hp _ hk
    obtain ⟨k,hm,rfl⟩ := mem_image.mp hk
    have he := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [← a.read x _ hj k he]
    exact hp k he
  · intro hp k hk
    rw [a.read x _ hj k hk]
    exact hp _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hk)))

end Through
end
end Erdos1183.Near.Schedule
