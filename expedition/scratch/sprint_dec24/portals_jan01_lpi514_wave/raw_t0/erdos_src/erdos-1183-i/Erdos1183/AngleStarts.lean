import Erdos1183.AngleRows

/-! Uniform exceptional-start and separation bounds for physical rows. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


def menu (u v : RunRow) :=
  ((range (u.gaps+1)) ×ˢ (range (v.gaps+1))).image fun p =>
    ((point u 0 p.1:ℤ),(point v 0 p.2:ℤ))

theorem menu_card (u v : RunRow) : (menu u v).card ≤ (u.gaps+1)*(v.gaps+1) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range]

theorem safe_clear (hs : U.safe u.step (menu u v) j) : clear U u v j := by
  intro t ht i hi
  have h : ((point u 0 t:ℤ),(point v 0 i:ℤ)) ∈ menu u v := mem_image.mpr
    ⟨(t,i),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),mem_range.mpr
      (Nat.lt_succ_of_le hi)⟩,rfl⟩
  have he : columns u v j t i = shifted (point u 0 t) (point v 0 i) j := by
    simp [columns,shifted,point]
    constructor <;> omega
  rw [he]
  exact hs _ h

theorem rare_nat {T : Finset ℕ} {n : ℕ} (pairs : Finset (ℤ × ℤ))
    (hh : 0 ≤ H) (hd : d ≤ H*n) (hu : ∀ i, Z ≤ (U.data i).Z)
    (hs : ∀ x ∈ T, x ≤ n) (ht : ∀ x ∈ T, ¬ U.safe d pairs x) :
    (T.card : ℤ)*Z ≤ (pairs.card:ℤ)*Fintype.card ι*((16+112*H)*n) := by
  let Y := T.image Int.ofNat
  have hy : Y.card = T.card := card_image_of_injective _ Int.ofNat_injective
  rw [← hy]
  apply U.rare pairs (Int.natCast_nonneg n) hh hd hu
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := hs a ha
    have := hs b hb
    change |(a:ℤ)-(b:ℤ)| ≤ (n:ℤ)
    rw [abs_le]; constructor <;> omega
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ht a ha

theorem row_exceptions {T : Finset ℕ} {n : ℕ}
    (hh : 0 ≤ H) (hd : (u.step:ℤ) ≤ H*n) (hu : ∀ i, Z ≤ (U.data i).Z)
    (hs : ∀ x ∈ T, x ≤ n) (ht : ∀ x ∈ T, ¬clear U u v x) :
    (T.card : ℤ)*Z ≤ ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ)*Fintype.card ι*((16+112*H)*n) := by
  have h := rare_nat (U := U) (menu u v) hh hd hu hs
    (fun x hx hh' => ht x hx (safe_clear hh'))
  have he : ((menu u v).card:ℤ) ≤ ((u.gaps:ℤ)+1)*(v.gaps+1:ℤ) := by
    exact_mod_cast menu_card u v
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))

end
end Erdos1183.Angle
