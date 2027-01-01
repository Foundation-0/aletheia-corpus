import Erdos1183.Bend
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! Descent from a scaled quadratic lift to integer bin readings. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


theorem bin_scaled {P W d x y : ℤ} (hd : 0 < d)
    (he : x ≡ d*y [ZMOD d*P]) :
    modBin (d*P) (d*W) x = modBin P W y := by
  unfold Int.ModEq at he
  unfold modBin
  rw [he,Int.mul_emod_mul_of_pos _ _ hd,Int.mul_ediv_mul_of_pos _ _ hd]

theorem Bend.modBin_scaled {x y h : α → ℤ} {P d : ℕ} {W : ℤ}
    (hx : Bend s h x) (hh : StrictMonoOn h (s : Set α))
    (hp : 0 < P) (hd : 0 < d) (hc : d.Coprime P)
    (hw : 0 < W) (hl : W ≤ P)
    (hm : ∀ i ∈ s, ∀ j ∈ s, ((x i - x j : ℤ) : ZMod P) =
      (((d:ℤ)*(y i-y j) : ℤ) : ZMod P))
    (hdv : ∀ i ∈ s, ∀ j ∈ s, (d:ℤ) ∣ x i - x j)
    (ht : ∀ i ∈ s, ∀ j ∈ s, x i - x j ≤ (k:ℤ) * (d*W)) :
    Track s (fun i => modBin P W (y i)) (2*(2*k+2)) := by
  rcases s.eq_empty_or_nonempty with e|hn
  · subst s
    exact (track_const (s := ∅) (F := fun i => modBin P W (y i)) (by simp)).mono
      (Nat.zero_le _)
  obtain ⟨a,ha⟩ := hn
  let c : ℤ := d*y a - x a
  have hei : ∀ i ∈ s, modBin ((d:ℤ)*P) (d*W) (c+x i) = modBin P W (y i) := by
    intro i hi
    apply bin_scaled (by positivity : 0 < (d:ℤ))
    rw [Int.modEq_iff_dvd]
    have he : (d:ℤ)*y i - (c+x i) = (d:ℤ)*(y i-y a) - (x i-x a) := by unfold c; ring
    rw [he]
    exact hc.isCoprime.mul_dvd (dvd_sub (dvd_mul_right _ _) (hdv i hi a ha))
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hm i hi a ha))
  have hspan : ∀ i ∈ s, ∀ j ∈ s, c+x i - (c+x j) ≤ (k:ℤ)*(d*W) := by
    intro i hi j hj
    simpa only [add_sub_add_left_eq_sub] using ht i hi j hj
  have hz := ((hx.translate c).bowl hh).bin (by positivity : 0 < (d:ℤ)*P)
    (by positivity : 0 < (d:ℤ)*W) (mul_le_mul_of_nonneg_left hl (by positivity)) hspan
  exact hz.of_fibers fun i hi j hj he => (hei i hi).symm.trans (he.trans (hei j hj))

end
end Erdos1183.Row
