import Erdos1183.Drift

/-! Unwrapped displacement for two fixed offsets in a varying window. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {D A A' N H d x : ℤ} {T : Finset ℤ} {P : ℕ}

def travel (D A A' x : ℤ) := (x+A')/D-(x+A)/D

theorem travel_eq : (x+A)/D + travel D A A' x = (x+A')/D := by unfold travel; omega

theorem travel_round (hD : 0 < D) (x : ℤ) :
    |D*travel D A A' x-(A'-A)| < D := by
  have hx (a : ℤ) : 0 ≤ (x+a) - D*((x+a)/D) ∧ (x+a) - D*((x+a)/D) < D := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hD.ne',Int.emod_lt_of_pos _ hD⟩
  unfold travel
  rw [abs_lt]
  constructor <;> linarith only [(hx A).1,(hx A).2,(hx A').1,(hx A').2]

theorem travel_count (hD : 0 < D) (A A' : ℤ) (T : Finset ℤ) :
    (T.image (travel D A A')).card ≤ 2 := by
  have hh : (((T.image (travel D A A')).card : ℤ))*1 ≤ 1+1 := by
    refine width_count zero_le_one zero_le_one ?_
    intro v hv w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    have h : travel D A A' x - travel D A A' y < 2 := by
      apply lt_of_mul_lt_mul_left _ hD.le
      linarith only [(abs_lt.mp (travel_round (A := A) (A' := A') hD x)).2,
        (abs_lt.mp (travel_round (A := A) (A' := A') hD y)).1]
    omega
  omega

theorem travel_length (hD : 0 < D) (hoff : |A'-A| ≤ H*N)
    (hwide : 2*(P:ℤ) ≤ |travel D A A' x| *|d|) (hd : |d| ≤ (P : ℤ)) :
    D*(P:ℤ) ≤ H*N*|d| := by
  have hh : D*|travel D A A' x| - D ≤ H*N := by
    have hu := travel_round (A := A) (A' := A') hD x
    have hv := abs_add_le (D*travel D A A' x-(A'-A)) (A'-A)
    rw [sub_add_cancel,abs_mul,abs_of_pos hD] at hv
    linarith only [hv,hu,hoff]
  have he := mul_le_mul_of_nonneg_right hh (abs_nonneg d)
  linarith only [he,mul_le_mul_of_nonneg_left hwide hD.le,mul_le_mul_of_nonneg_left hd hD.le]

end
end Erdos1183.Row
