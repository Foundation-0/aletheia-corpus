import Erdos1183.RateCount
import Erdos1183.AngleThree

/-! The exceptional set for one fixed pair of offsets and a common
translation of the test. The two possible displacement fibres include
all boundary effects. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}

open Gaps
variable {D R : ℕ} {a a' a'' : Pair}

variable {d X : ℤ}

variable {A A' N H Z : ℤ} {T : Finset ℤ}

def shifted (A A' x : ℤ) : Pair := ⟨x+A,x+A'⟩

def Excess (b : Choice p) (D : ℕ) (L B d Z A A' x : ℤ) : Prop :=
  joint b L B ((x+A')/D) = joint b L B ((x+A)/D) ∧
    (D:ℤ)*(Z*B) < (d+(D:ℤ))*|(shifted A A' x).drift D (radix p) (phaseNum b)|

theorem excess_count (H₀ : Tame b M q L B C)
    (hn : 0 ≤ N) (hh : 0 ≤ H) (hd : d ≤ H*N)
    (hD : 0 < D) (hz : 2 ≤ Z) (hb : Z*B ≤ (radix p:ℤ))
    (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (ht : ∀ x ∈ T, Excess b D L B d Z A A' x) :
    (T.card : ℤ)*Z ≤ (16+112*H)*N := by
  have hD' : (0:ℤ) < D := by exact_mod_cast hD
  have h : (T.card : ℤ)*Z ≤ ((T.image (travel D A A')).card : ℤ)*((8+56*H)*N) := by
    apply fiber_count (travel D A A')
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    obtain ⟨he,hl⟩ := ht x hx
    let a := shifted A A' x
    have hu : |a.drift D (radix p) (phaseNum b)| ≤ B := delta_bound H₀.bpos (same_phase he)
    have hv := a.drift_mod D (radix p) (phaseNum b)
    apply rate_count (A := A) (radix_pos H₀.prime) hn hv hu hD' H₀.bpos _ _ hh hd hz hb hl
    · exact fun _ ha _ hb' => hspan _ (mem_filter.mp ha).1 _ (mem_filter.mp hb').1
    · intro y hy
      obtain ⟨hy,he'⟩ := mem_filter.mp hy
      have h1 : a.g D = travel D A A' y := he'.symm
      rw [h1,travel_eq]
      exact delta_bound H₀.bpos (same_rough (ht y hy).1)
  have h2 : ((T.image (travel D A A')).card : ℤ) ≤ 2 := by
    exact_mod_cast travel_count hD' A A' T
  exact h.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))

end
end Erdos1183.Angle
