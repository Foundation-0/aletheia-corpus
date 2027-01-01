import Erdos1183.Sieve
import Erdos1183.StockPrice
import Erdos1183.CleanCountPrice

/-! Exact loss in unused coordinates, including a fixed anchor. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}

def gap (i h : ℕ) := 2*(1+budget i)+(h+1)
def threshold (i h : ℕ) := toll i+gap i h+6
def price (i m h : ℕ) := (2:ℝ)^gap i h / 2^m

theorem price_ok {m' : ℕ} (hc : c*m' ≤ 1+(budget i:ℝ))
    (hm : m ≤ m'+(h+1)) :
    Real.exp (c*m') * (1/2:ℝ)^m' ≤ price i m h := by
  have he : c*m' ≤ ((2*(1+budget i):ℕ):ℝ)/2 := by push_cast; linarith only [hc]
  have ht := (Real.exp_le_exp.mpr he).trans (exp_bits _)
  rw [price,gap,pow_add,one_div,inv_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc,← pow_add]
  exact mul_le_mul ht (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

theorem price_card (hg : G.card ≤ 2^(m+toll i)) :
    G.card * price i m h ≤ (1/2:ℝ)^6 * 2^threshold i h := by
  have ha : (G.card:ℝ) ≤ 2^(m+toll i) := by exact_mod_cast hg
  apply (mul_le_mul_of_nonneg_right ha (show 0 ≤ price i m h from by unfold price; positivity)).trans
  rw [price,threshold,pow_add,pow_add,pow_add]
  apply le_of_eq
  field_simp

theorem moment_tail {F : List Ray → Finset Ray} {E : Ray → Set α} {Z : Set α}
    (hg : G.card ≤ 2^(m+toll i))
    (hr : ∀ l, List.length l < Q → F l ⊆ G)
    (hh : ∀ l, List.length l < Q → (G \ F l).card ≤ 2^toll i)
    (hb : ∀ x ∈ Z, 2^(threshold i h+1) ≤ (G.filter fun a => x ∈ E a).card)
    (hv : ∀ l : List Ray, l.length = Q → Sieve.Valid F l →
      μ.P {x | ∀ a ∈ l, x ∈ E a} ≤ price i m h ^ Q) :
    μ.P Z ≤ Real.exp (-((2*Q:ℕ):ℝ)) := by
  have hp (x : α) (hx : x ∈ Z) :
      (2:ℝ)^toll i + 2^threshold i h ≤ ((G.filter fun a => x ∈ E a).card:ℝ) := by
    have hl : 2^toll i ≤ 2^threshold i h := Nat.pow_le_pow_right (by decide)
      (by unfold threshold; omega)
    have hs := hb x hx
    rw [pow_succ] at hs
    exact_mod_cast (show 2^toll i + 2^threshold i h ≤ (G.filter fun a => x ∈ E a).card by omega)
  have hs := Sieve.tail hr (fun l hl => by exact_mod_cast hh l hl)
    (show 0 ≤ price i m h from by unfold price; positivity) (by positivity) hp hv
  have hm := hs.trans (pow_le_pow_left₀ (by unfold price; positivity)
    (price_card (h := h) hg) Q)
  rw [mul_pow,← pow_mul (1/2:ℝ),show 6*Q=3*(2*Q) by omega] at hm
  apply (le_of_mul_le_mul_right hm (by positivity)).trans
  exact bits_paid (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) Q])
end Stock
end World
end
end Erdos1183
