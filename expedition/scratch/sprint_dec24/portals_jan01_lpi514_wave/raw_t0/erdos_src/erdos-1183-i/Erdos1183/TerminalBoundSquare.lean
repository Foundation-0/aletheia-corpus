import Erdos1183.TerminalSamples
import Erdos1183.TerminalSquareBill
import Erdos1183.TerminalMomentBill

/-! The fair and mixed sampling estimates at prescribed dimensions.
The coarser requested square guard follows by restricting aliases. -/

namespace Erdos1183.Terminal.Run
open Finset Growth
open scoped Classical
noncomputable section

variable {Ω β γ δ : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {X : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {K : ℤ → δ} {A T : Finset ℕ}
variable {M L J s g w t q b r k : ℕ} {v : RunRow} {D : Finset ℤ}

theorem price_bits (h : b+1 ≤ g) : 2*(1/2:ℝ)^g * 2^b ≤ 1 := by
  rw [one_div,inv_pow,mul_right_comm,← div_eq_mul_inv,← pow_succ']
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem Samples.packet (h : Samples μ B X A G W J L) (hq : 0 < q)
    (hL : q*g ≤ L) (hr : r+2 ≤ g) (hc : ∀ x, Bits (contacts G D M x).card r)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ success (X ω) M [v], g ≤ keyCount G (v.sites j)) :
    Costs μ B q (M+1) (fun ω => Anchor.noPack G D v M q (X ω)) := by
  apply Anchor.contacts_price (h.pure hL) (by positivity) _ hc ha hg
  apply price_bits
  have hh := Nat.mul_le_mul_left q hr
  rw [mul_add,mul_comm q r] at hh
  omega

theorem coarser_square (hr : ∀ x y, G x = G y → K x = K y)
    (h : SquareLaw G T k s M) : SquareLaw K T k s M := by
  intro a X Y hx hy hs he
  exact h a X Y hx hy hs (fun _ h1 _ h2 _ h3 _ h4 _ hi _ hj hn =>
    he _ h1 _ h2 _ h3 _ h4 _ hi _ hj (hr _ _ hn))

theorem Samples.square (h : Samples μ B X A G W J L) (hk : 0 < k)
    (hL : k*k*g ≤ L) (hm : Bits (M+1) b)
    (hp : b*(2*k+1)+q+1 ≤ k*k*g) (hr : ∀ x y, G x = G y → K x = K y)
    (ha : ∀ ω ∈ B, X ω ⊆ A)
    (hg : ∀ ω ∈ B, ∀ j ∈ success (X ω) M [v], g ≤ keyCount G (v.sites j)) :
    Costs μ B q 1 (fun ω => SquareLaw K (verticalPositions (X ω) M v) k v.gaps v.step) := by
  suffices hh : Costs μ B q 1
      (fun ω => SquareLaw G (verticalPositions (X ω) M v) k v.gaps v.step) from
    hh.imply (fun _ _ hv => coarser_square hr hv)
  have hh := h.pure hL
  have he : Quote μ B X G G A (k*k*(v.gaps+1)) (k*k*g) (k*k*g) (2*(1/2:ℝ)^(k*k*g)) :=
    fun _ ht => hh.price ht.inside ht.fair
  unfold Costs
  rw [Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (Square.price hk (by positivity) ha hg he)
    (by positivity)).trans ?_
  calc
    _ ≤ 2^(b*(2*k+1))*(2*(1/2:ℝ)^(k*k*g))*2^q := by
      gcongr
      exact_mod_cast (hm.pow (2*k+1)).le
    _ = 2*(1/2:ℝ)^(k*k*g)*2^(b*(2*k+1)+q) := by rw [pow_add];ring
    _ ≤ _ := price_bits hp

end
end Erdos1183.Terminal.Run
