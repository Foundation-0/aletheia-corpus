import Erdos1183.TreePack
import Erdos1183.CleanSupport
import Erdos1183.Uniform

/-! A fixed-support estimate for one colour implies the many-starts
bound. No test is applied to a random or adaptively selected set. -/

namespace Erdos1183.Tree.Many
open Finset Terminal
open scoped Classical BigOperators

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β] {key : ℕ → β}
    {μ : Law Ω} {S : Ω → Finset ℕ} {W X : Finset ℕ}
    {a d e e₀ h s R D N F k j g c : ℕ} {q : ℝ}

/-- Only fixed, injectively keyed sets are queried. -/
def Exposure (μ : Law Ω) (key : ℕ → β) (W : Finset ℕ) (S : Ω → Finset ℕ) : Prop :=
  ∀ X ⊆ W, Set.InjOn key ↑X → ∀ d, 3*d ≤ X.card →
    μ.P {ω | X ⊆ S ω} * 2^d ≤ 1

omit [DecidableEq β] in
theorem Exposure.of_loss (hn : 0 ≤ q) (hq : q^3 ≤ 4)
    (hμ : ∀ X ⊆ W, Set.InjOn key ↑X →
      μ.P {ω | X ⊆ S ω} ≤ q^X.card * (1/2:ℝ)^X.card) :
    Exposure μ key W S :=
  fun X hx hi _ hd => Near.distinct_thirds (hμ X hx hi) hn hq hd

theorem Exposure.support (hμ : Exposure μ key W S) (hx : X ⊆ W)
    (hd : 3*d ≤ (X.image key).card) :
    μ.P {ω | X ⊆ S ω} * 2^d ≤ 1 := by
  obtain ⟨Y,hy,hi,he⟩ := ((X : Set ℕ).surjOn_image key).exists_subset_injOn_image_eq
  lift Y to Finset ℕ using X.finite_toSet.subset hy
  have hy' : Y ⊆ X := mod_cast hy
  have hc : (Y.image key) = X.image key := coe_injective (by simpa using he)
  rw [← hc,card_image_of_injOn hi] at hd
  refine le_trans ?_ (hμ Y (hy'.trans hx) hi d hd)
  exact mul_le_mul_of_nonneg_right (μ.P_mono fun _ hw => hy'.trans hw) (by positivity)

theorem union_bits {ι : Type*} {A : Set Ω} (I : Finset ι) (B : ι → Set Ω)
    (ha : ∀ ω ∈ A, ∃ i ∈ I, ω ∈ B i)
    (hb : ∀ i ∈ I, μ.P (B i) * 2^c ≤ q) :
    μ.P A * 2^c ≤ I.card * q := by
  refine (mul_le_mul_of_nonneg_right (μ.union_bound I B ha) (by positivity : (0:ℝ) ≤ 2^c)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum hb).trans (by simp)


theorem listings_card (hj : R*F ≤ 2^j) :
    (listings key W e h d a R F k).card ≤ 2^((j+2)*k+1) := by
  have hw : (starts a R F k).card ≤ R*F*k := card_image_le.trans (card_range _).le
  have hb : (starts a R F k).card.choose k ≤ binomSum (R*F*k) k := by
    exact (Nat.choose_le_choose k hw).trans (single_le_sum
      (f := fun i => (R*F*k).choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard]
  refine (hb.trans (binom_bits _ _ j)).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hh : R*F*k/2^j ≤ k :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right k hj)).trans
      (Nat.mul_div_cancel_left k (by positivity : 0 < 2^j)).le
  rw [Nat.add_mul j 1, Nat.add_mul j 2]
  omega

theorem spend (hn : 0 ≤ q) (hc : q * 2^(d*k) ≤ 2^((j+2)*k+1))
    (h : j+2+g ≤ d) (hb : c ≤ k) : q * 2^(g*c) ≤ 2 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^((j+2)*k))
  rw [mul_assoc,← pow_add,mul_comm (2:ℝ) (2^_),← pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ?_) hn).trans hc
  rw [Nat.add_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g hb) _).trans
    ((Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right k h))


def request (S : Ω → Finset ℕ) (key : ℕ → β) (W : Finset ℕ)
    (h d R F : ℕ) (z : ℕ × ℕ × ℕ) : Set Ω :=
  {ω | ∃ P ∈ listings key W z.1 h d z.2.1 R F z.2.2, sites z.1 h P ⊆ S ω}

theorem request_bound (hμ : Exposure μ key W S) (hj : R*F ≤ 2^j) (hg : j+2+g ≤ d)
    (hc : c*F ≤ s) {z : ℕ × ℕ × ℕ} (hz : z ∈ labels W N s F) :
    μ.P (request S key W h d R F z) * 2^(g*c) ≤ 2 := by
  have hk := (mem_filter.mp hz).2
  have hck := Nat.lt_of_mul_lt_mul_right (hc.trans_lt hk)
  refine spend (μ.P_nn _) ?_ hg hck.le
  let I := listings key W z.1 h d z.2.1 R F z.2.2
  have hm : (I.card : ℝ) ≤ 2^((j+2)*z.2.2+1) := by exact_mod_cast listings_card hj
  refine (union_bits I (fun P => {ω | sites z.1 h P ⊆ S ω}) (q := 1)
    (fun _ hw => hw) ?_).trans (by rwa [mul_one])
  intro P hp
  obtain ⟨_,hw,hd⟩ := mem_filter.mp hp
  exact hμ.support hw hd

def failure (S : Ω → Finset ℕ) (e₀ h s R : ℕ) :=
  {ω | SmallFree (S ω) h e₀ ∧ ¬Active.Starts (S ω) h s R}

theorem risk (cond : Conditions key W N e₀ h d D) (hS : ∀ ω, S ω ⊆ W)
    (hμ : Exposure μ key W S) (hj : R * width h D ≤ 2^j) (hg : j+2+g ≤ d)
    (hc : c * width h D ≤ s) :
    μ.P (failure S e₀ h s R) * 2^(g*c) ≤ ((N:ℝ)+1) * (W.card * ((W.card:ℝ)+1)) * 2 := by
  refine (union_bits (labels W N s (width h D)) (request S key W h d R (width h D)) ?_
    (fun _ hz => request_bound hμ hj hg hc hz)).trans ?_
  · rintro ω ⟨hs,hb⟩
    unfold Active.Starts at hb
    push Not at hb
    obtain ⟨e,he,l,m,I,hi,hcard,hx,hR⟩ := hb
    exact encode cond (hS ω) hs he hi hcard hx hR
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast labels_card W N s (width h D))
      (by norm_num)

end Erdos1183.Tree.Many



