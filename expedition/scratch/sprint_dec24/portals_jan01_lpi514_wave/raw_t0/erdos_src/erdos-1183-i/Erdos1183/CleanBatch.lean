import Erdos1183.CleanChannel

/-!
The explicit labels instantiate the finite channel interface with one
batch. The period, auxiliary-bin count and scale are all computable
from the supplied prime data.
-/
namespace Erdos1183.Fast
open Finset
noncomputable section

abbrev Choice (S : Finset ℕ) := Fin 3 × ↥S.powerset

def key (P : ℕ) (S : Finset ℕ) (d : ℕ) : Choice S :=
  (⟨level P d - 1, by have := mem_Icc.mp (level_range P d); omega⟩,
    ⟨active S d,mem_powerset.mpr (active_subset S d)⟩)

def scale (S : Finset ℕ) (k : Choice S) :=
  (modulus S)^(k.1.val+1) * modulus k.2.val * min (phaseBins S) (inactive S k.2.val)

variable {P : ℕ} {S : Finset ℕ}

theorem key_level (P : ℕ) (S : Finset ℕ) (d : ℕ) :
    (key P S d).1.val + 1 = level P d := by
  have := mem_Icc.mp (level_range P d)
  change level P d - 1 + 1 = _
  omega

theorem scale_key (P : ℕ) (S : Finset ℕ) (d : ℕ) :
    scale S (key P S d) = massScale P (modulus S) (phaseBins S)
      (modulus (active S d)) (inactive S (active S d)) d := by
  rw [scale, key_level]
  rfl

theorem batch.q_pos (h : batch P S) : 0 < modulus S := mod_pos (fun p hp => (h.1 p hp).1.1)

theorem bins_pos (S : Finset ℕ) : 0 < phaseBins S := by unfold phaseBins; positivity

theorem batch.q_bounds (h : batch P S) : phaseBins S ≤ modulus S ∧ modulus S ≤ P := by
  constructor
  · unfold phaseBins modulus
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    exact fun p hp => (show 3 ≤ 64 by decide).trans (h.1 p hp).1.2
  · exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h.2.2.1

theorem batch.scale_pos (h : batch P S) (k : Choice S) : 0 < scale S k := by
  have ha := mem_powerset.mp k.2.property
  have hv := mod_pos (fun p hp => (h.1 p (ha hp)).1.1)
  exact Nat.mul_pos (Nat.mul_pos (pow_pos h.q_pos _) hv)
    (lt_min (bins_pos S) (inactive_pos (fun p hp => (h.1 p hp).1.2) _))

theorem batch.scale_le (h : batch P S) (k : Choice S) : scale S k ≤ period P (modulus S) := by
  have ha := mem_powerset.mp k.2.property
  calc
    _ ≤ (modulus S)^(k.1.val+1) * modulus k.2.val * inactive S k.2.val :=
      Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = (modulus S)^(k.1.val+1) * modulus S := by rw [mul_assoc, ← split_modulus ha]
    _ ≤ (modulus S)^3 * modulus S :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.q_pos k.1.isLt)
    _ = (modulus S)^4 := (pow_succ _ 3).symm
    _ ≤ P := h.2.2.1
    _ ≤ P^2 := Nat.le_self_pow (by decide) _
    _ ≤ period P (modulus S) := Nat.le_mul_of_pos_left _ h.q_pos

def single (h : batch P S) : Channel := by
  let _ : NeZero (modulus S) := ⟨h.q_pos.ne'⟩
  let _ : NeZero (phaseBins S) := ⟨(bins_pos S).ne'⟩
  exact { Alphabet := ZMod (modulus S) × ZMod (phaseBins S)
          Class := Choice S
          batches := 1
          primes := S.card
          period := period P (modulus S)
          symbol := fun n => code P S 1 n 0 0
          index := key P S
          U := scale S
          ratio := fun k => factor S k.2.val }

theorem single_word (h : batch P S) (s n d : ℕ) :
    (single h).word s n d = code P S s n d := rfl

theorem batch.anchor (h : batch P S) : (single h).AnchorCount := by
  intro s k i T hd hi
  change ∀ x ∈ T, key P S x.2 = k at hd
  have ht : ∀ x ∈ T, active S x.2 = k.2.val ∧ level P x.2 = k.1.val + 1 := by
    intro x hx
    rw [← hd x hx, key_level]
    exact ⟨rfl,rfl⟩
  have ha := mem_powerset.mp k.2.property
  have hp : 0 < P := by have := h.2.1; omega
  have hh := anchor_two_counts hp (bins_pos S) h.1 ha i T ht hi
  let u := (modulus S)^(k.1.val+1) * modulus k.2.val
  let r := min (phaseBins S) (inactive S k.2.val)
  have hr : 0 < r := lt_min (bins_pos S) (inactive_pos (fun p hp => (h.1 p hp).1.2) _)
  have h₁ : (records P S s T).card ≤ anchorBudget s * u := by
    unfold u
    rw [← mul_assoc]
    exact hh.1
  have h₂ : (records P S s T).card * 4^k.2.val.card ≤ anchorBudget s * u * phaseBins S := by
    unfold u
    rw [← mul_assoc]
    exact hh.2
  have he := ratio_arith (by positivity) hr h₁ h₂ (show u*r*1 ≤ u*r by simp)
  change ((records P S s T).card : ℝ) ≤ ((anchorBudget s ^ 1 : ℕ) : ℝ) *
    (((u*r : ℕ) : ℝ) * factor S k.2.val)
  rw [pow_one, ← mul_assoc]
  simpa only [Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat, r, Nat.cast_min, factor] using he

theorem batch.five (h : batch P S) : (single h).FiveCount := by
  intro s t ht T hw
  have hp : 0 < P := by have := h.2.1; omega
  have hc := five_count hp (fun p hp => (h.1 p hp).1.1) ht T
    (fun _ hx _ hy j => hw j _ hx _ hy)
  change (T.image ((single h).withIndex s)).card ≤ fiveBudget s ^ 1
  rw [pow_one]
  refine le_trans ?_ hc
  apply card_image_by_tag T _ _ (classified P S s) (fun _ hx => mem_image_of_mem _ hx)
  intro x hx y hy he
  obtain ⟨hf,hk⟩ := Prod.mk.inj he
  obtain ⟨ha,hl⟩ := Prod.mk.inj hk
  refine Prod.ext hf (Prod.ext (Fin.ext ?_) (Subtype.ext ha))
  exact congrArg (· - 1) hl

theorem single_valid [Fact P.Prime] (h : batch P S) : (single h).Valid := by
  have hp : 0 < P := by have := h.2.1; omega
  refine ⟨Nat.mul_pos h.q_pos (pow_pos hp 2), ?_, ?_, ?_, h.scale_pos, h.scale_le,
    ?_, ?_, h.anchor, ?_, h.five⟩
  · intro n m he
    exact congrFun (row_period (P := P) (Q := modulus S) he (phaseBins S) 1 0) 0
  · let _ : NeZero (modulus S) := ⟨h.q_pos.ne'⟩
    let _ : NeZero (phaseBins S) := ⟨(bins_pos S).ne'⟩
    change Fintype.card (ZMod (modulus S) × ZMod (phaseBins S)) ≤ period P (modulus S)
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    exact Nat.mul_le_mul_left _ (h.q_bounds.1.trans (h.q_bounds.2.trans (Nat.le_self_pow (by decide) _)))
  · change Fintype.card (Fin 3 × ↥S.powerset) ≤ 3^1 * 2^S.card
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_powerset, pow_one]
  · intro k
    exact factor_nn (fun p hp => (h.1 p hp).1.2) _
  · change (∑ k : Fin 3 × ↥S.powerset, factor S k.2.val) ≤
        (6 : ℝ)^1 * ((4:ℝ)/5)^S.card
    rw [Fintype.sum_prod_type]
    simp only [sum_coe_sort, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one]
    push_cast
    linarith only [sum_factor_le (fun p hp => (h.1 p hp).1.2)]
  · intro s t ht d N hr hw
    change scale S (key P S d) * N.card ≤ (106*frequencyBudget s)^1 * period P (modulus S)
    rw [scale_key, pow_one]
    exact four_period h.2.1 h.q_pos (bins_pos S) h.2.2.1 h.2.2.2
      (split_modulus (active_subset S d)) (active_coprime (fun p hp => (h.1 p hp).1) d)
      ht N hr hw

end
end Erdos1183.Fast
