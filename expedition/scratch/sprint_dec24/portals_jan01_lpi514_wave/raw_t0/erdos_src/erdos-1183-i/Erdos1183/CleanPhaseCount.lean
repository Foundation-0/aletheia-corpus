import Erdos1183.CleanPhase
import Erdos1183.CleanConeCount
import Mathlib.FieldTheory.Finite.Basic

/-!
Uniform three-bin counts, simultaneously for every fixed step.
The two less active cases use only one varying high digit.
-/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

variable {P Q d : ℕ}

def lowSet (P : ℕ) (T : Finset ℕ) : Finset (ZMod P) := T.image fun n : ℕ => (n : ZMod P)

def deltaHi (P : ℕ) (T : Finset ℕ) (n : ℕ) : ZMod P :=
  let y := (n : ZMod P)
  let m := if h : ∃ m ∈ T, (m : ZMod P) = y then h.choose else 0
  ((n/P : ℕ) : ZMod P) - ((m/P : ℕ) : ZMod P)

theorem deltaHi_exists (T : Finset ℕ) {n : ℕ} (hn : n ∈ T) :
    ∃ m ∈ T, (m : ZMod P) = n ∧
      deltaHi P T n = ((n/P : ℕ) : ZMod P) - ((m/P : ℕ) : ZMod P) := by
  have h : ∃ m ∈ T, (m : ZMod P) = n := ⟨n,hn,rfl⟩
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  simp only [deltaHi, dite_eq_left h]

theorem deltaHi_unique (T : Finset ℕ) {n m : ℕ} (hp : 0 < P)
    (hn : n < P^2) (hm : m < P^2) (hl : (n : ZMod P) = m)
    (hd : deltaHi P T n = deltaHi P T m) : n = m := by
  apply two_digits_unique hp hn hm hl
  unfold deltaHi at hd
  simp only [hl, sub_left_inj] at hd
  exact hd

variable [Fact P.Prime]

theorem small_ne (hp : 3 < P) :
    (2 : ZMod P) ≠ 0 ∧ (3 : ZMod P) ≠ 0 := by
  have aux (a : ℕ) (ha : 0 < a) (hb : a < P) : (a : ZMod P) ≠ 0 := by
    intro he
    exact (Nat.not_le_of_lt hb) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp he))
  exact ⟨by simpa using aux 2 (by decide) (by omega),
         by simpa using aux 3 (by decide) hp⟩

theorem low_count (T : Finset ℕ) (c : ZMod P) (hc : c ≠ 0)
    (h : ∀ n ∈ T, ∀ m ∈ T, c*((n : ZMod P)-m) ∈ centered P (P/Q)) :
    (lowSet P T).card ≤ (centered P (P/Q)).card := by
  rcases T.eq_empty_or_nonempty with rfl|⟨m, hm⟩
  · simp [lowSet]
  apply card_le_card_of_injOn (fun y => c*(y - m))
  · intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    exact h n hn m hm
  · intro x _ y _ he
    exact sub_left_inj.mp (mul_left_cancel₀ hc he)

theorem phase0_count (hp : 3 < P) (hq : 0 < Q) (T : Finset ℕ)
    (hr : ∀ n ∈ T, n < P^2)
    (h₀ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m)) :
    T.card ≤ (lowSet P T).card * (centered P (P/Q)).card + P := by
  have hp' : 0 < P := by omega
  let zero (n : ℕ) := (n : ZMod P) = 0
  have ha : (T.filter zero).card ≤ P := by
    refine le_trans ?_ (show (univ : Finset (ZMod P)).card ≤ P by simp [ZMod.card])
    apply card_le_card_of_injOn (fun n => ((n/P : ℕ) : ZMod P)) (fun _ _ => mem_univ _)
    intro n hn m hm he
    obtain ⟨hn',hz⟩ := mem_filter.mp hn
    obtain ⟨hm',hz'⟩ := mem_filter.mp hm
    exact two_digits_unique hp' (hr n hn') (hr m hm') (Eq.trans hz (Eq.symm hz')) he
  let tag (n : ℕ) := ((n : ZMod P), (2 : ZMod P)*n*deltaHi P T n)
  have hb : (T.filter fun n => ¬zero n).card ≤
      (lowSet P T).card * (centered P (P/Q)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn tag
    · intro n hn
      have hn' := (mem_filter.mp hn).1
      obtain ⟨m,hm,hl,he⟩ := deltaHi_exists (P := P) T hn'
      apply mem_product.mpr
      refine ⟨mem_image_of_mem _ hn', ?_⟩
      change (2 : ZMod P)*n*deltaHi P T n ∈ _
      rw [he]
      exact phase0_diff hp' hq hl.symm (h₀ n hn' m hm)
    · intro n hn m hm he
      obtain ⟨hn',hz⟩ := mem_filter.mp hn
      have hm' := (mem_filter.mp hm).1
      obtain ⟨hl,hh⟩ := Prod.mk.inj he
      rw [← hl] at hh
      exact deltaHi_unique T hp' (hr n hn') (hr m hm') hl
        (mul_left_cancel₀ (mul_ne_zero (small_ne hp).1 hz) hh)
  rw [← card_filter_add_card_filter_not zero, add_comm]
  exact Nat.add_le_add hb ha

theorem phase_live (hp : 3 < P) (hq : 0 < Q) (hb : Q^4 ≤ P)
    (hd : ¬ P ∣ d) (T : Finset ℕ) (hr : ∀ n ∈ T, n < P^2)
    (h₀ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m))
    (h₁ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase1 P d n) = phaseIdx P Q (phase1 P d m))
    (h₂ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase2 P d n) = phaseIdx P Q (phase2 P d m)) :
    Q^3*T.card ≤ 53*P^2 := by
  have hp' : 0 < P := by omega
  have hqp : Q ≤ P := (Nat.le_self_pow (by decide : 4 ≠ 0) Q).trans hb
  have hd' : (d : ZMod P) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let I := centered P (P/Q)
  let U := centered P (2*(P/Q))
  let Y := (lowSet P T).image fun y => y/(d : ZMod P)
  have hy : Q*Y.card ≤ 3*P := by
    have hlow := low_count (Q := Q) T ((3 : ZMod P)*(d : ZMod P)^2)
      (mul_ne_zero (small_ne hp).2 (pow_ne_zero _ hd'))
      (fun n hn m hm => phase2_diff hp' hq (h₂ n hn m hm))
    exact (Nat.mul_le_mul_left _ (card_image_le.trans hlow)).trans (small_centered hqp)
  let tag (n : ℕ) := ((n : ZMod P)/d, (2 : ZMod P)*d*deltaHi P T n)
  have hc : T.card ≤ (cone Y I).card := by
    apply card_le_card_of_injOn tag
    · intro n hn
      obtain ⟨m,hm,hl,he⟩ := deltaHi_exists (P := P) T hn
      have hz₀ : (2 : ZMod P)*n*deltaHi P T n ∈ I := by
        rw [he]
        exact phase0_diff hp' hq hl.symm (h₀ n hn m hm)
      have hz₁ : (2 : ZMod P)*d*deltaHi P T n ∈ I := by
        rw [he]
        exact phase1_diff hp' hq hl.symm (h₁ n hn m hm)
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ hn), hz₁⟩, ?_⟩
      change (n : ZMod P)/d * (2*d*deltaHi P T n) ∈ I
      rw [show (n : ZMod P)/d * (2*d*deltaHi P T n) =
        2*((n : ZMod P)/d*d)*deltaHi P T n by ring, div_mul_cancel₀ _ hd']
      exact hz₀
    · intro n hn m hm he
      obtain ⟨hl,hh⟩ := Prod.mk.inj he
      exact deltaHi_unique T hp' (hr n hn) (hr m hm) ((div_left_inj₀ hd').mp hl)
        (mul_left_cancel₀ (mul_ne_zero (small_ne hp).1 hd') hh)
  have hu := cone_count Y I U Q (fun _ hx _ hy => centered_add hx hy)
    (by simpa [I, ZMod.card] using small_centered hqp)
    (by simpa [U, ZMod.card] using large_centered hqp)
    (by simpa [ZMod.card] using hy) (by simpa [ZMod.card] using hb)
  rw [ZMod.card] at hu
  exact (Nat.mul_le_mul_left _ hc).trans hu


def level (P d : ℕ) := if P ∣ d then if P^2 ∣ d then 1 else 2 else 3

theorem level_range (P d : ℕ) : level P d ∈ Icc 1 3 := by
  simp only [level, mem_Icc]
  split_ifs <;> omega

theorem phase_count (hp : 3 < P) (hq : 0 < Q) (hb : Q^4 ≤ P) (d : ℕ)
    (T : Finset ℕ) (hr : ∀ n ∈ T, n < P^2)
    (h₀ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m))
    (h₁ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase1 P d n) = phaseIdx P Q (phase1 P d m))
    (h₂ : ∀ n ∈ T, ∀ m ∈ T, phaseIdx P Q (phase2 P d n) = phaseIdx P Q (phase2 P d m)) :
    Q^(level P d)*T.card ≤ 53*P^2 := by
  have hqp : Q ≤ P := (Nat.le_self_pow (by decide : 4 ≠ 0) Q).trans hb
  unfold level
  split
  case isFalse hd => exact phase_live hp hq hb hd T hr h₀ h₁ h₂
  case isTrue hd =>
    have h := phase0_count hp hq T hr h₀
    have hu := small_centered hqp
    split
    case isTrue =>
      have hlo : (lowSet P T).card ≤ P :=
        (lowSet P T).card_le_univ.trans (ZMod.card P).le
      calc
        _ ≤ Q*((lowSet P T).card*(centered P (P/Q)).card + P) := by
          rw [pow_one]
          exact Nat.mul_le_mul_left _ h
        _ = (lowSet P T).card * (Q * (centered P (P/Q)).card) + Q*P := by ring
        _ ≤ P*(3*P) + P*P := Nat.add_le_add (Nat.mul_le_mul hlo hu)
          (Nat.mul_le_mul_right _ hqp)
        _ ≤ _ := by nlinarith
    case isFalse hh =>
      obtain ⟨v,rfl⟩ := hd
      have hv : (v : ZMod P) ≠ 0 := by
        intro he
        obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
        apply hh
        exact ⟨k, by rw [hk, pow_two, mul_assoc]⟩
      have hl := low_count (Q := Q) T ((2 : ZMod P)*(v : ZMod P)) (mul_ne_zero (small_ne hp).1 hv)
        (fun n hn m hm => phase_mid_diff (by omega) hq (h₁ n hn m hm))
      have hlo := (Nat.mul_le_mul_left Q hl).trans hu
      have hs : Q^2 ≤ P := (Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)).trans hb
      calc
        _ ≤ Q^2*((lowSet P T).card*(centered P (P/Q)).card + P) :=
          Nat.mul_le_mul_left _ h
        _ = (Q*(lowSet P T).card) * (Q*(centered P (P/Q)).card) + Q^2*P := by ring
        _ ≤ (3*P)*(3*P) + P*P := Nat.add_le_add (Nat.mul_le_mul hlo hu)
          (Nat.mul_le_mul_right _ hs)
        _ ≤ _ := by nlinarith

end
end Erdos1183.Fast
