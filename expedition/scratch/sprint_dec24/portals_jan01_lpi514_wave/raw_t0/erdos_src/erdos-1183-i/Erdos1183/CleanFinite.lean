import Erdos1183.CleanAnchor

/-!
Full finite arithmetic row lemma. The normalized estimate is simultaneous
in the active subset, the denominator class, the step, the anchored word
collection, and the four observed sites. Every length loss is polynomial.
-/
namespace Erdos1183.Fast
open Finset
noncomputable section

def batch (P : ℕ) (S : Finset ℕ) : Prop :=
   (∀ p ∈ S, (p.Prime ∧ 64 ≤ p) ∧ p%4 = 1) ∧
   3 < P ∧ modulus S ^ 4 ≤ P ∧ (modulus S).Coprime P

def code (P : ℕ) (S : Finset ℕ) (s n d : ℕ) :=
  row P (modulus S) (phaseBins S) s n d

def records (P : ℕ) (S : Finset ℕ) (s : ℕ) (T : Finset (ℕ × ℕ)) :=
  T.image (labels P (modulus S) (phaseBins S) s)

def ClassAnchor (P : ℕ) (S : Finset ℕ) (s k : ℕ)
    (A : Finset ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ T, active S x.2 = A ∧ level P x.2 = k) ∧
  ∃ i : Fin s, ∀ x ∈ T, ∀ y ∈ T, code P S s x.1 x.2 i = code P S s y.1 y.2 i

def ClassHits (P : ℕ) (S : Finset ℕ) (s k L : ℕ)
    (A : Finset ℕ) (N : Finset ℕ) : Prop :=
  N = ∅ ∨ ∃ (d a : ℕ) (t : Fin 4 → Fin s),
    active S d = A ∧ level P d = k ∧ StrictMono t ∧
    (∀ n ∈ N, a ≤ n ∧ n < a+L) ∧
    ∀ n ∈ N, ∀ m ∈ N, ∀ i, code P S s n d (t i) = code P S s m d (t i)

variable {P s k L : ℕ} {S A : Finset ℕ}

theorem ratio_arith {x y b u f M d r : ℕ}
    (hd : 0 < d) (hr : 0 < r)
    (h₁ : x ≤ b*u) (h₂ : x*d ≤ b*u*M) (h₃ : u*r*y ≤ f) :
    (x : ℝ)*y ≤ (b : ℝ)*f * (min 1 ((M : ℝ)/d) / r) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hx : (x : ℝ) ≤ (b : ℝ)*u*min 1 ((M : ℝ)/d) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one, ← mul_div_assoc]
    exact le_min (by exact_mod_cast h₁) ((le_div_iff₀ hd').mpr (by exact_mod_cast h₂))
  have hy : (u : ℝ)*y ≤ (f : ℝ)/r := by
    rw [le_div_iff₀ hr', mul_right_comm]
    exact_mod_cast h₃
  calc
    _ ≤ ((b : ℝ)*u*min 1 ((M : ℝ)/d))*y := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (b : ℝ)*min 1 ((M : ℝ)/d)*(u*y) := by ring
    _ ≤ (b : ℝ)*min 1 ((M : ℝ)/d)*((f : ℝ)/r) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by ring

theorem class_mass [Fact P.Prime] (hb : batch P S) (hL : period P (modulus S) ≤ L)
    (ha : A ⊆ S) {N : Finset ℕ} (hN : ClassHits P S s k L A N) :
    ((modulus S)^k * modulus A) * min (phaseBins S) (inactive S A) * N.card ≤
      212 * frequencyBudget s * L := by
  obtain ⟨hs,hp,hq,hc⟩ := hb
  rcases hN with rfl|⟨d,a,t,hd,hk,ht,hr,hw⟩
  · simp
  have h₀ := mod_pos (fun p hp => (hs p hp).1.1)
  have hm : 0 < phaseBins S := by unfold phaseBins; positivity
  have hcop : (modulus A).Coprime (4*d^3) := by
    rw [← hd]
    exact active_coprime (fun p hp => (hs p hp).1) d
  rw [← hk]
  exact four_interval hp h₀ hm hq hc (split_modulus ha) hcop ht hL N hr hw

theorem class_gain [Fact P.Prime] (hb : batch P S) (hL : period P (modulus S) ≤ L)
    (ha : A ⊆ S) {T : Finset (ℕ × ℕ)} {N : Finset ℕ}
    (hT : ClassAnchor P S s k A T) (hN : ClassHits P S s k L A N) :
    ((records P S s T).card : ℝ) * N.card ≤
      (anchorBudget s : ℝ) * (212 * frequencyBudget s * L) * factor S A := by
  obtain ⟨ht,i,hi⟩ := hT
  have hm : 0 < phaseBins S := by unfold phaseBins; positivity
  have hg := inactive_pos (fun p hp => (hb.1 p hp).1.2) A
  have hh := anchor_two_counts (P := P) (by have := hb.2.1; omega) hm hb.1 ha i T ht hi
  have h₁ : (records P S s T).card ≤ anchorBudget s * ((modulus S)^k * modulus A) := by
    rw [← mul_assoc]
    exact hh.1
  have h₂ : (records P S s T).card * 4^A.card ≤
      anchorBudget s * ((modulus S)^k * modulus A) * phaseBins S := by
    rw [← mul_assoc]
    exact hh.2
  have h := ratio_arith (by positivity) (lt_min hm hg) h₁ h₂ (class_mass hb hL ha hN)
  simpa only [factor, Nat.cast_mul, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat] using h

theorem finite_row_sum [Fact P.Prime] (hb : batch P S) (hL : period P (modulus S) ≤ L)
    (T : Fin 3 → Finset ℕ → Finset (ℕ × ℕ)) (N : Fin 3 → Finset ℕ → Finset ℕ)
    (hT : ∀ k A, A ⊆ S → ClassAnchor P S s (k.val+1) A (T k A))
    (hN : ∀ k A, A ⊆ S → ClassHits P S s (k.val+1) L A (N k A)) :
    (∑ k, ∑ A ∈ S.powerset, ((records P S s (T k A)).card : ℝ) * (N k A).card) ≤
      1272 * (anchorBudget s : ℝ) * frequencyBudget s * L * ((4:ℝ)/5)^S.card := by
  have h := weighted_sum_le (fun p hp => (hb.1 p hp).1.2)
    (fun k : Fin 3 => fun A => ((records P S s (T k A)).card : ℝ) * (N k A).card)
    ((anchorBudget s : ℝ)*(212 * frequencyBudget s * L)) (by positivity)
    (fun k A ha => class_gain hb hL ha (hT k A ha) (hN k A ha))
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end
end Erdos1183.Fast
