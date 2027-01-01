import Erdos1183.CleanRecover
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Pi

/-!
Images of active steps and of their fourth powers. The last bound
keeps the factor 4 for every active prime, even for short rows.
-/
namespace Erdos1183.Fast
open Finset
open scoped Classical
noncomputable section

def powersAt (p : ℕ) : Finset ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let R := (powMonoidHom 4 : (ZMod p)ˣ →* (ZMod p)ˣ).range
    (univ : Finset R).image fun z => (z.val : ZMod p).val
  else ∅

theorem mem_powersAt {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : ¬p ∣ d) :
    d^4 % p ∈ powersAt p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u := Units.mk0 (d : ZMod p) (by
    intro h
    exact hd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  unfold powersAt
  rw [dite_eq_left hp]
  apply mem_image.mpr
  refine ⟨⟨u^4, MonoidHom.mem_range.mpr ⟨u, rfl⟩⟩, mem_univ _, ?_⟩
  change ((↑(u^4) : ZMod p)).val = _
  rw [Units.val_pow_eq_pow_val]
  change ((d : ZMod p)^4).val = _
  rw [← Nat.cast_pow, ZMod.val_natCast]

theorem powersAt_card {p : ℕ} (hp : p.Prime) (hr : p % 4 = 1) :
    (powersAt p).card * 4 ≤ p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := (powMonoidHom 4 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hR : Nat.card R = (p-1) / 4 := by
    have hdiv : 4 ∣ p-1 := by omega
    have hu : Nat.card (ZMod p)ˣ = p-1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    unfold R
    rw [IsCyclic.card_powMonoidHom_range, hu, Nat.gcd_eq_right hdiv]
  have hi : (powersAt p).card ≤ Nat.card R := by
    unfold powersAt
    rw [dite_eq_left hp, Nat.card_eq_fintype_card, ← card_univ]
    exact card_image_le
  rw [hR] at hi
  exact (Nat.mul_le_mul_right _ hi).trans ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))

theorem modEq_product {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {x y : ℕ} (h : ∀ p ∈ S, x ≡ y [MOD p]) :
    x ≡ y [MOD modulus S] := by
  induction S using Finset.induction_on with
  | empty => simpa only [modulus, prod_empty] using (Nat.modEq_one : x ≡ y [MOD 1])
  | @insert p T hp ih =>
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hpr := hs p (mem_insert_self _ _)
    have hc : p.Coprime (modulus T) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpr (hT q hq)).mpr (by rintro rfl; exact hp hq)
    rw [show modulus (insert p T) = p * modulus T from prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (mem_insert_self _ _), ih hT (fun q hq => h q (mem_insert_of_mem hq))⟩

theorem prime_dvd_modulus {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    p ∣ modulus S := dvd_prod_of_mem (fun x => x) hp

theorem projected_count {S A : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (T : Finset ℕ) (f : ℕ → ℕ) (pieces : ℕ → Finset ℕ)
    (ho : ∀ d ∈ T, ∀ p ∈ S, p ∉ A → p ∣ f d)
    (hi : ∀ d ∈ T, ∀ p ∈ A, f d % p ∈ pieces p)
    (ha : A ⊆ S) :
    (T.image fun d => f d % modulus S).card ≤ ∏ p ∈ A, (pieces p).card := by
  let proj (n : ℕ) (p : ℕ) (_ : p ∈ A) := n % p
  rw [← Finset.card_pi A (α := fun _ => ℕ)]
  apply card_le_card_of_injOn proj
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    apply mem_pi.mpr
    intro p hp
    unfold proj
    rw [Nat.mod_mod_of_dvd _ (prime_dvd_modulus (ha hp))]
    exact hi d hd p hp
  · intro x hx y hy he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨e, he', rfl⟩ := mem_image.mp hy
    apply modEq_product hs
    intro p hp
    by_cases hp' : p ∈ A
    · have h := congrFun (congrFun he p) hp'
      unfold proj at h
      rw [Nat.mod_mod_of_dvd _ (prime_dvd_modulus hp),
        Nat.mod_mod_of_dvd _ (prime_dvd_modulus hp)] at h
      exact h
    · exact (Nat.mod_eq_zero_of_dvd (ho d hd p hp hp')).trans
        (Nat.mod_eq_zero_of_dvd (ho e he' p hp hp')).symm

theorem inactive_dvd {S A : Finset ℕ} {d p : ℕ} (ha : active S d = A)
    (hp : p ∈ S) (hn : p ∉ A) : p ∣ d := by
  by_contra hd
  exact hn (ha ▸ mem_filter.mpr ⟨hp, hd⟩)

theorem step_count {S A : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (ha : A ⊆ S)
    (T : Finset ℕ) (h : ∀ d ∈ T, active S d = A) :
    (T.image fun d => d % modulus S).card ≤ modulus A := by
  have hb := projected_count hs T id range
    (fun d hd _ hp hn => inactive_dvd (h d hd) hp hn)
    (fun d _ p hp => mem_range.mpr (Nat.mod_lt _ (hs p (ha hp)).pos)) ha
  simpa [modulus] using hb

theorem fourth_count {S A : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p%4 = 1) (ha : A ⊆ S)
    (T : Finset ℕ) (h : ∀ d ∈ T, active S d = A) :
    (T.image fun d => d^4 % modulus S).card * 4^A.card ≤ modulus A := by
  have hi : ∀ d ∈ T, ∀ p ∈ A, d^4 % p ∈ powersAt p := by
    intro d hd p hp
    have hm : p ∈ active S d := (h d hd).symm ▸ hp
    exact mem_powersAt (hs p (ha hp)).1 d (mem_filter.mp hm).2
  have hb := projected_count (fun p hp => (hs p hp).1) T (fun d => d^4) powersAt
    (fun d hd _ hp hn => dvd_pow (inactive_dvd (h d hd) hp hn) (by decide)) hi ha
  refine (Nat.mul_le_mul_right (4^A.card) hb).trans ?_
  rw [← prod_const (s := A) (4 : ℕ), ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  exact fun p hp => powersAt_card (hs p (ha hp)).1 (hs p (ha hp)).2

end
end Erdos1183.Fast
