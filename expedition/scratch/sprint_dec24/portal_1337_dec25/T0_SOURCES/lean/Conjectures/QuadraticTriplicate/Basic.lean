import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Quadratic three-to-one maps: characters, the image set and the APN property

Base file of the formalization of `results/quadratic-triplicate-functions`.
-/

set_option linter.unusedSectionVars false

namespace Conjectures.QuadraticTriplicate

open Finset

/-- The sign character of the field with two elements. -/
def sg (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := rfl

lemma sg_one : sg 1 = -1 := rfl

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  revert a b; decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma zmod2_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (zmod2_cases a).resolve_left h

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma add_self (x : V) : x + x = 0 := ZModModule.add_self x

lemma add_add_self_right (x y : V) : x + y + y = x := by
  rw [add_assoc, add_self, add_zero]

lemma add_eq_zero_iff_eq' {x y : V} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [add_add_self_right] using this
  · rintro rfl; exact add_self x

lemma neg_eq_self' (x : V) : -x = x := ZModModule.neg_eq_self x

noncomputable instance instFintypeHom : Fintype (W →+ ZMod 2) :=
  haveI : Finite (W →+ ZMod 2) :=
    Finite.of_injective (fun f => (f : W → ZMod 2)) DFunLike.coe_injective
  Fintype.ofFinite _

noncomputable instance : DecidableEq (W →+ ZMod 2) := Classical.decEq _

lemma exists_fn {w : W} (hw : w ≠ 0) : ∃ φ : W →+ ZMod 2, φ w = 1 := by
  have : ¬ ∀ φ : Module.Dual (ZMod 2) W, φ w = 0 := fun h =>
    hw ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) w).1 h)
  push Not at this
  obtain ⟨φ, hφ⟩ := this
  exact ⟨φ.toAddMonoidHom, zmod2_ne_zero hφ⟩

/-- Orthogonality of characters, summing over the group. -/
lemma sum_sg_hom (ψ : V →+ ZMod 2) :
    ∑ x, sg (ψ x) = if ψ = 0 then (Fintype.card V : ℤ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have : ∃ a, ψ a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (AddMonoidHom.ext fun x => by simpa using hc x)
    obtain ⟨a, ha⟩ := this
    have ha1 := zmod2_ne_zero ha
    have h1 : ∑ x, sg (ψ (x + a)) = ∑ x, sg (ψ x) :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => sg (ψ x))
    have h2 : ∑ x, sg (ψ (x + a)) = -∑ x, sg (ψ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_add, sg_add, ha1, sg_one]; ring
    omega

/-- Orthogonality of characters, summing over the characters. -/
lemma sum_sg_fn (w : W) :
    ∑ φ : W →+ ZMod 2, sg (φ w)
      = if w = 0 then (Fintype.card (W →+ ZMod 2) : ℤ) else 0 := by
  split_ifs with h
  · subst h; simp
  · obtain ⟨φ₀, h0⟩ := exists_fn h
    have h1 : ∑ φ : W →+ ZMod 2, sg ((φ + φ₀) w) = ∑ φ : W →+ ZMod 2, sg (φ w) :=
      Equiv.sum_comp (Equiv.addRight φ₀) (fun φ : W →+ ZMod 2 => sg (φ w))
    have h2 : ∑ φ : W →+ ZMod 2, sg ((φ + φ₀) w) = -∑ φ : W →+ ZMod 2, sg (φ w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [AddMonoidHom.add_apply, sg_add, h0, sg_one]; ring
    omega

lemma card_fn : Fintype.card (W →+ ZMod 2) = Fintype.card W := by
  have h1 : ∑ w : W, ∑ φ : W →+ ZMod 2, sg (φ w) = (Fintype.card (W →+ ZMod 2) : ℤ) := by
    simp [sum_sg_fn]
  have h2 : ∑ φ : W →+ ZMod 2, ∑ w : W, sg (φ w) = (Fintype.card W : ℤ) := by
    simp [sum_sg_hom]
  rw [Finset.sum_comm] at h1
  exact_mod_cast h1.symm.trans h2

/-- The polar form of a map between binary spaces. -/
def polar (F : V → W) (x y : V) : W := F (x + y) + F x + F y

lemma polar_comm (F : V → W) (x y : V) : polar F x y = polar F y x := by
  unfold polar; rw [add_comm x y]; abel

/-- The hypotheses of the theorem: `F` is quadratic (its polar form is biadditive), zero has
only itself as a preimage, every other value has exactly three preimages, and both spaces have
binary dimension `2 m`. -/
structure Triplicate (F : V → W) (m : ℕ) : Prop where
  polar_add : ∀ x y z, polar F (x + y) z = polar F x z + polar F y z
  zero_iff : ∀ x, F x = 0 ↔ x = 0
  three : ∀ x, x ≠ 0 → (univ.filter fun y => F y = F x).card = 3
  cardV : Fintype.card V = 4 ^ m
  cardW : Fintype.card W = 4 ^ m

lemma tau_sq (m : ℕ) : ((-2 : ℤ) ^ m) ^ 2 = 4 ^ m := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma tau_emod (m : ℕ) : ((-2 : ℤ) ^ m) % 3 = 1 := by
  have : ((-2 : ℤ) ^ m) ≡ 1 ^ m [ZMOD 3] := Int.ModEq.pow _ (by decide)
  rw [one_pow] at this
  exact this

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma F_zero : F 0 = 0 :=
  (hF.zero_iff 0).2 rfl

lemma polar_add_right (x y z : V) : polar F x (y + z) = polar F x y + polar F x z := by
  rw [polar_comm, hF.polar_add, polar_comm F y, polar_comm F z]

/-- The polar form as an additive map in its second argument. -/
def B (x : V) : V →+ W := AddMonoidHom.mk' (polar F x) (hF.polar_add_right x)

@[simp] lemma B_apply (x y : V) : hF.B x y = polar F x y := rfl

lemma polar_zero_right (x : V) : polar F x 0 = 0 := (hF.B x).map_zero

lemma polar_zero_left (x : V) : polar F 0 x = 0 := by
  rw [polar_comm, hF.polar_zero_right]

lemma polar_self (x : V) : polar F x x = 0 := by
  unfold polar; rw [add_self, hF.F_zero, zero_add, add_self]

lemma map_add (x y : V) : F (x + y) = F x + F y + polar F x y := by
  unfold polar
  have h : F x + F y + (F (x + y) + F x + F y)
      = F (x + y) + (F x + F x) + (F y + F y) := by abel
  rw [h, add_self, add_self, add_zero, add_zero]

end Triplicate

/-- The set of nonzero values. -/
def T (F : V → W) : Finset W := (univ.erase (0 : V)).image F

/-- The number of `t ∈ T` with `t + c ∈ T`. -/
def Ic (F : V → W) (c : W) : ℕ := ((T F).filter fun t => t + c ∈ T F).card

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma mem_T {t : W} : t ∈ T F ↔ ∃ x, x ≠ 0 ∧ F x = t := by
  have := hF.cardV
  simp [T]

lemma map_mem_T {x : V} (hx : x ≠ 0) : F x ∈ T F := hF.mem_T.2 ⟨x, hx, rfl⟩

lemma zero_notMem_T : (0 : W) ∉ T F := by
  rw [hF.mem_T]
  rintro ⟨x, hx, h⟩
  exact hx ((hF.zero_iff x).1 h)

lemma card_fiber {t : W} (ht : t ∈ T F) :
    ((univ.erase (0 : V)).filter fun x => F x = t).card = 3 := by
  obtain ⟨x, hx, rfl⟩ := hF.mem_T.1 ht
  rw [← hF.three x hx]
  congr 1
  ext y
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
  intro h hy
  subst hy
  rw [hF.F_zero] at h
  exact hx ((hF.zero_iff x).1 h.symm)

lemma sum_comp (f : W → ℤ) : ∑ x, f (F x) = f 0 + 3 * ∑ t ∈ T F, f t := by
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : V)), hF.F_zero, add_comm,
    ← Finset.sum_fiberwise_of_maps_to (g := F) (t := T F)
      (fun x hx => hF.map_mem_T (ne_of_mem_erase hx)), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f t) (fun x hx => by rw [(mem_filter.1 hx).2]),
    Finset.sum_const, hF.card_fiber ht]
  simp

lemma card_T : 3 * (T F).card + 1 = 4 ^ m := by
  have h := hF.sum_comp (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, card_univ, hF.cardV, nsmul_eq_mul, mul_one] at h
  have h' : ((4 ^ m : ℕ) : ℤ) = 1 + 3 * ((T F).card : ℤ) := by simpa using h
  omega

end Triplicate

/-- The radical of the component `b ∘ F`. -/
noncomputable def rad (F : V → W) (b : W →+ ZMod 2) : Finset V :=
  univ.filter fun z => ∀ x, b (polar F z x) = 0

/-- The character sum of the component `b ∘ F`. -/
def walsh (F : V → W) (b : W →+ ZMod 2) : ℤ := ∑ x, sg (b (F x))

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma walsh_sq (b : W →+ ZMod 2) :
    walsh F b ^ 2 = (4 : ℤ) ^ m * ∑ z ∈ rad F b, sg (b (F z)) := by
  have h1 : walsh F b ^ 2 = ∑ x, ∑ z, sg (b (F x)) * sg (b (F (x + z))) := by
    rw [sq, walsh, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => sg (b (F x)) * sg (b (F y)))).symm
  have h2 : ∀ x z, sg (b (F x)) * sg (b (F (x + z)))
      = sg (b (F z)) * sg ((b.comp (hF.B z)) x) := by
    intro x z
    rw [← sg_add, ← sg_add, AddMonoidHom.comp_apply, B_apply, hF.map_add x z, polar_comm F x z,
      _root_.map_add, _root_.map_add]
    congr 1
    have h : b (F x) + b (F x) = 0 := CharTwo.add_self_eq_zero _
    linear_combination h
  rw [h1, Finset.sum_comm]
  simp_rw [h2, ← Finset.mul_sum, sum_sg_hom]
  rw [rad, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : (b.comp (hF.B z) = 0) ↔ ∀ x, b (polar F z x) = 0 := by
    constructor
    · intro h x; simpa using DFunLike.congr_fun h x
    · intro h; exact AddMonoidHom.ext fun x => by simpa using h x
  simp only [this, hF.cardV]
  push_cast
  split_ifs <;> ring

/-- On the radical the component is linear, so its sum is the size of the radical or zero. -/
lemma sum_rad (b : W →+ ZMod 2) :
    (∑ z ∈ rad F b, sg (b (F z))) = 0 ∨
      (∑ z ∈ rad F b, sg (b (F z))) = (rad F b).card ∧ ∀ z ∈ rad F b, b (F z) = 0 := by
  by_cases h : ∀ z ∈ rad F b, b (F z) = 0
  · right
    refine ⟨?_, h⟩
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun z hz => by rw [h z hz, sg_zero])]
    simp
  · left
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have ha1 := zmod2_ne_zero hne
    have hmem : ∀ z, z + a ∈ rad F b ↔ z ∈ rad F b := by
      intro z
      simp only [rad, mem_filter, mem_univ, true_and] at ha ⊢
      constructor <;> intro hz x
      · have := hz x
        rwa [hF.polar_add, _root_.map_add, ha x, add_zero] at this
      · rw [hF.polar_add, _root_.map_add, ha x, hz x, add_zero]
    have h1 : ∑ z ∈ rad F b, sg (b (F (z + a))) = ∑ z ∈ rad F b, sg (b (F z)) :=
      Finset.sum_equiv (Equiv.addRight a) (fun z => by simp [hmem]) (fun z _ => rfl)
    have h2 : ∑ z ∈ rad F b, sg (b (F (z + a))) = -∑ z ∈ rad F b, sg (b (F z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : b (polar F z a) = 0 := (mem_filter.1 hz).2 a
      rw [hF.map_add, _root_.map_add, _root_.map_add, hz', add_zero, sg_add, ha1, sg_one]
      ring
    omega

lemma walsh_eq (b : W →+ ZMod 2) : walsh F b = 1 + 3 * ∑ t ∈ T F, sg (b t) := by
  rw [walsh, hF.sum_comp (fun w => sg (b w)), _root_.map_zero, sg_zero]

lemma sum_walsh : ∑ b : W →+ ZMod 2, walsh F b = (4 : ℤ) ^ m := by
  unfold walsh
  rw [Finset.sum_comm]
  simp_rw [sum_sg_fn, hF.zero_iff, card_fn, hF.cardW]
  simp

lemma sum_walsh_sq : ∑ b : W →+ ZMod 2, walsh F b ^ 2 = (4 : ℤ) ^ m * (3 * 4 ^ m - 2) := by
  have h1 : ∀ b : W →+ ZMod 2, walsh F b ^ 2 = ∑ x, ∑ y, sg (b (F x + F y)) := by
    intro b
    rw [sq, walsh, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [_root_.map_add, sg_add]
  have h2 : ∀ x : V, ∑ y, (if F x + F y = 0 then (4 : ℤ) ^ m else 0)
      = 4 ^ m * (if x = 0 then 1 else 3) := by
    intro x
    simp_rw [add_eq_zero_iff_eq']
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    congr 1
    split_ifs with hx
    · subst hx
      have : (univ.filter fun y => F 0 = F y) = {0} := by
        ext y
        rw [mem_filter, mem_singleton, hF.F_zero, eq_comm, hF.zero_iff]
        simp
      rw [this]; simp
    · have : (univ.filter fun y => F x = F y) = univ.filter fun y => F y = F x := by
        ext y; simp [eq_comm]
      rw [this, hF.three x hx]; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ x : V, ∑ b : W →+ ZMod 2, ∑ y, sg (b (F x + F y))
      = 4 ^ m * (if x = 0 then 1 else 3) := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [sum_sg_fn, card_fn, hF.cardW]
    push_cast
    exact h2 x
  simp_rw [h3]
  rw [← Finset.mul_sum, ← Finset.sum_erase_add _ _ (mem_univ (0 : V))]
  have : ∑ x ∈ univ.erase (0 : V), (if x = 0 then (1 : ℤ) else 3) = 3 * (4 ^ m - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => (3 : ℤ))
      (fun x hx => by simp only [ne_of_mem_erase hx, ite_false]), Finset.sum_const,
      card_erase_of_mem (mem_univ _), card_univ, hF.cardV, nsmul_eq_mul]
    have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    push_cast [this]; ring
  rw [this]; simp only [ite_true]; ring

lemma walsh_dvd (b : W →+ ZMod 2) :
    ∃ t : ℤ, walsh F b = (-2) ^ m * t ∧ t % 3 = 1 := by
  have hmod : walsh F b % 3 = 1 := by rw [hF.walsh_eq]; omega
  have hne : walsh F b ≠ 0 := by intro h; rw [h] at hmod; simp at hmod
  have hsq := hF.walsh_sq b
  have hdvd : ((-2 : ℤ) ^ m) ^ 2 ∣ walsh F b ^ 2 := by
    rw [tau_sq, hsq]; exact dvd_mul_right _ _
  rw [Int.pow_dvd_pow_iff two_ne_zero] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, ht, ?_⟩
  rw [ht, Int.mul_emod, tau_emod] at hmod
  omega

/-- The two possible values of the character sum of a nonzero component. -/
lemma walsh_values {b : W →+ ZMod 2} (hb : b ≠ 0) :
    walsh F b = (-2) ^ m ∨ walsh F b = -2 * (-2) ^ m := by
  choose t ht hmod using hF.walsh_dvd
  have h0 : walsh F (0 : W →+ ZMod 2) = 4 ^ m := by
    simp [walsh, hF.cardV]
  have hτ : ((-2 : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs1 : ∑ b ∈ univ.erase (0 : W →+ ZMod 2), t b = 0 := by
    have h := hF.sum_walsh
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : W →+ ZMod 2)), h0] at h
    simp_rw [ht, ← Finset.mul_sum] at h
    have : (-2 : ℤ) ^ m * ∑ b ∈ univ.erase (0 : W →+ ZMod 2), t b = 0 := by omega
    exact (mul_eq_zero.1 this).resolve_left hτ
  have hs2 : ∑ b ∈ univ.erase (0 : W →+ ZMod 2), t b ^ 2 = 2 * (4 ^ m - 1) := by
    have h := hF.sum_walsh_sq
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : W →+ ZMod 2)), h0] at h
    simp_rw [ht, mul_pow, tau_sq, ← Finset.mul_sum] at h
    have h4 : (4 : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ h4
    linear_combination h
  have hcard : ((univ.erase (0 : W →+ ZMod 2)).card : ℤ) = 4 ^ m - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_fn, hF.cardW]
    have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    push_cast [this]; ring
  have hsum : ∑ b ∈ univ.erase (0 : W →+ ZMod 2), (t b - 1) * (t b + 2) = 0 := by
    have : ∀ b, (t b - 1) * (t b + 2) = t b ^ 2 + t b - 2 := fun b => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hs1, hs2,
      nsmul_eq_mul, hcard]
    ring
  have hnn : ∀ b ∈ univ.erase (0 : W →+ ZMod 2), 0 ≤ (t b - 1) * (t b + 2) := by
    intro b _
    have := hmod b
    rcases le_or_gt 1 (t b) with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum b (mem_erase.2 ⟨hb, mem_univ _⟩)
  rcases mul_eq_zero.1 this with h | h
  · left; rw [ht, show t b = 1 by omega, mul_one]
  · right; rw [ht, show t b = -2 by omega, mul_comm]

/-- A nonzero component vanishes on its radical, whose size is one or four. -/
lemma rad_spec {b : W →+ ZMod 2} (hb : b ≠ 0) :
    (∀ z ∈ rad F b, b (F z) = 0) ∧
      (walsh F b = (-2) ^ m ∧ (rad F b).card = 1 ∨
        walsh F b = -2 * (-2) ^ m ∧ (rad F b).card = 4) := by
  have hsq := hF.walsh_sq b
  have h4 : (4 : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hτ : ((-2 : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : ∀ k : ℕ, k ≠ 0 → walsh F b ^ 2 = 4 ^ m * k →
      (∀ z ∈ rad F b, b (F z) = 0) ∧ (rad F b).card = k := by
    intro k hk h
    rw [hsq] at h
    have h' := mul_left_cancel₀ h4 h
    rcases hF.sum_rad b with h0 | ⟨h1, h2⟩
    · rw [h0] at h'; exact absurd (by exact_mod_cast h'.symm) hk
    · rw [h1] at h'; exact ⟨h2, by exact_mod_cast h'⟩
  rcases hF.walsh_values hb with h | h
  · obtain ⟨h1, h2⟩ := key 1 one_ne_zero (by rw [h, tau_sq]; simp)
    exact ⟨h1, Or.inl ⟨h, h2⟩⟩
  · obtain ⟨h1, h2⟩ := key 4 (by norm_num) (by rw [h, mul_pow, tau_sq]; push_cast; ring)
    exact ⟨h1, Or.inr ⟨h, h2⟩⟩

/-- The sum of the radical sizes of all components. -/
lemma sum_card_rad : ∑ b : W →+ ZMod 2, ((rad F b).card : ℤ) = 3 * 4 ^ m - 2 := by
  have h0 : (rad F (0 : W →+ ZMod 2)).card = 4 ^ m := by
    simp [rad, hF.cardV]
  have h4 : (4 : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h : ∀ b : W →+ ZMod 2, b ≠ 0 → walsh F b ^ 2 = 4 ^ m * ((rad F b).card : ℤ) := by
    intro b hb
    rcases (hF.rad_spec hb).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, tau_sq]; simp
    · rw [h1, h2, mul_pow, tau_sq]; push_cast; ring
  have hs := hF.sum_walsh_sq
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : W →+ ZMod 2))] at hs ⊢
  have h00 : walsh F (0 : W →+ ZMod 2) = 4 ^ m := by
    simp [walsh, hF.cardV]
  rw [Finset.sum_congr rfl (fun b hb => h b (ne_of_mem_erase hb)), ← Finset.mul_sum, h00] at hs
  rw [h0]
  apply mul_left_cancel₀ h4
  push_cast
  linear_combination hs

/-- The map is almost perfect nonlinear: the kernel of each nonzero polar map is trivial. -/
theorem apn {x y : V} (hx : x ≠ 0) (h : polar F x y = 0) : y = 0 ∨ y = x := by
  let ker : V → Finset V := fun z => univ.filter fun w => polar F z w = 0
  have hdual : ∀ z, ((univ.filter fun b : W →+ ZMod 2 => z ∈ rad F b).card : ℤ)
      = (ker z).card := by
    intro z
    have h1 : ∑ b : W →+ ZMod 2, ∑ w, sg (b (polar F z w))
        = (4 ^ m : ℤ) * (univ.filter fun b : W →+ ZMod 2 => z ∈ rad F b).card := by
      have : ∀ b : W →+ ZMod 2, ∑ w, sg (b (polar F z w))
          = if z ∈ rad F b then (4 ^ m : ℤ) else 0 := by
        intro b
        have := sum_sg_hom (b.comp (hF.B z))
        simp only [AddMonoidHom.comp_apply, B_apply] at this
        rw [this, hF.cardV]
        have e : (b.comp (hF.B z) = 0) ↔ z ∈ rad F b := by
          simp only [rad, mem_filter, mem_univ, true_and]
          constructor
          · intro h x; simpa using DFunLike.congr_fun h x
          · intro h; exact AddMonoidHom.ext fun x => by simpa using h x
        simp only [e]
        push_cast; rfl
      simp_rw [this]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_comm]
    have h2 : ∑ b : W →+ ZMod 2, ∑ w, sg (b (polar F z w)) = (4 ^ m : ℤ) * (ker z).card := by
      rw [Finset.sum_comm]
      simp_rw [sum_sg_fn, card_fn, hF.cardW]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_comm]
      push_cast; rfl
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (4 : ℤ) ≠ 0)) (h1.symm.trans h2)
  have hsum : ∑ z, ((ker z).card : ℤ) = 3 * 4 ^ m - 2 := by
    rw [← hF.sum_card_rad]
    have e1 : ∑ b : W →+ ZMod 2, ((rad F b).card : ℤ)
        = ∑ z, ((univ.filter fun b : W →+ ZMod 2 => z ∈ rad F b).card : ℤ) := by
      simp only [rad, mem_filter, mem_univ, true_and, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [e1]
    exact Finset.sum_congr rfl fun z _ => (hdual z).symm
  have hsub : ∀ z, z ≠ 0 → {0, z} ⊆ ker z := by
    intro z _ w hw
    rcases mem_insert.1 hw with rfl | hw
    · simp [ker, hF.polar_zero_right]
    · rw [mem_singleton.1 hw]; simp [ker, hF.polar_self]
  have hle : ∀ z ∈ univ.erase (0 : V), (2 : ℤ) ≤ (ker z).card := by
    intro z hz
    have hz0 := ne_of_mem_erase hz
    have := card_le_card (hsub z hz0)
    rw [card_pair hz0.symm] at this
    exact_mod_cast this
  have h0 : (ker 0).card = 4 ^ m := by
    simp [ker, hF.polar_zero_left, hF.cardV]
  have heq : ∑ z ∈ univ.erase (0 : V), (2 : ℤ)
      = ∑ z ∈ univ.erase (0 : V), ((ker z).card : ℤ) := by
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : V)), h0] at hsum
    rw [Finset.sum_const, card_erase_of_mem (mem_univ _), card_univ, hF.cardV, nsmul_eq_mul]
    push_cast [h1] at hsum ⊢
    omega
  have hx2 := ((Finset.sum_eq_sum_iff_of_le hle).1 heq) x (mem_erase.2 ⟨hx, mem_univ _⟩)
  have hk : ({0, x} : Finset V) = ker x := by
    refine eq_of_subset_of_card_le (hsub x hx) ?_
    rw [card_pair hx.symm]
    exact_mod_cast hx2.symm.le
  have : y ∈ ker x := by simp [ker, h]
  rw [← hk] at this
  simpa using this

/-- The image parameters. -/
theorem nine_Ic {c : W} (hc : c ≠ 0) :
    9 * (Ic F c : ℤ) = 4 ^ m + (-2) ^ m - 2 - (if c ∈ T F then 3 * (-2) ^ m + 6 else 0) := by
  set τ : ℤ := (-2) ^ m with hτ
  have hτ2 : τ ^ 2 = 4 ^ m := tau_sq m
  let f : (W →+ ZMod 2) → ℤ := fun b => ∑ t ∈ T F, sg (b t)
  have hf0 : 3 * f 0 + 1 = 4 ^ m := by
    have h := hF.card_T
    have : f 0 = (T F).card := by simp [f]
    rw [this]; exact_mod_cast h
  have hroot : ∀ b : W →+ ZMod 2, b ≠ 0 → (3 * f b + 1 - τ) * (3 * f b + 1 + 2 * τ) = 0 := by
    intro b hb
    have hw : walsh F b = 3 * f b + 1 := by rw [hF.walsh_eq, add_comm]
    rcases hF.walsh_values hb with h | h
    · rw [hw, ← hτ] at h
      rw [show 3 * f b + 1 - τ = 0 by omega, zero_mul]
    · rw [hw, ← hτ] at h
      rw [show 3 * f b + 1 + 2 * τ = 0 by omega, mul_zero]
  have htot : ∑ b : W →+ ZMod 2, sg (b c) * ((3 * f b + 1 - τ) * (3 * f b + 1 + 2 * τ))
      = (4 ^ m - τ) * (4 ^ m + 2 * τ) := by
    rw [Finset.sum_eq_single 0]
    · rw [AddMonoidHom.zero_apply, sg_zero, one_mul, hf0]
    · intro b _ hb; rw [hroot b hb, mul_zero]
    · simp
  have hA : ∑ b : W →+ ZMod 2, sg (b c) = 0 := by
    rw [sum_sg_fn, ite_eq_right hc]
  have hB : ∑ b : W →+ ZMod 2, sg (b c) * f b = if c ∈ T F then (4 : ℤ) ^ m else 0 := by
    simp only [f, Finset.mul_sum, ← sg_add, ← _root_.map_add]
    rw [Finset.sum_comm]
    simp_rw [sum_sg_fn, card_fn, hF.cardW, add_eq_zero_iff_eq']
    rw [Finset.sum_ite_eq]
    push_cast; rfl
  have hC : ∑ b : W →+ ZMod 2, sg (b c) * f b ^ 2 = 4 ^ m * (Ic F c : ℤ) := by
    have : ∀ b : W →+ ZMod 2, sg (b c) * f b ^ 2
        = ∑ t ∈ T F, ∑ t' ∈ T F, sg (b (c + t + t')) := by
      intro b
      show sg (b c) * (∑ t ∈ T F, sg (b t)) ^ 2 = _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      rw [_root_.map_add, _root_.map_add, sg_add, sg_add]; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    have : ∀ t ∈ T F, ∑ b : W →+ ZMod 2, ∑ t' ∈ T F, sg (b (c + t + t'))
        = if t + c ∈ T F then (4 : ℤ) ^ m else 0 := by
      intro t _
      rw [Finset.sum_comm]
      simp_rw [sum_sg_fn, card_fn, hF.cardW, add_eq_zero_iff_eq']
      rw [Finset.sum_ite_eq, add_comm c t]
      push_cast; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_comm]
    rfl
  have hexp : ∑ b : W →+ ZMod 2, sg (b c) * ((3 * f b + 1 - τ) * (3 * f b + 1 + 2 * τ))
      = 9 * ∑ b : W →+ ZMod 2, sg (b c) * f b ^ 2
        + 3 * (2 + τ) * ∑ b : W →+ ZMod 2, sg (b c) * f b
        + (1 - τ) * (1 + 2 * τ) * ∑ b : W →+ ZMod 2, sg (b c) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, hA, hB, hC, mul_zero, add_zero] at htot
  apply mul_left_cancel₀ (pow_ne_zero m (by norm_num : (4 : ℤ) ≠ 0))
  split_ifs at htot ⊢
  · linear_combination htot - 2 * hτ2
  · linear_combination htot - 2 * hτ2

lemma eight_Ic_le {c : W} (hc : c ≠ 0) : 8 * Ic F c ≤ 4 ^ m := by
  have h := hF.nine_Ic hc
  have hτ := tau_sq m
  have : 8 * (Ic F c : ℤ) ≤ 4 ^ m := by
    split_ifs at h
    · nlinarith [sq_nonneg ((-2 : ℤ) ^ m + 8)]
    · nlinarith [sq_nonneg ((-2 : ℤ) ^ m - 4)]
  exact_mod_cast this

end Triplicate

end Conjectures.QuadraticTriplicate
