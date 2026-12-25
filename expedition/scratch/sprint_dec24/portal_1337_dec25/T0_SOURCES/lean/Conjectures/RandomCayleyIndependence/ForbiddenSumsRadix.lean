import Conjectures.RandomCayleyIndependence.ForbiddenSumsLayer

/-!
# Forbidden sums: radix

Mixed-radix carry embedding of an abelian group and the layer hitting sets it yields (Section 3, large factors).
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- Base-`p` digits of a natural number as a vector over `F_p`. -/
def digitMap (p d : ℕ) (a : ℕ) : Fin d → ZMod p := fun i => ((a / p ^ i.val : ℕ) : ZMod p)

/-- The carry vector when adding two naturals in base `p`. -/
def carryVec (p d a b : ℕ) : Fin d → ZMod p :=
  fun i => if p ^ i.val ≤ a % p ^ i.val + b % p ^ i.val then 1 else 0

lemma digitMap_add (p d a b : ℕ) [NeZero p] :
    digitMap p d (a + b) = digitMap p d a + digitMap p d b + carryVec p d a b := by
  funext i
  have hpos : 0 < p ^ i.val := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))
  simp only [digitMap, carryVec, Pi.add_apply]
  rw [Nat.add_div hpos]
  push_cast
  split_ifs <;> simp

lemma digitMap_inj (p d : ℕ) (hp : 2 ≤ p) :
    ∀ a b : ℕ, a < p ^ d → b < p ^ d → digitMap p d a = digitMap p d b → a = b := by
  induction d with
  | zero =>
    intro a b ha hb _
    simp at ha hb; omega
  | succ d ih =>
    intro a b ha hb h
    have hpos : 0 < p := by omega
    have hmod : a % p = b % p := by
      have := congrFun h ⟨0, by omega⟩
      simp only [digitMap, pow_zero, Nat.div_one] at this
      exact (ZMod.natCast_eq_natCast_iff' a b p).1 this
    have hdiv : a / p = b / p := by
      refine ih (a / p) (b / p) ?_ ?_ ?_
      · rw [Nat.div_lt_iff_lt_mul hpos]; rwa [← pow_succ]
      · rw [Nat.div_lt_iff_lt_mul hpos]; rwa [← pow_succ]
      · funext i
        have := congrFun h ⟨i.val + 1, by omega⟩
        simp only [digitMap, pow_succ] at this ⊢
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        rw [mul_comm p]; exact this
    rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, hmod, hdiv]

/-- An approximately additive injection into the integers, with at most `3^k` corrections. -/
def Emb (Q : Type*) [AddCommGroup Q] [Finite Q] (k : ℕ) : Prop :=
  ∃ ψ : Q → ℕ, Function.Injective ψ ∧ (∀ x, ψ x < Nat.card Q) ∧
    ∃ R : Finset ℕ, R.card ≤ 3 ^ k ∧ ∀ x y c, ∃ r ∈ R, ψ (x + y + c) + r = ψ x + ψ y + ψ c

lemma emb_unit : Emb PUnit.{1} 0 := by
  refine ⟨fun _ => 0, fun x y _ => Subsingleton.elim _ _, ?_, {0}, by simp, ?_⟩
  · intro x; simp
  · intro x y c; exact ⟨0, by simp⟩

lemma zmod_carry (N : ℕ) [NeZero N] (a b c : ZMod N) :
    ∃ κ ≤ 2, (a + b + c).val + N * κ = a.val + b.val + c.val := by
  have h1 := ZMod.val_add a b
  have h2 := ZMod.val_add (a + b) c
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hs := ZMod.val_lt (a + b)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨(a.val + b.val) / N + ((a + b).val + c.val) / N, ?_, ?_⟩
  · have e1 : (a.val + b.val) / N ≤ 1 := by
      have : (a.val + b.val) / N < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have e2 : ((a + b).val + c.val) / N ≤ 1 := by
      have : ((a + b).val + c.val) / N < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    omega
  · have m1 := Nat.mod_add_div (a.val + b.val) N
    have m2 := Nat.mod_add_div ((a + b).val + c.val) N
    rw [h2]
    rw [h1] at m2 ⊢
    nlinarith [m1, m2]

lemma emb_prod (N : ℕ) [NeZero N] (Q : Type*) [AddCommGroup Q] [Finite Q] (k : ℕ)
    (h : Emb Q k) : Emb (ZMod N × Q) (k + 1) := by
  classical
  obtain ⟨ψ, hinj, hlt, R, hR, hcarry⟩ := h
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨fun q => q.1.val + N * ψ q.2, ?_, ?_, (Finset.range 3 ×ˢ R).image
    (fun t => N * (t.1 + t.2)), ?_, ?_⟩
  · intro q q' hq
    simp only at hq
    have h1 : q.1.val = q'.1.val := by
      have := congrArg (· % N) hq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have h2 : ψ q.2 = ψ q'.2 := by
      rw [h1] at hq
      have := Nat.add_left_cancel hq
      exact Nat.eq_of_mul_eq_mul_left hNpos this
    exact Prod.ext (ZMod.val_injective N h1) (hinj h2)
  · intro q
    have h1 := ZMod.val_lt q.1
    have h2 := hlt q.2
    rw [Nat.card_prod, Nat.card_zmod]
    simp only
    nlinarith
  · calc ((Finset.range 3 ×ˢ R).image fun t => N * (t.1 + t.2)).card
        ≤ (Finset.range 3 ×ˢ R).card := Finset.card_image_le
      _ = 3 * R.card := by simp
      _ ≤ 3 ^ (k + 1) := by rw [pow_succ]; nlinarith
  · intro x y c
    obtain ⟨κ, hκ, hk⟩ := zmod_carry N x.1 y.1 c.1
    obtain ⟨r, hr, hrr⟩ := hcarry x.2 y.2 c.2
    refine ⟨N * (κ + r), Finset.mem_image.2 ⟨(κ, r), Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), hr⟩, rfl⟩, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith [hk, hrr]

/-- Hitting sets for a layer with an approximate integer embedding. -/
theorem layer_of_emb {Q : Type*} [AddCommGroup Q] [Finite Q] (k : ℕ) (hE : Emb Q k)
    (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : Nat.card Q ≤ p ^ d) (κ : ℕ)
    (hκ : 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * (3 ^ k * 8 ^ d) * p ^ d
      ≤ Nat.card Q * 2 ^ κ) :
    ∃ T : ℕ → Finset Q,
      (∀ e (U V : Finset Q), 2 ^ e ≤ U.card → 2 ^ e ≤ V.card → ∀ z : Q,
        ∃ u ∈ U, ∃ v ∈ V, u + v + z ∈ T e) ∧
      ∀ e, (T e).card * 2 ^ e ≤ Nat.card Q * 2 ^ κ := by
  classical
  obtain ⟨ψ, hinj, hlt, R, hR, hcarry⟩ := hE
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpne : NeZero p := ⟨by omega⟩
  set B : Finset (Fin d → ZMod p) := (univ : Finset (Fin d → Bool)).image
    (fun f i => if f i then (1 : ZMod p) else 0) with hB
  have hBcard : B.card ≤ 2 ^ d := by
    refine Finset.card_image_le.trans ?_
    simp
  set W : Finset (Fin d → ZMod p) := (R ×ˢ B ×ˢ B ×ˢ B).image
    (fun t => t.2.1 + t.2.2.1 - t.2.2.2 - digitMap p d t.1) with hW
  have hWcard : W.card ≤ 3 ^ k * 8 ^ d := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product]
    calc R.card * (B.card * (B.card * B.card)) ≤ 3 ^ k * (2 ^ d * (2 ^ d * 2 ^ d)) := by
          gcongr
      _ = 3 ^ k * 8 ^ d := by rw [← pow_add, ← pow_add]; rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
  have hcv : ∀ a b : ℕ, carryVec p d a b ∈ B := by
    intro a b
    rw [hB, Finset.mem_image]
    refine ⟨fun i => decide (p ^ i.val ≤ a % p ^ i.val + b % p ^ i.val), mem_univ _, ?_⟩
    funext i
    simp [carryVec]
  have hinjF : Function.Injective (fun x => digitMap p d (ψ x)) := by
    intro x y h
    exact hinj (digitMap_inj p d hp2 _ _ (lt_of_lt_of_le (hlt x) hd) (lt_of_lt_of_le (hlt y) hd) h)
  refine layer_T p d (fun x => digitMap p d (ψ x)) hinjF W ?_ κ ?_
  · intro x y c
    obtain ⟨r, hr, hrr⟩ := hcarry x y c
    have e1 := digitMap_add p d (ψ (x + y + c)) r
    rw [hrr] at e1
    have e2 := digitMap_add p d (ψ x + ψ y) (ψ c)
    have e3 := digitMap_add p d (ψ x) (ψ y)
    rw [e3] at e2
    rw [e2] at e1
    rw [hW, Finset.mem_image]
    refine ⟨(r, carryVec p d (ψ x) (ψ y), carryVec p d (ψ x + ψ y) (ψ c),
      carryVec p d (ψ (x + y + c)) r), ?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hr, hcv _ _, hcv _ _, hcv _ _⟩
    · simp only
      have : digitMap p d (ψ (x + y + c)) = digitMap p d (ψ x) + digitMap p d (ψ y) +
          carryVec p d (ψ x) (ψ y) + digitMap p d (ψ c) + carryVec p d (ψ x + ψ y) (ψ c)
          - digitMap p d r - carryVec p d (ψ (x + y + c)) r := by
        have := e1
        rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
        rw [this]; abel
      rw [this]; abel
  · calc _ ≤ 1024 * (d + 1) ^ 3 * p ^ 3 * 2 ^ seedBits p d * (3 ^ k * 8 ^ d) * p ^ d := by
          gcongr
      _ ≤ _ := hκ

end RandomCayleyIndependence.ForbiddenSums
