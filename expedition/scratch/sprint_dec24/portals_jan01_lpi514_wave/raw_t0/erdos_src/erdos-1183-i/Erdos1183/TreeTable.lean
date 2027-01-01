import Erdos1183.TreeCompass
import Erdos1183.TreeDisplacement
import Erdos1183.TreeAngularPanel

/-! Use one motion per ordered pair of projected weights. Neither the
time within a segment nor the later stopping node needs to be named. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Row Slot Erdos1183.Tree.Angle
open scoped Classical BigOperators
noncomputable section

variable {M : ℤ} {V : Channel M} {Y H A p q j : ℕ} {z z' : Motion}

def error (V : Channel M) (A : ℕ) : ℤ := ((A:ℤ)+1)*Threshold.cutoff V

def fixes (V : Channel M) (A p q : ℕ) (z : Motion) :=
  ∃ a, Alias V a ∧ |a.offset-((q:ℤ)-p)| ≤ error V A ∧ motion V a = z

theorem fixes.unique (h : fixes V A p q z) (h' : fixes V A p q z') (f : Focus V Y H A) :
    z = z' := by
  obtain ⟨a,ha,hu,rfl⟩ := h
  obtain ⟨a',ha',hu',rfl⟩ := h'
  apply ha.same ha'
  refine lt_of_le_of_lt ?_ f.unique
  rw [abs_le] at hu hu'
  unfold error at hu hu'
  apply add_le_add _ le_rfl
  rw [abs_le]
  omega

theorem fixes.mem (h : fixes V A p q z) (f : Focus V Y H A) : z ∈ one (fixes V A p q) := by
  have he : ∃ z, fixes V A p q z := ⟨z,h⟩
  rw [one,dite_eq_left he,mem_singleton]
  exact h.unique he.choose_spec f

structure Table (V : Channel M) (Y H A : ℕ) where
  focus : Focus V Y H A
  names : ℕ → Finset ℕ
  aux : ℕ → Finset (ℤ × ℤ)
  coeff : ∀ j, ∀ a ∈ aux j, a.1 ≠ 0 ∧ |a.1| ≤ H

namespace Table
variable (T : Table V Y H A) {a : ℤ × ℤ}

def choices (j : ℕ) :=
  (T.names j ×ˢ T.names j).biUnion fun u => one (fixes V A u.1 u.2)

def keys (j : ℕ) :=
  (T.choices j ×ˢ T.aux j).image fun u => u.1.test V.D 0 u.2.1 u.2.2

theorem count (j : ℕ) :
    (T.keys j).card ≤ (T.names j).card^2*(T.aux j).card := by
  refine card_image_le.trans ?_
  rw [card_product]
  apply Nat.mul_le_mul_right
  have hh := Tree.union_cost (T.names j ×ˢ T.names j)
    (fun u => one (fixes V A u.1 u.2)) (fun _ _ => one_card _)
  simpa only [choices,card_product,Nat.mul_one,pow_two] using hh

theorem valid_of (hz : z ∈ T.choices j) :
    z.Valid V.D (Threshold.cutoff V) (radix V.p) V.B := by
  obtain ⟨_,_,hz⟩ := mem_biUnion.mp hz
  obtain ⟨_,ha,_,rfl⟩ := one_true hz
  exact T.focus.valid ha

theorem good (j : ℕ) (k : Key) (hk : k ∈ T.keys j) :
    k.Good (period V) (8*width V Y H) (12*width V Y H) (Threshold.cutoff V) V.D := by
  obtain ⟨⟨z,a⟩,hz,rfl⟩ := mem_image.mp hk
  obtain ⟨hh,ha⟩ := mem_product.mp hz
  obtain ⟨hb,hc⟩ := T.coeff _ _ ha
  exact (T.valid_of hh).good hb hc (mul_nonneg (by decide) Focus.nonneg)
    T.focus.pad T.focus.narrow _ _

def lists : ListTests (Threshold.cutoff V) V.D where
  P := period V
  E := 8*width V Y H
  W := 12*width V Y H
  names := T.names
  keys := fun j _ => T.keys j
  pos := mul_pos (by exact_mod_cast V.pos) (by exact_mod_cast radix_pos V.control.prime)
  room := Threshold.lower V
  good := fun j _ => T.good j

def tests := T.lists.tests

theorem tight {x : ℕ} (hp : p ∈ T.names j) (hq : q ∈ T.names j)
    (hz : fixes V A p q z) (ha : a ∈ T.aux j)
    (hk : (z.test V.D 0 a.1 a.2).Fits (period V) (8*width V Y H) x) (u : ℕ) :
    T.tests.tight j u x := by
  have hm : z ∈ T.choices j :=
    mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,hz.mem T.focus⟩
  exact ⟨_,mem_image.mpr ⟨(z,a),mem_product.mpr ⟨hm,ha⟩,rfl⟩,hk⟩



theorem sparse {S : Axis} {N Z : ℕ}
    (hp : 0 < Z) (hn : ∀ j < S.count, (T.names j).card ≤ N)
    (hb : ∀ j < S.count, (144:ℤ)*Z*N^2*(T.aux j).card*H*Y*V.B ≤ radix V.p) :
    T.tests.Sparse S N (1/Z) := by
  refine T.lists.sparse (by positivity) (fun j hj => Nat.cast_le.mpr (hn _ hj)) ?_
  intro j hj _ _
  rw [one_div,le_inv_mul_iff₀ (Nat.cast_pos.mpr hp)]
  have h₁ : (T.keys j).card ≤ N^2*(T.aux j).card :=
    (T.count j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn _ hj) _))
  have h₂ : (Z:ℤ)*(12*(T.keys j).card*(12*width V Y H)) ≤ period V := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h₁) (show (0:ℤ) ≤ 12 by decide))
      (mul_nonneg (by decide) Focus.nonneg)) (Int.natCast_nonneg Z)).trans ?_
    unfold period width
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (hb j hj) (Int.natCast_nonneg V.D)]
  change (Z:ℝ)*(12*(T.keys j).card*((12*width V Y H:ℤ):ℝ)) ≤ (period V:ℝ)
  exact_mod_cast h₂

end Table
end
end Erdos1183.Tree.Remote


