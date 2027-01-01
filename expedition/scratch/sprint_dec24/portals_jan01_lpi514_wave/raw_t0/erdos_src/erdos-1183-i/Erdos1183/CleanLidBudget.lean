import Erdos1183.CleanLidBipart

/-!
A finite horizon of protected supermask exposures. All edits
between two cutoffs are covered by the charged damage set.
The condition transfers through changes outside the queried sites.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {I : Finset ℕ} {R T : Record} {r : Ray} {b : ℝ}
    {J L t u n : ℕ}

def Erosion (R : Record) (P : World) (r : Ray) (I : Finset ℕ) (L t : ℕ) (b : ℝ) :=
  ∀ n, L ≤ first P.B n → first P.B n < t →
    ((damage R (first P.B n) r I).card:ℝ) ≤ 2*Remote.quota b n

theorem damage_congr (h : ∀ j ∈ I, R.super J (r.point j) = T.super J (r.point j)) :
    damage R J r I = damage T J r I :=
  filter_congr fun j hj => iff_of_eq (congrArg (· = true) (h j hj))

namespace Erosion

theorem empty (ht : t ≤ L) : Erosion R P r I L t b := by
  intro n hl hu
  exact False.elim (hu.not_ge (ht.trans hl))

variable (h : Erosion R P r I L t b)
include h

theorem restrict (hj : J ≤ t) (hu : L ≤ u) : Erosion R P r I u J b :=
  fun n hl ht => h n (hu.trans hl) (ht.trans_le hj)

theorem transfer (he : ∀ n, L ≤ first P.B n → first P.B n < t → ∀ j ∈ I,
    T.super (first P.B n) (r.point j) = R.super (first P.B n) (r.point j)) :
    Erosion T P r I L t b := by
  intro n hl ht
  rw [damage_congr (he n hl ht)]
  exact h n hl ht

theorem step (ht : first P.B n = t)
    (he : ∀ p, L ≤ first P.B p → first P.B p < t → ∀ j ∈ I,
      T.super (first P.B p) (r.point j) = R.super (first P.B p) (r.point j))
    (hs : L ≤ t → ((damage T t r I).card:ℝ) ≤ 2*Remote.quota b n) :
    Erosion T P r I L (nextEpoch t) b := by
  subst t
  intro p hl hu
  have hp : p ≤ n := Nat.le_of_lt_succ ((first_strict P.B).lt_iff_lt.mp
    (show first P.B p < first P.B (n+1) from hu))
  rcases hp.eq_or_lt with rfl|hp
  · exact hs hl
  exact h.transfer he _ hl ((first_strict P.B) hp)

def epochs (P : World) (L t : ℕ) :=
  (range t).filter (fun n => L ≤ first P.B n ∧ first P.B n < t)

def lost (R : Record) (P : World) (r : Ray) (I : Finset ℕ) (L t : ℕ) :=
  (epochs P L t).biUnion fun n => damage R (first P.B n) r I

theorem total (hb : 0 ≤ b) : ((lost R P r I L t).card:ℝ) ≤ b/32 := by
  have hp (n : ℕ) (hn : n ∈ epochs P L t) :
      ((damage R (first P.B n) r I).card:ℝ) ≤ Remote.quota (2*b) n := by
    obtain ⟨hl,ht⟩ := (mem_filter.mp hn).2
    rw [Remote.quota,mul_div_assoc]
    exact h _ hl ht
  have hh := sum_le_sum hp
  have hg : ((lost R P r I L t).card:ℝ) ≤
      ∑ n ∈ epochs P L t, ((damage R (first P.B n) r I).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s := epochs P L t)
      (t := fun n => damage R (first P.B n) r I))
  exact hg.trans (hh.trans ((Remote.quota_sum (by positivity : 0 ≤ 2*b) _).trans_eq (by ring)))

omit h in
theorem quiet (hj : epoch P.B L = L) {j : ℕ} (hi : j ∈ I)
    (he : j ∉ lost R P r I L t) (g : ℕ) :
    R.shift P g t (r.point j) = R.shift P g L (r.point j) ∨ t < L := by
  rcases le_or_gt L t with hl|hl
  · left
    have hp : P.B < L := hj ▸ epoch_gt P.B L
    have hv (u : ℕ) (hu : u ∈ Ico L t) : R.edit P u (r.point j) = false := by
      obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
      have hlo : L ≤ epoch P.B u := hj ▸ epoch_mono P.B hu₁
      have hhi := (epoch_le (hp.trans_le hu₁)).trans_lt hu₂
      have hn : indexAt P.B u ∈ epochs P L t := mem_filter.mpr
        ⟨mem_range.mpr (((first_strict P.B).id_le _).trans_lt hhi),hlo,hhi⟩
      apply Bool.eq_false_iff.mpr
      intro hm
      exact he (mem_biUnion.mpr ⟨_,hn,mem_filter.mpr ⟨hi,R.mask_super hm⟩⟩)
    have hz : blend (Ico L t) (fun u => R.edit P u (r.point j)) = false := by
      rw [blend_congr (g := fun _ => false) hv]
      simp [blend]
    rw [Record.shift,Record.shift,blend_split hp hl,hz,Bool.xor_false]
  exact Or.inr hl

theorem unchanged (hj : epoch P.B L = L) (hl : L ≤ t) (hb : 0 ≤ b) (g : ℕ) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ b/32 ∧ ∀ j ∈ I, j ∉ E →
      R.shift P g t (r.point j) = R.shift P g L (r.point j) :=
  ⟨_,h.total hb,fun _ hi he => (quiet hj hi he g).resolve_right hl.not_gt⟩

end Erosion
end
end Erdos1183.World.Lid
