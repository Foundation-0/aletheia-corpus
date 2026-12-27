import Base
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

/-! ## 6. Metatheorem C: the abstract interpreter is sound

The checker computes with rationals. Its verdict is read in an arbitrary ordered field `K`, so the
concrete states may be real. `inj` is the canonical copy of the rationals in `K`. -/

section Embedding
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

attribute [local instance] Semiring.natCast Ring.intCast

/-- The rational `q` as an element of `K`. -/
def inj (q : Rat) : K := (q.num : K) / (q.den : K)

theorem den_pos (d : Nat) (h : d ≠ 0) : 0 < (d : K) := OrderedRing.pos_natCast_of_pos d (by omega)

theorem inj_mkRat (n : Int) (d : Nat) (h : d ≠ 0) : inj (mkRat n d) = (n : K) / (d : K) := by
  have e : (mkRat n d).num * (d : Int) = n * ((mkRat n d).den : Int) :=
    (Rat.mkRat_eq_iff (mkRat n d).den_nz h).1 (Rat.mkRat_self _)
  have e' : ((mkRat n d).num : K) * (d : K) = (n : K) * ((mkRat n d).den : K) := by
    have := congrArg (fun z : Int => (z : K)) e
    simpa only [Ring.intCast_mul, Ring.intCast_natCast] using this
  have a := den_pos (K := K) d h
  have b := den_pos (K := K) _ (mkRat n d).den_nz
  show ((mkRat n d).num : K) / ((mkRat n d).den : K) = _
  grind

theorem inj_add (a b : Rat) : inj (K := K) (a + b) = inj a + inj b := by
  have p := den_pos (K := K) _ a.den_nz
  have q := den_pos (K := K) _ b.den_nz
  rw [Rat.add_def', inj_mkRat _ _ (Nat.mul_ne_zero a.den_nz b.den_nz)]
  simp only [inj, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_mul]
  grind

theorem inj_mul (a b : Rat) : inj (K := K) (a * b) = inj a * inj b := by
  have p := den_pos (K := K) _ a.den_nz
  have q := den_pos (K := K) _ b.den_nz
  rw [Rat.mul_def', inj_mkRat _ _ (Nat.mul_ne_zero a.den_nz b.den_nz)]
  simp only [inj, Ring.intCast_mul, Semiring.natCast_mul]
  grind

theorem inj_natCast (n : Nat) : inj (K := K) (n : Rat) = (n : K) := by
  show ((n : Int) : K) / ((1 : Nat) : K) = n
  rw [Ring.intCast_natCast, Semiring.natCast_one]; grind

theorem inj_zero : inj (K := K) 0 = 0 := (inj_natCast 0).trans Semiring.natCast_zero
theorem inj_one : inj (K := K) 1 = 1 := (inj_natCast 1).trans Semiring.natCast_one

theorem inj_neg (a : Rat) : inj (K := K) (-a) = -inj a := by
  have h := inj_add (K := K) (-a) a
  rw [Rat.neg_add_cancel, inj_zero] at h; grind

theorem inj_sub (a b : Rat) : inj (K := K) (a - b) = inj a - inj b := by
  rw [Rat.sub_eq_add_neg, inj_add, inj_neg]; grind

theorem inj_le {a b : Rat} : inj (K := K) a ≤ inj b ↔ a ≤ b := by
  have key : ∀ c : Rat, 0 ≤ c → 0 ≤ inj (K := K) c := fun c hc => by
    have p := den_pos (K := K) _ c.den_nz
    have n := OrderedRing.nonneg_intCast_of_nonneg (R := K) _ (Rat.num_nonneg.2 hc)
    refine nonneg_of_mul_nonneg p ?_
    show 0 ≤ (c.den : K) * ((c.num : K) / (c.den : K))
    grind
  constructor
  · intro h
    rcases Std.le_total (a := a) (b := b) with k | k
    · exact k
    · -- equal images force equal rationals
      have h1 := key (a - b) (by grind)
      rw [inj_sub] at h1
      have h2 : inj (K := K) (a - b) = 0 := by rw [inj_sub]; grind
      have p := den_pos (K := K) _ (a - b).den_nz
      have h3 : ((a - b).num : K) = 0 := by
        have : ((a - b).num : K) / ((a - b).den : K) = 0 := h2
        grind
      have h4 : (a - b).num = 0 := by
        have u := OrderedRing.le_of_intCast_le_intCast (R := K) (a - b).num 0 (by
          rw [h3, Ring.intCast_zero]; exact Std.le_refl _)
        have v := OrderedRing.le_of_intCast_le_intCast (R := K) 0 (a - b).num (by
          rw [h3, Ring.intCast_zero]; exact Std.le_refl _)
        omega
      have := Rat.num_eq_zero.1 h4
      grind
  · intro h
    have := key (b - a) (by grind)
    rw [inj_sub] at this; grind

theorem inj_lt {a b : Rat} : inj (K := K) a < inj b ↔ a < b := by
  have := inj_le (K := K) (a := b) (b := a)
  constructor
  · intro h; refine Classical.byContradiction fun k => ?_
    have := this.2 (by grind); grind
  · intro h; refine Classical.byContradiction fun k => ?_
    have := this.1 (by grind); grind

theorem inj_inj {a b : Rat} (h : inj (K := K) a = inj b) : a = b := by
  have p := (inj_le (K := K) (a := a) (b := b)).1 (by rw [h]; exact Std.le_refl _)
  have q := (inj_le (K := K) (a := b) (b := a)).1 (by rw [h]; exact Std.le_refl _)
  grind

theorem inj_div (a b : Rat) : inj (K := K) (a / b) = inj a / inj b := by
  by_cases h : b = 0
  · subst h
    have : a / 0 = 0 := Field.div_zero
    rw [this, inj_zero, Field.div_zero]
  · have k : inj (K := K) b ≠ 0 := fun q => h (inj_inj (q.trans inj_zero.symm))
    have e : a / b * b = a := Rat.div_mul_cancel h
    have := congrArg (inj (K := K)) e
    rw [inj_mul] at this; grind
end Embedding
end UniversalCertUnification
