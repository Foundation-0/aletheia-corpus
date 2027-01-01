import Conjectures.QuadraticTriplicateRadicalTest.Witness
import Conjectures.QuadraticTriplicateRadicalTest.GF64

/-!
# The radical test for quadratic triplicate functions

Root of the formalization of `results/quadratic-triplicate-functions/RADICALS.md` and of the
pair density bound of `results/quadratic-triplicate-functions/README.md`, extending
`Conjectures.QuadraticTriplicate`.

* `QuadraticTriplicateRadicalTest.stability`: the stability lemma for degree-two maps.
* `RadTest.cond4_imp_cond2` and `RadTest.radical_test_tfae`: the four-way equivalence
  for `m ≥ 3`; `RadTest.quarter_of_not_cond2`: without the symmetry every nonzero input has
  `4 E_x ≥ Q`.
* `RadTest.fail_iff`: the pair test (1); `RadTest.card_Wit`: `Q` witnesses per failing
  pair; `RadTest.specSum_eq` and `RadTest.specSum_zero_or`: the spectral identity and
  the alternative zero or at least `Q^2 (Q - 1) / 2`.
* `RadTest.pair_density`: the pair density bound.
* `cube64_triplicate`, `cube64_cond4`, `cube64_many_nbrs`: an instance with `m = 3`.
-/

/-! ### Definition 6 of the source and the written range of the spectral identity -/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- `{p, q, r}` is a triple of the partition: a fibre of `F` over a nonzero value. -/
def IsTriple (F : V → W) (p q r : V) : Prop :=
  (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0) ∧ (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧ F p = F q ∧ F p = F r

/-- Definition 6 of Budaghyan, Ivkovic and Kaleyski, word for word, for the triples
`{a, b, c}` and `{x, y, z}`. -/
def Def6 (F : V → W) (a b c x y z : V) : Prop :=
  (IsTriple F (a + x) (b + y) (c + z) ∨ IsTriple F (a + x) (b + z) (c + y)) ∧
  (IsTriple F (a + y) (b + z) (c + x) ∨ IsTriple F (a + y) (b + x) (c + z)) ∧
  (IsTriple F (a + z) (b + y) (c + x) ∨ IsTriple F (a + z) (b + x) (c + y))

lemma IsTriple.isFibre {F : V → W} {p q r : V} (h : IsTriple F p q r) :
    IsFibre F ![p, q, r] := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; simp_all)
  · intro i; fin_cases i <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [← h7, ← h8]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- Two triples with a common point agree. -/
lemma triple_mem {p q r s t : V} (h : IsTriple F p q r) (hs : F s = F t)
    (ht : t = p ∨ t = q ∨ t = r) : s = p ∨ s = q ∨ s = r := by
  have e : F s = F p := by
    obtain ⟨-, -, h7, h8⟩ := h
    rcases ht with rfl | rfl | rfl
    · exact hs
    · exact hs.trans h7.symm
    · exact hs.trans h8.symm
  obtain ⟨i, hi⟩ := hF.exists_of_isFibre h.isFibre (y := s) e
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-- Two triples with one point in common cannot differ in another point. -/
lemma no_mix {p q r p' q' : V} (h : IsTriple F p q r) (h' : IsTriple F p' q' r)
    (h1 : p' ≠ p) (h2 : p' ≠ q) : False := by
  have e : F p' = F r := h'.2.2.2
  rcases triple_mem hF h e (Or.inr (Or.inr rfl)) with h3 | h3 | h3
  · exact h1 h3
  · exact h2 h3
  · exact h'.2.1.2.1 h3

/-- The matchings of `FibresCompat` are exactly Definition 6 of the source. -/
theorem def6_iff_fibresCompat {a b c x y z : V} (h1 : IsTriple F a b c)
    (h2 : IsTriple F x y z) :
    Def6 F a b c x y z ↔ FibresCompat F {a, b, c} {x, y, z} := by
  constructor
  · rintro ⟨c1, c2, c3⟩
    have hu := h1.isFibre
    have hxyz := h2.isFibre
    have hxzy : IsTriple F x z y :=
      ⟨⟨h2.1.1, h2.1.2.2, h2.1.2.1⟩, ⟨h2.2.1.2.1, h2.2.1.1, h2.2.1.2.2.symm⟩, h2.2.2.2, h2.2.2.1⟩
    obtain ⟨-, ⟨hab, hac, hbc⟩, -⟩ := h1
    obtain ⟨-, ⟨hxy, hxz, hyz⟩, -⟩ := h2
    have rot : ∀ {p q r : V}, IsTriple F p q r → IsTriple F q r p := fun h =>
      ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, ⟨h.2.1.2.2, h.2.1.1.symm, h.2.1.2.1.symm⟩,
        h.2.2.1.symm.trans h.2.2.2, h.2.2.1.symm⟩
    have key : (IsTriple F (a + x) (b + y) (c + z) ∧ IsTriple F (a + y) (b + z) (c + x) ∧
          IsTriple F (a + z) (b + x) (c + y)) ∨
        (IsTriple F (a + x) (b + z) (c + y) ∧ IsTriple F (a + z) (b + y) (c + x) ∧
          IsTriple F (a + y) (b + x) (c + z)) := by
      have l : ∀ {s t : V}, s ≠ t → ∀ u : V, u + s ≠ u + t := fun h u e => h (add_left_cancel e)
      have r : ∀ {s t : V}, s ≠ t → ∀ u : V, s + u ≠ t + u := fun h u e => h (add_right_cancel e)
      rcases c1 with e1 | o1 <;> rcases c2 with e2 | o2 <;> rcases c3 with o3 | e3
      · exact (no_mix hF e2 o3 (l hyz.symm a) (fun e => hab (add_right_cancel e))).elim
      · exact Or.inl ⟨e1, e2, e3⟩
      · exact (no_mix hF e1 o2 (l hxy.symm a) (r hab y)).elim
      · exact (no_mix hF e1 o2 (l hxy.symm a) (r hab y)).elim
      · exact (no_mix hF e2 o3 (l hyz.symm a) (r hab z)).elim
      · exact (no_mix hF o1 e3 (l hxz.symm a) (r hab z)).elim
      · exact Or.inr ⟨o1, o3, o2⟩
      · exact (no_mix hF o1 e3 (l hxz.symm a) (r hab z)).elim
    have hA : ∀ p q r w : V, w ∈ ({p, q, r} : Finset V) ↔ ∃ i : ZMod 3, w = ![p, q, r] i := by
      intro p q r w
      rw [show (∃ i : ZMod 3, w = ![p, q, r] i) ↔ ∃ i : Fin 3, w = ![p, q, r] i from Iff.rfl,
        Fin.exists_fin_succ, Fin.exists_fin_two]
      simp
    have tr : ∀ {p q r : V} (f : ZMod 3 → V), IsTriple F p q r → f 0 = p → f 1 = q → f 2 = r →
        Function.Injective f ∧ (∀ i, f i ≠ 0) ∧ ∀ i k, F (f i) = F (f k) := by
      intro p q r f h h0 h1 h2
      have : f = ![p, q, r] := by
        funext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
      rw [this]; exact h.isFibre
    rcases key with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
    · refine ⟨_, _, hu, hxyz, fun j => ?_, hA a b c, hA x y z⟩
      fin_cases j
      · exact tr _ k0 rfl rfl rfl
      · exact tr _ k1 rfl rfl rfl
      · exact tr _ k2 rfl rfl rfl
    · refine ⟨_, _, hu, hxzy.isFibre, fun j => ?_, hA a b c, fun w => ?_⟩
      · fin_cases j
        · exact tr _ k0 rfl rfl rfl
        · exact tr _ k1 rfl rfl rfl
        · exact tr _ k2 rfl rfl rfl
      · rw [← hA x z y, show ({x, y, z} : Finset V) = {x, z, y} by
          ext; simp only [mem_insert, mem_singleton]; tauto]
  · rintro ⟨u, v, -, -, hc, hA, hB⟩
    obtain ⟨-, ⟨hab, hac, hbc⟩, -⟩ := h1
    obtain ⟨-, ⟨hxy, hxz, hyz⟩, -⟩ := h2
    obtain ⟨i0, rfl⟩ := (hA a).1 (by simp)
    obtain ⟨i1, rfl⟩ := (hA b).1 (by simp)
    obtain ⟨i2, rfl⟩ := (hA c).1 (by simp)
    obtain ⟨j0, rfl⟩ := (hB x).1 (by simp)
    obtain ⟨j1, rfl⟩ := (hB y).1 (by simp)
    obtain ⟨j2, rfl⟩ := (hB z).1 (by simp)
    have n1 : i0 ≠ i1 := fun h => hab (congrArg u h)
    have n2 : i0 ≠ i2 := fun h => hac (congrArg u h)
    have n3 : i1 ≠ i2 := fun h => hbc (congrArg u h)
    have n4 : j0 ≠ j1 := fun h => hxy (congrArg v h)
    have n5 : j0 ≠ j2 := fun h => hxz (congrArg v h)
    have n6 : j1 ≠ j2 := fun h => hyz (congrArg v h)
    have tr : ∀ k0 k1 k2 : ZMod 3, k0 - i0 = k1 - i1 ∧ k0 - i0 = k2 - i2 →
        IsTriple F (u i0 + v k0) (u i1 + v k1) (u i2 + v k2) := by
      rintro k0 k1 k2 ⟨e1, e2⟩
      obtain ⟨hinj, hne, heq⟩ := hc (k0 - i0)
      have f0 : k0 = i0 + (k0 - i0) := by abel
      have f1 : k1 = i1 + (k0 - i0) := by rw [e1]; abel
      have f2 : k2 = i2 + (k0 - i0) := by rw [e2]; abel
      rw [f1, f2]
      nth_rewrite 1 4 7 [f0]
      exact ⟨⟨hne i0, hne i1, hne i2⟩,
        ⟨hinj.ne n1, hinj.ne n2, hinj.ne n3⟩, heq i0 i1, heq i0 i2⟩
    have comb : ∀ i0 i1 i2 j0 j1 j2 : ZMod 3, i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 → j0 ≠ j1 → j0 ≠ j2 →
        j1 ≠ j2 →
        (j0 - i0 = j1 - i1 ∧ j0 - i0 = j2 - i2) ∨ (j0 - i0 = j2 - i1 ∧ j0 - i0 = j1 - i2) := by
      decide +kernel
    have c1 := comb i0 i1 i2 j0 j1 j2 n1 n2 n3 n4 n5 n6
    have c2 := comb i0 i1 i2 j1 j2 j0 n1 n2 n3 n6 n4.symm n5.symm
    have c3 := comb i0 i1 i2 j2 j1 j0 n1 n2 n3 n6.symm n5.symm n4.symm
    exact ⟨c1.imp (tr _ _ _) (tr _ _ _), c2.imp (tr _ _ _) (tr _ _ _),
      c3.imp (tr _ _ _) (tr _ _ _)⟩

/-- No pair with a zero entry fails, so `E_0 = 0`. -/
lemma Ex_zero : Ex F 0 = 0 := by
  classical
  unfold Ex
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun y _ => not_fail_zero_left hF y

/-- The spectral identity with the written range `x ≠ 0`. -/
theorem specSum_eq_sum_erase : specSum F = 2 * 4 ^ m * ∑ x ∈ univ.erase 0, Ex F x := by
  rw [specSum_eq hF, ← sum_erase_add _ _ (mem_univ (0 : V)), Ex_zero hF, add_zero]

end RadTest

end QuadraticTriplicateRadicalTest
