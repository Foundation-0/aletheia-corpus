import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Forbidden sums: a code with small pairwise agreement

A random family of linear forms over `F_p` has small agreement on every nonzero difference.
This is the code used by the extractor of `FORBIDDEN-SUMS.md`, Section 1.
-/
open Finset

namespace RandomCayleyIndependence.ForbiddenSums

/-- Kernel of a surjective additive homomorphism between finite groups. -/
lemma card_ker_mul_card {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) :
    (univ.filter fun a => f a = 0).card * Fintype.card B = Fintype.card A := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective hf
  simp only [Nat.card_eq_fintype_card] at h
  rw [← h]
  congr 1
  rw [← Fintype.card_subtype]
  simp [AddMonoidHom.mem_ker]


/-- A nonzero linear form has `p ^ (d - 1)` zeros. -/
lemma card_zeros (p : ℕ) [Fact p.Prime] (d : ℕ) (m : Fin d → ZMod p) (hm : m ≠ 0) :
    (univ.filter fun a : Fin d → ZMod p => a ⬝ᵥ m = 0).card * p = p ^ d := by
  classical
  let f : (Fin d → ZMod p) →+ ZMod p :=
    { toFun := fun a => a ⬝ᵥ m, map_zero' := by simp, map_add' := fun a b => add_dotProduct a b m }
  have hs : Function.Surjective f := by
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h
      exact hm (funext fun j => by by_contra hj; exact h ⟨j, hj⟩)
    intro t
    refine ⟨Pi.single j (t / m j), ?_⟩
    show Pi.single j (t / m j) ⬝ᵥ m = t
    rw [single_dotProduct]
    field_simp
  have := card_ker_mul_card f hs
  rw [ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact this

lemma sum_exp_count (p d : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Fin d → ZMod p) (hm : m ≠ 0) (lam : ℝ) :
    ∑ ω : ι → (Fin d → ZMod p),
      Real.exp (lam * ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ))
      = ((p : ℝ) ^ d) ^ Fintype.card ι * (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ ω : ι → (Fin d → ZMod p),
      Real.exp (lam * ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ))
        = ∏ u, Real.exp (lam * (if ω u ⬝ᵥ m = 0 then 1 else 0)) := by
    intro ω
    rw [← Real.exp_sum, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset (Fin d → ZMod p)))
    (fun _ a => Real.exp (lam * (if a ⬝ᵥ m = 0 then 1 else 0)))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∑ a : Fin d → ZMod p, Real.exp (lam * (if a ⬝ᵥ m = 0 then 1 else 0))
      = (p : ℝ) ^ d * (1 + (Real.exp lam - 1) / p) := by
    have hz := card_zeros p d m hm
    have e : ∀ a : Fin d → ZMod p, Real.exp (lam * (if a ⬝ᵥ m = 0 then 1 else 0))
        = 1 + (Real.exp lam - 1) * (if a ⬝ᵥ m = 0 then 1 else 0) := by
      intro a
      split_ifs <;> simp
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hz' : ((univ.filter fun a : Fin d → ZMod p => a ⬝ᵥ m = 0).card : ℝ) = (p : ℝ) ^ d / p := by
      rw [eq_div_iff hp.ne']
      exact_mod_cast hz
    rw [hz']
    push_cast
    field_simp
  rw [Finset.prod_const, Finset.card_univ, h3, mul_pow]


lemma bad_count_le (p d : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Fin d → ZMod p) (hm : m ≠ 0) (η : ℝ) (hη : 0 < η) (hηp : η * p ≤ 2) :
    ((univ.filter fun ω : ι → (Fin d → ZMod p) =>
        (1 / (p : ℝ) + η) * Fintype.card ι
          < ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ)).card : ℝ)
      ≤ ((p : ℝ) ^ d) ^ Fintype.card ι * Real.exp (-(Fintype.card ι * p * η ^ 2 / 4)) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hN
  set lam : ℝ := p * η / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; linarith
  set X : (ι → (Fin d → ZMod p)) → ℝ := fun ω =>
    ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ) with hX
  set τ : ℝ := (1 / (p : ℝ) + η) * N with hτ
  have step1 : ((univ.filter fun ω : ι → (Fin d → ZMod p) => τ < X ω).card : ℝ)
      ≤ ∑ ω : ι → (Fin d → ZMod p), Real.exp (lam * (X ω - τ)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h
    · simp only [Nat.cast_one]
      have : 0 ≤ lam * (X ω - τ) := mul_nonneg hlam0.le (by linarith)
      calc (1 : ℝ) = Real.exp 0 := by simp
        _ ≤ _ := Real.exp_le_exp.2 this
    · simp only [Nat.cast_zero]; exact (Real.exp_pos _).le
  have step2 : ∑ ω : ι → (Fin d → ZMod p), Real.exp (lam * (X ω - τ))
      = Real.exp (-(lam * τ)) * (((p : ℝ) ^ d) ^ Fintype.card ι
          * (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι) := by
    rw [← sum_exp_count p d m hm lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Real.exp_add]
    congr 1
    rw [hX]; ring
  have hE : Real.exp lam - 1 ≤ lam + lam ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := lam) (by rw [abs_of_pos hlam0]; exact hlam1)
    have := (abs_le.1 this).2
    linarith
  have step3 : (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι
      ≤ Real.exp (N * (lam + lam ^ 2) / p) := by
    have h1 : 1 + (Real.exp lam - 1) / p ≤ Real.exp ((lam + lam ^ 2) / p) := by
      refine (Real.add_one_le_exp _).trans' ?_
      have : (Real.exp lam - 1) / p ≤ (lam + lam ^ 2) / p := by gcongr
      linarith
    have h0 : 0 ≤ 1 + (Real.exp lam - 1) / p := by
      have : 0 ≤ Real.exp lam - 1 := by
        have := Real.add_one_le_exp lam; linarith
      positivity
    calc (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι
        ≤ (Real.exp ((lam + lam ^ 2) / p)) ^ Fintype.card ι := pow_le_pow_left₀ h0 h1 _
      _ = Real.exp (N * (lam + lam ^ 2) / p) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hN]; ring
  have step4 : Real.exp (-(lam * τ)) * (((p : ℝ) ^ d) ^ Fintype.card ι
          * (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι)
      ≤ ((p : ℝ) ^ d) ^ Fintype.card ι * Real.exp (-(N * p * η ^ 2 / 4)) := by
    have hpd : 0 ≤ ((p : ℝ) ^ d) ^ Fintype.card ι := by positivity
    calc Real.exp (-(lam * τ)) * (((p : ℝ) ^ d) ^ Fintype.card ι
          * (1 + (Real.exp lam - 1) / p) ^ Fintype.card ι)
        ≤ Real.exp (-(lam * τ)) * (((p : ℝ) ^ d) ^ Fintype.card ι
          * Real.exp (N * (lam + lam ^ 2) / p)) := by gcongr
      _ = ((p : ℝ) ^ d) ^ Fintype.card ι * Real.exp (-(lam * τ) + N * (lam + lam ^ 2) / p) := by
        rw [Real.exp_add]; ring
      _ = _ := by
        congr 2
        rw [hτ, hlam]
        field_simp
        ring
  exact step1.trans (step2.le.trans step4)


/-- A code with small pairwise agreement: a family of linear forms such that every nonzero
`m` is annihilated by at most a `1 / p + η` fraction of them. -/
theorem exists_code (p d : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (η : ℝ) (hη : 0 < η) (hηp : η * p ≤ 2)
    (hN : (d : ℝ) * Real.log p < Fintype.card ι * p * η ^ 2 / 4) :
    ∃ a : ι → (Fin d → ZMod p), ∀ m : Fin d → ZMod p, m ≠ 0 →
      ((univ.filter fun u => a u ⬝ᵥ m = 0).card : ℝ) ≤ (1 / (p : ℝ) + η) * Fintype.card ι := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_contra hcon
  push Not at hcon
  have hall : ∀ a : ι → (Fin d → ZMod p), ∃ m, m ≠ 0 ∧
      (1 / (p : ℝ) + η) * Fintype.card ι < ((univ.filter fun u => a u ⬝ᵥ m = 0).card : ℝ) :=
    fun a => hcon a
  set Ω := ι → (Fin d → ZMod p)
  have hcov : (univ : Finset Ω) ⊆ (univ.filter fun m : Fin d → ZMod p => m ≠ 0).biUnion
      fun m => univ.filter fun ω : Ω => (1 / (p : ℝ) + η) * Fintype.card ι
          < ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ) := by
    intro ω _
    obtain ⟨m, hm, h⟩ := hall ω
    exact Finset.mem_biUnion.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have hcard := Finset.card_le_card hcov
  have hcard' : (Fintype.card Ω : ℝ) ≤ ∑ m ∈ univ.filter (fun m : Fin d → ZMod p => m ≠ 0),
      ((univ.filter fun ω : Ω => (1 / (p : ℝ) + η) * Fintype.card ι
          < ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ)).card : ℝ) := by
    have := (Finset.card_biUnion_le (s := univ.filter fun m : Fin d → ZMod p => m ≠ 0)
      (t := fun m => univ.filter fun ω : Ω => (1 / (p : ℝ) + η) * Fintype.card ι
          < ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ)))
    have h2 := hcard.trans this
    rw [Finset.card_univ] at h2
    exact_mod_cast h2
  have hb : ∀ m ∈ univ.filter (fun m : Fin d → ZMod p => m ≠ 0),
      ((univ.filter fun ω : Ω => (1 / (p : ℝ) + η) * Fintype.card ι
          < ((univ.filter fun u => ω u ⬝ᵥ m = 0).card : ℝ)).card : ℝ)
        ≤ ((p : ℝ) ^ d) ^ Fintype.card ι * Real.exp (-(Fintype.card ι * p * η ^ 2 / 4)) := by
    intro m hm
    exact bad_count_le p d m (Finset.mem_filter.1 hm).2 η hη hηp
  have hsum := hcard'.trans (Finset.sum_le_sum hb)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcardΩ : (Fintype.card Ω : ℝ) = ((p : ℝ) ^ d) ^ Fintype.card ι := by
    simp [Ω, ZMod.card]
  have hfilt : ((univ.filter fun m : Fin d → ZMod p => m ≠ 0).card : ℝ) ≤ (p : ℝ) ^ d := by
    have : (univ.filter fun m : Fin d → ZMod p => m ≠ 0).card ≤ p ^ d := by
      calc _ ≤ (univ : Finset (Fin d → ZMod p)).card := Finset.card_filter_le _ _
        _ = p ^ d := by simp [ZMod.card]
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((p : ℝ) ^ d) ^ Fintype.card ι := by positivity
  rw [hcardΩ] at hsum
  have h1 : ((p : ℝ) ^ d) ^ Fintype.card ι ≤ (p : ℝ) ^ d *
      (((p : ℝ) ^ d) ^ Fintype.card ι * Real.exp (-(Fintype.card ι * p * η ^ 2 / 4))) :=
    hsum.trans (by gcongr)
  have h2 : (p : ℝ) ^ d * Real.exp (-(Fintype.card ι * p * η ^ 2 / 4)) < 1 := by
    have : (p : ℝ) ^ d = Real.exp (d * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hp]
    rw [this, ← Real.exp_add]
    have : (d : ℝ) * Real.log p + -(Fintype.card ι * p * η ^ 2 / 4) < 0 := by linarith
    calc _ < Real.exp 0 := Real.exp_lt_exp.2 this
      _ = 1 := Real.exp_zero
  nlinarith

end RandomCayleyIndependence.ForbiddenSums
