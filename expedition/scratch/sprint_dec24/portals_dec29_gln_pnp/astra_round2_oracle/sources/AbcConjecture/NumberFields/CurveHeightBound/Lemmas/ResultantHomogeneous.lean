import Mathlib
import AbcConjecture.NumberFields.CurveHeightBound.Statement
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NormMap

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem isWeightedHomogeneous_one_int_iff {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def HasWeight (a : ℕ) (n : ℤ) (u : (BinaryFormRing K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace HasWeight
variable {a : ℕ}

private theorem mem_iff (m : ℤ) (p : BinaryFormRing K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem zero (n : ℤ) : HasWeight a n (0 : (BinaryFormRing K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a m v) :
    HasWeight a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mem_iff]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mem_iff, he]
  exact (hu x.1).mul (hv x.2)

theorem sub {n : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a n v) :
    HasWeight a n (u - v) := by
  intro i
  rw [coeff_sub, ← mem_iff]
  exact Submodule.sub_mem _ ((mem_iff _ _).2 (hu i)) ((mem_iff _ _).2 (hv i))

theorem add {n : ℤ} {u v : (BinaryFormRing K)[X]} (hu : HasWeight a n u) (hv : HasWeight a n v) :
    HasWeight a n (u + v) := by
  intro i
  rw [coeff_add, ← mem_iff]
  exact Submodule.add_mem _ ((mem_iff _ _).2 (hu i)) ((mem_iff _ _).2 (hv i))

theorem X_pow (j : ℕ) : HasWeight a (a * (j : ℤ)) (X ^ j : (BinaryFormRing K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem exists_div_mod {N : ℕ} {G : (BinaryFormRing K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : HasWeight a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (BinaryFormRing K)[X]), u.natDegree = k → HasWeight a n u →
      ∃ f r : (BinaryFormRing K)[X], HasWeight a (n - a * (N : ℤ)) f ∧ HasWeight a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNk : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hG0 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (BinaryFormRing K)[X] := C (u.coeff k) * X ^ (k - N) with hcdef
  have hcW : HasWeight a (n - a * (N : ℤ)) c := by
    intro i
    rw [hcdef, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub hNk]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have hcG : HasWeight a n (c * G) := by
    have := mul hcW hw
    rwa [sub_add_cancel] at this
  have hu'W : HasWeight a n (u - c * G) := sub hu hcG
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, hcW, zero _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hG0
    · linear_combination (-1 : (BinaryFormRing K)[X]) * hu'
  have hdeg : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hcdef, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNk]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hcdef, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left hdeg.symm hu0 hlead
  have hnat : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hnat n (u - c * G) rfl hu'W
  refine ⟨f + c, r, add hf hcW, hr, hrd, ?_⟩
  linear_combination he

theorem modByMonic {N : ℕ} {n : ℤ} {G u : (BinaryFormRing K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : HasWeight a (a * (N : ℤ)) G) (hu : HasWeight a n u) : HasWeight a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := exists_div_mod hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end HasWeight

theorem Form.hasWeight {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) : HasWeight a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, isWeightedHomogeneous_one_int_iff]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem res_isHomogeneous {K : Type} [Field K] {a N w : ℕ} {G H : (BinaryFormRing K)[X]} (hG : Form a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (hH' : ∀ i, w < a * i → H.coeff i = 0) :
    (res G H).IsHomogeneous (N * w) := by
  have hHw : HasWeight a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, isWeightedHomogeneous_one_int_iff]
      exact hH i
    · rw [hH' i (by omega)]
      intro d hd
      simp at hd
  have hGw := hG.hasWeight
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, leftMulMatrix_powerBasis'_apply]
    exact (HasWeight.modByMonic hG.monic hG.deg hGw (hHw.mul (HasWeight.X_pow (j : ℕ)))) i
  rw [← isWeightedHomogeneous_one_int_iff, res, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← HasWeight.mem_iff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [HasWeight.mem_iff, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* BinaryFormRing K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end AbcNumberFields.D
