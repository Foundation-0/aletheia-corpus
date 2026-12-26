/-
Switching for main eigenvalues: the general bound.

For every finite simple graph some vertex switching makes all adjacency eigenvalues
main except possibly some simple integer eigenvalues. If `s` is the number of simple
integer eigenvalues, at most `s / 2` are missed, and the number missed is at most
`(24 e)^(1/3) / 2 + 1/2` for `e` edges. In particular none are missed when `s ≤ 1`.

The written source is `results/switching-main-eigenvalues/KOSZUL.md`.
-/
import Conjectures.SwitchingMainEigenvalues.Spectral
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Conjectures.SwitchingMainEigenvalues

open Finset Matrix Module

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `t` is an eigenvalue of `A`. -/
def IsEigenvalue (A : Matrix V V ℝ) (t : ℝ) : Prop := eig A t ≠ ⊥

/-- `t` is a main eigenvalue of `A`: some eigenvector has nonzero entry sum. -/
def IsMain (A : Matrix V V ℝ) (t : ℝ) : Prop := ∃ v ∈ eig A t, ∑ i, v i ≠ 0

/-- The eigenvalues of `A` which are not main. -/
def missed (A : Matrix V V ℝ) : Set ℝ := {t | IsEigenvalue A t ∧ ¬ IsMain A t}

/-- The adjacency matrix of `G` after switching with the signs `σ`. -/
def switched (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w => σ v * G.adjMatrix ℝ v w * σ w

/-- Sum of squares of `s` distinct integers. -/
lemma card_cube_le_sum_sq (K : Finset ℤ) :
    (K.card : ℤ) * ((K.card : ℤ) ^ 2 - 1) + (if Even K.card then 3 * (K.card : ℤ) else 0)
      ≤ 12 * ∑ k ∈ K, k ^ 2 := by
  induction K using Finset.induction_on_max_value (f := Int.natAbs) with
  | empty => simp
  | insert a K ha hmax ih =>
    rw [card_insert_of_notMem ha, sum_insert ha]
    have hsub : insert a K ⊆ Icc (-(a.natAbs : ℤ)) (a.natAbs : ℤ) := by
      intro b hb
      have : b.natAbs ≤ a.natAbs := by
        rcases mem_insert.1 hb with rfl | hb
        · exact le_rfl
        · exact hmax b hb
      rw [mem_Icc]
      omega
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem ha, Int.card_Icc] at hcard
    have hsize : K.card ≤ 2 * a.natAbs := by omega
    rcases Nat.even_or_odd' K.card with ⟨t, ht | ht⟩
    · have h1 : Even K.card := ⟨t, by omega⟩
      have h2 : ¬ Even (K.card + 1) := by
        rw [Nat.even_add_one, not_not]
        exact h1
      have h3 : (t : ℤ) ≤ a.natAbs := by
        have : t ≤ a.natAbs := by omega
        exact_mod_cast this
      have h4 : (t : ℤ) ^ 2 ≤ a ^ 2 := by
        rw [← Int.natAbs_sq a]
        exact pow_le_pow_left₀ (by positivity) h3 2
      rw [ite_eq_left h1, ht] at ih
      rw [ite_eq_right h2, ht]
      push_cast at ih ⊢
      linear_combination ih + 12 * h4
    · have h1 : ¬ Even K.card := by
        rw [ht, Nat.even_add_one, not_not]
        exact even_two_mul t
      have h2 : Even (K.card + 1) := ⟨t + 1, by omega⟩
      have h3 : (t : ℤ) + 1 ≤ a.natAbs := by
        have : t + 1 ≤ a.natAbs := by omega
        exact_mod_cast this
      have h4 : ((t : ℤ) + 1) ^ 2 ≤ a ^ 2 := by
        rw [← Int.natAbs_sq a]
        exact pow_le_pow_left₀ (by positivity) h3 2
      rw [ite_eq_right h1, ht] at ih
      rw [ite_eq_left h2, ht]
      push_cast at ih ⊢
      linear_combination ih + 12 * h4

/-- The sum of squares of the eigenvalues of an adjacency matrix is twice the number of
edges, so the same bound holds for any set of distinct eigenvalues. -/
lemma sum_sq_le_two_mul_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset ℝ)
    (hS : ∀ t ∈ S, IsEigenvalue (G.adjMatrix ℝ) t) :
    ∑ t ∈ S, t ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
  classical
  set A := G.adjMatrix ℝ with hA
  have hH : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    exact G.isSymm_adjMatrix.apply i j
  have htr : (A * A).trace = ∑ i, hH.eigenvalues i ^ 2 := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by simp [sq]
  have htr2 : (A * A).trace = 2 * (G.edgeFinset.card : ℝ) := by
    have h : ∀ v, (A * A) v v = (G.degree v : ℝ) := fun v => by
      rw [hA, SimpleGraph.adjMatrix_mul_self_apply_self]
    simp only [trace, diag_apply, h]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsub : S ⊆ univ.image hH.eigenvalues := by
    intro t ht
    have h : End.HasEigenvalue (Matrix.toLin' A) t := hS t ht
    rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      hH.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod] at h
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.1 h
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
  calc ∑ t ∈ S, t ^ 2 ≤ ∑ t ∈ univ.image hH.eigenvalues, t ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ i, hH.eigenvalues i ^ 2 := sum_image_le_of_nonneg fun _ _ => sq_nonneg _
    _ = 2 * (G.edgeFinset.card : ℝ) := by rw [← htr, htr2]

lemma cube_simpleIntegers_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfin : (simpleIntegers (G.adjMatrix ℝ)).Finite)
    (h1 : 1 ≤ (simpleIntegers (G.adjMatrix ℝ)).ncard) :
    (((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) - 1) ^ 3 ≤ 24 * (G.edgeFinset.card : ℝ) := by
  classical
  set S := hfin.toFinset with hS
  have hn : (simpleIntegers (G.adjMatrix ℝ)).ncard = S.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hn] at h1 ⊢
  have hint : ∀ t ∈ S, ((⌊t⌋ : ℤ) : ℝ) = t := by
    intro t ht
    obtain ⟨⟨k, rfl⟩, _⟩ := hfin.mem_toFinset.1 ht
    rw [Int.floor_intCast]
  set K := S.image (fun t : ℝ => ⌊t⌋) with hK
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋) S := by
    intro a ha b hb h
    rw [← hint a ha, ← hint b hb]
    exact congrArg (Int.cast : ℤ → ℝ) h
  have hcard : K.card = S.card := card_image_of_injOn hinj
  have hsum : ∑ k ∈ K, (k : ℝ) ^ 2 = ∑ t ∈ S, t ^ 2 := by
    rw [hK, sum_image hinj]
    exact sum_congr rfl fun t ht => by rw [hint t ht]
  have hle : ∑ t ∈ S, t ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
    refine sum_sq_le_two_mul_edges G S fun t ht h => ?_
    have := (hfin.mem_toFinset.1 ht).2
    rw [h, finrank_bot] at this
    exact zero_ne_one this
  have hcube : (S.card : ℝ) * ((S.card : ℝ) ^ 2 - 1) ≤ 12 * ∑ k ∈ K, (k : ℝ) ^ 2 := by
    have h := card_cube_le_sum_sq K
    have h0 : (0 : ℤ) ≤ if Even K.card then 3 * (K.card : ℤ) else 0 := by
      split_ifs <;> positivity
    have h' : (K.card : ℤ) * ((K.card : ℤ) ^ 2 - 1) ≤ 12 * ∑ k ∈ K, k ^ 2 := by omega
    rw [hcard] at h'
    exact_mod_cast h'
  have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
  have hpoly : ((S.card : ℝ) - 1) ^ 3 ≤ (S.card : ℝ) * ((S.card : ℝ) ^ 2 - 1) := by
    have h := mul_nonneg (sub_nonneg.2 hs)
      (show (0 : ℝ) ≤ 3 * (S.card : ℝ) - 1 by linarith)
    linear_combination h
  linarith

/-- **Switching for main eigenvalues.** For every finite simple graph `G` there is a
switching after which every eigenvalue that is not main is a simple integer eigenvalue.
At most `⌊s/2⌋` eigenvalues are missed, where `s` counts the simple integer eigenvalues
of `G`, and at most `(24 e)^(1/3)/2 + 1/2` where `e` counts the edges. -/
theorem exists_switching (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ σ : V → ℝ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
      missed (switched G σ) ⊆ simpleIntegers (G.adjMatrix ℝ) ∧
      (∀ t ∈ missed (switched G σ),
        (∃ k : ℤ, t = k) ∧ finrank ℝ (eig (switched G σ) t) = 1) ∧
      (missed (switched G σ)).Finite ∧
      (simpleIntegers (G.adjMatrix ℝ)).Finite ∧
      (missed (switched G σ)).ncard ≤ (simpleIntegers (G.adjMatrix ℝ)).ncard / 2 ∧
      ((missed (switched G σ)).ncard : ℝ)
        ≤ (24 * (G.edgeFinset.card : ℝ)) ^ ((1 : ℝ) / 3) / 2 + 1 / 2 := by
  classical
  set M : Matrix V V ℤ := G.adjMatrix ℤ with hM
  have hreal : realOf M = G.adjMatrix ℝ := by
    ext i j
    rw [realOf_apply, hM, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  obtain ⟨x, hsub, hfin, hsfin, hcount⟩ := exists_sign_matrix M G.isSymm_adjMatrix
  rw [hreal] at hsub hfin hsfin hcount
  set σ : V → ℝ := fun v => sgn (x v) with hσ
  have hσ2 : ∀ v, σ v * σ v = 1 := fun v => sgn_mul_self _
  have hmem : ∀ (t : ℝ) (v : V → ℝ),
      v ∈ eig (switched G σ) t ↔ (fun i => σ i * v i) ∈ eig (G.adjMatrix ℝ) t := by
    intro t v
    have key : ∀ i, (switched G σ *ᵥ v) i
        = σ i * (G.adjMatrix ℝ *ᵥ fun i => σ i * v i) i := by
      intro i
      simp only [mulVec, dotProduct, switched, of_apply, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [mem_eig, mem_eig, funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [key, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    constructor
    · intro h
      linear_combination σ i * h - (G.adjMatrix ℝ *ᵥ fun i => σ i * v i) i * hσ2 i
    · intro h
      linear_combination σ i * h + t * v i * hσ2 i
  let Φ : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofInvolutive
    { toFun := fun v i => σ i * v i
      map_add' := fun a b => by
        funext i
        simp [mul_add]
      map_smul' := fun c a => by
        funext i
        simp [mul_left_comm] }
    (fun v => by
      funext i
      change σ i * (σ i * v i) = v i
      rw [← mul_assoc, hσ2, one_mul])
  have hΦ : ∀ t, eig (switched G σ) t = (eig (G.adjMatrix ℝ) t).comap (Φ : (V → ℝ) →ₗ[ℝ] _) := by
    intro t
    ext v
    exact hmem t v
  have hrank : ∀ t, finrank ℝ (eig (switched G σ) t) = finrank ℝ (eig (G.adjMatrix ℝ) t) := by
    intro t
    rw [hΦ]
    exact (Φ.ofSubmodule' _).finrank_eq
  have hmiss : missed (switched G σ) ⊆
      {t | eig (G.adjMatrix ℝ) t ≠ ⊥ ∧ ∀ u ∈ eig (G.adjMatrix ℝ) t, ∑ v, u v * sgn (x v) = 0} := by
    rintro t ⟨hev, hnm⟩
    refine ⟨fun h => hev ?_, fun u hu => ?_⟩
    · have := hrank t
      rw [h, finrank_bot] at this
      exact Submodule.finrank_eq_zero.1 this
    · by_contra hne
      refine hnm ⟨fun i => σ i * u i, (hmem t _).2 ?_, ?_⟩
      · have : (fun i => σ i * (σ i * u i)) = u := by
          funext i
          rw [← mul_assoc, hσ2, one_mul]
        rwa [this]
      · have : ∑ i, σ i * u i = ∑ v, u v * sgn (x v) := sum_congr rfl fun i _ => mul_comm _ _
        rwa [this]
  have h1 := Set.ncard_le_ncard hmiss hfin
  have h2 : (missed (switched G σ)).ncard ≤ (simpleIntegers (G.adjMatrix ℝ)).ncard / 2 := by
    omega
  refine ⟨σ, fun v => ?_, hmiss.trans hsub, fun t ht => ?_, hfin.subset hmiss, hsfin, h2, ?_⟩
  · simp only [hσ, sgn]
    split_ifs <;> simp
  · have h := hsub (hmiss ht)
    exact ⟨h.1, (hrank t).trans h.2⟩
  · have hnonneg : (0 : ℝ) ≤ (24 * (G.edgeFinset.card : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (by positivity) _
    rcases Nat.eq_zero_or_pos (simpleIntegers (G.adjMatrix ℝ)).ncard with h0 | h0
    · have : (missed (switched G σ)).ncard = 0 := by omega
      rw [this, Nat.cast_zero]
      linarith
    · have hc := cube_simpleIntegers_le G hsfin h0
      have hs : (0 : ℝ) ≤ ((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) - 1 := by
        rw [sub_nonneg]
        exact_mod_cast h0
      have hroot : ((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) - 1
          ≤ (24 * (G.edgeFinset.card : ℝ)) ^ ((1 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow (pow_nonneg hs 3) hc (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have e : ((((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) - 1) ^ 3) ^ ((1 : ℝ) / 3)
            = ((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) - 1 := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast hs three_ne_zero
        rwa [e] at h
      have h3 : 2 * ((missed (switched G σ)).ncard : ℝ)
          ≤ ((simpleIntegers (G.adjMatrix ℝ)).ncard : ℝ) := by
        have : 2 * (missed (switched G σ)).ncard
            ≤ (simpleIntegers (G.adjMatrix ℝ)).ncard := by omega
        exact_mod_cast this
      linarith

/-- With at most one simple integer eigenvalue, one switching makes every eigenvalue
main. -/
theorem all_main_of_simpleIntegers_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (simpleIntegers (G.adjMatrix ℝ)).ncard ≤ 1) :
    ∃ σ : V → ℝ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
      ∀ t, IsEigenvalue (switched G σ) t → IsMain (switched G σ) t := by
  obtain ⟨σ, hσ, _, _, hfin, _, hcount, _⟩ := exists_switching G
  refine ⟨σ, hσ, fun t ht => ?_⟩
  by_contra hnm
  have h0 : (missed (switched G σ)).ncard = 0 := by omega
  rw [Set.ncard_eq_zero hfin] at h0
  have : t ∈ missed (switched G σ) := ⟨ht, hnm⟩
  rw [h0] at this
  exact this

end Conjectures.SwitchingMainEigenvalues
