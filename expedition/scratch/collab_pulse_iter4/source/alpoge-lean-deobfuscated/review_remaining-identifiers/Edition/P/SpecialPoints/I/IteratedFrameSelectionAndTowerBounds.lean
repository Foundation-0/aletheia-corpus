/- Reading edition
Proves elementary exponential inequalities and constant polynomial vanishing, an iterated
selection statement along a growth function, slot degree bounds by iterated towers, and an
explicit tower bound.
-/

import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialSubvarieties.L.LocalChartTangentLiftsAndHeights

set_option autoImplicit false
namespace PureShimuraBounds2.Z.Morphism3
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial ZilberPink3.matrixTracedHeight
open GrowthBounds (slotDegree)

theorem exists_lattice_matrix_factorization {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem constantLift {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem iterated_frame_selection_holds : iteratedFrameSelection := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (GrowthBounds.exponent_le_slotDegree 3 _).trans (g _)
  have hFiveLe : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (hFiveLe n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (indep_mono2 ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, stab_of_subsets (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, hIMax⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => constantLift (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := exists_local_chart st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, injective_of_indep h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := hIMax _ (indep_congr (indep_comp_injective h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (exists_lattice_matrix_factorization (hFiveLe i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ extendIndex Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem slot_degree_succ_le_iterate (k R : ℕ) : slotDegree k (R + 1) ≤ AlgebraicHeight.scale2^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (AlgebraicHeight.twice_pow_le (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact AlgebraicHeight.twice_pow_le (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem htBound6 : algebraicRelationHeightBound := fun k _ s R w z b l ⟨Q, hQDefinable, hQFormula, hDeltaLe⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ extendIndex some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at hQFormula hDeltaLe
  have c : LocalAlgebraicChart (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => constantLift (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ p).1)),
      Option.rec (Condition.mono hQDefinable R.le_succ) fun a => (bounded_X_sub_X2 none (some a)).mono (by omega),
      Option.rec hQFormula fun a => by simp [extendIndex], Option.rec hDeltaLe fun a => by simp, fun _ => rfl⟩
  have := (MixedShimura2.Special2.ResidueBox.normHeight_le_tupleHeight _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((slot_degree_succ_le_iterate 12 R).trans (AlgebraicHeight.iterate_le_A_one_of_large b))) (add_nonneg (hPos12 _) zero_le_one)))
  rw [MixedShimura2.Special2.ResidueBox.boundedNormalizedHeight, div_le_iff₀ one_le_field_finrank, MixedShimura2.Special2.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ one_le_field_finrank.ne'] at this
  exact this

end PureShimuraBounds2.Z.Morphism3
