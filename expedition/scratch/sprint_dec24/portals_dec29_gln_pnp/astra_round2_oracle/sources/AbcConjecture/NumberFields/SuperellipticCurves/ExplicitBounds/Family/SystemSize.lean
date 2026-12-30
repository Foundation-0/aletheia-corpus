module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Family.Statements.System

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

namespace SystemSize

theorem sum_natAbs_coeff_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem sum_natAbs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [sum_natAbs_coeff_eq_of_subset (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    sum_natAbs_coeff_eq_of_subset P (Finset.subset_union_left (s₂ := Q.support)),
    sum_natAbs_coeff_eq_of_subset Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem sum_natAbs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem sum_natAbs_coeff_X {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem bounded_mono {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded s P) (hsg : s ≤ g) :
    Bounded g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem bounded_rename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem baseCoord_injective {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (baseCoord n T) := by
  intro b c h
  unfold baseCoord at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem totalDegree_rootCoord_le {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (rootCoord n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [rootCoord]
  | succ j => simp [rootCoord, totalDegree_X]

theorem sum_natAbs_coeff_rootCoord_le {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (rootCoord n T a).support, ((rootCoord n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [rootCoord]
  | succ j => simp only [rootCoord, Fin.cases_succ]; rw [sum_natAbs_coeff_X]

theorem bounded_difference {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    Bounded g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + rootCoord n T p.2 : MvPolynomial (Coord k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rootCoord_le n T p.2).trans (by omega)
  · have hpow : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (sum_natAbs_coeff_add_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (sum_natAbs_coeff_add_le _ _) _) ?_
    rw [sum_natAbs_coeff_neg, sum_natAbs_coeff_X, sum_natAbs_coeff_X]
    have := sum_natAbs_coeff_rootCoord_le n T p.2
    omega

theorem card_coord_le (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (Coord k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [Coord, FreeCoord, DependentCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end SystemSize

open SystemSize in
theorem systemSize : SystemSize := by
  intro k n s g T E hE hsg hg
  refine ⟨card_coord_le k n T, fun i => ?_⟩
  rcases i with b | p
  · exact bounded_rename (baseCoord_injective n T) (bounded_mono (hE b.1) hsg)
  · exact bounded_difference T p hg

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
