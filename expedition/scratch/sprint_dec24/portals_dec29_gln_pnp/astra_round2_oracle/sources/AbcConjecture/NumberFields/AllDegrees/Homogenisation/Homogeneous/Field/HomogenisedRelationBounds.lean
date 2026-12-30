import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH)

namespace HomogenisedRelationsSlow

section EmbedsInSubsystems
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_eq_zero_of_house_le_one {x : 𝓞 F} (hx : house (x : F) ≤ 1) : lh x = 0 := by
  simp [lh, max_eq_left hx]

theorem logHouse_eq_zero_of_eq_zero_or_one_or_neg_one {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : lh x = 0 := by
  apply logHouse_eq_zero_of_house_le_one
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem zero_le_logHouse₂ (x : 𝓞 F) : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)

end EmbedsInSubsystems

section Weights
variable {ι : Type}

theorem kap_le (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap homogenizationDegree
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem weight_le_mul_degree (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section Monomials
variable {ι : Type} {s : ℕ}

def homExp (a : ι →₀ ℕ) (e : ℕ) : Tw' ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι Unit s) e

theorem homExp_inl (a : ι →₀ ℕ) (e : ℕ) (l : ι) : homExp (s := s) a e (Sum.inl l) = a l := by
  simp [homExp, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, tT]

theorem homExp_degree (a : ι →₀ ℕ) (e : ℕ) :
    ((homExp (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold homExp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem homExp_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : homExp (s := s) a (E - Finsupp.weight w a) = homExp (s := s) b (E - Finsupp.weight w b)) : a = b := by
  ext l
  rw [← homExp_inl (s := s) a (E - Finsupp.weight w a) l, h, homExp_inl]

theorem coeff_homogenisation {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) (b : Tw' ι Unit s →₀ ℕ) :
    (homR (s := s) w E U).coeff b = 0 ∨ ∃ a, (homR (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (homR (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if homExp (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold homR
    rw [coeff_sum]
    simp only [coeff_monomial, homExp]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, homExp (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ hne => by
      rw [ite_eq_right_iff]
      intro h'
      exact (hne (homExp_injective w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem totalDegree_homogenisation_le {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (homR (s := s) w E U).totalDegree ≤ D + E := by
  unfold homR
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((homExp (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [homExp_degree]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end Monomials


section Small
variable {σ R : Type} [CommRing R]

theorem totalDegree_X_le_one (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem totalDegree_X_mul_X_le (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one a) (totalDegree_X_le_one b))

theorem X_mul_X_eq (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem coeff_X_sub_X_mul_X (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨ (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have hne : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [X_mul_X_eq, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hne
  · simp
  · simp
  · simp

theorem coeff_X_mul_X_add_X_mul_X_sub_one (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [X_mul_X_eq, X_mul_X_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial, coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 e3 e3 e2 e3 e3
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e3.symm) h1
  · simp
  · exact absurd (e2.trans e3.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem slowOver_of_small (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (hJ : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) : SlowOver K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [logHouse_eq_zero_of_eq_zero_or_one_or_neg_one (hc m), mul_zero]
  exact hJ

end Slow

theorem degree_bound (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ kH k := by
  unfold kH
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end HomogenisedRelationsSlow

open HomogenisedRelationsSlow in
theorem relSlow : RelSlow := by
  intro F _ _ ι κ n s k hn hnk Qc Q' J ρ u τ hJ hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have hsc : (1 : ℝ) ≤ (scH k : ℝ) := by
    unfold scH
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (scH k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hJ.le
  have hK : 2 ≤ kH k := by
    unfold kH
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show SlowOver (kH k) Q' (scH k * J) (homR (s := s) (kap n k τ) (relWeight n k τ ρ i) (ρ i))
    have hE : relWeight n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold relWeight
      refine Finset.sup_le fun b hb => ?_
      exact (weight_le_mul_degree _ _ (kap_le n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(totalDegree_homogenisation_le _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (degree_bound n k hk hnk)
    · rcases coeff_homogenisation (s := s) (kap n k τ) (relWeight n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, logHouse_eq_zero_of_eq_zero_or_one_or_neg_one (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have hQc : (Q' : ℝ) ≤ Qc := by exact_mod_cast (by omega : Q' ≤ Qc)
        calc (Q' : ℝ) * lh ((ρ i).coeff c) ≤ Qc * lh ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right hQc (zero_le_logHouse₂ _)
          _ ≤ J := (hρ i).2 c
          _ ≤ scH k * J := le_mul_of_one_le_left hJ.le hsc
  · fin_cases a
    · show SlowOver (kH k) Q' (scH k * J) (X (Sum.inl (u j)) - X (qT j f 0) * X (qT j f 1))
      refine slowOver_of_small _ _ _ _ hK hJ' ?_ (coeff_X_sub_X_mul_X _ _ _ (by simp [qT]) (by simp [qT]))
      exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X_le_one _).trans (by norm_num))
        (totalDegree_X_mul_X_le _ _))
    · show SlowOver (kH k) Q' (scH k * J) (X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1)
      refine slowOver_of_small _ _ _ _ hK hJ' ?_
        (coeff_X_mul_X_add_X_mul_X_sub_one _ _ _ _ (by simp [qT]) (by simp [qT]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (totalDegree_X_mul_X_le _ _) (totalDegree_X_mul_X_le _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end AbcNumberFields.DegreeFree.Homog
