import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem.Defs
import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.SharpDiscriminant.StateDescentLemmas

theorem l1Norm_rename_eq {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    l1Norm (rename f P) = l1Norm P := by
  classical
  unfold l1Norm
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem l1Norm_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) : l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add_le _ _).trans (by rw [l1Norm_neg])

theorem small_X {σ : Type} (n : σ) : Small 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, l1Norm_monomial]
  norm_num

theorem small_X_sub_C {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : Small 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (l1Norm_sub_le _ _).trans ?_⟩
  rw [X, C_apply, l1Norm_monomial, l1Norm_monomial]
  norm_num
  omega

theorem bounded_aeval {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, Small 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded b P) :
    (aeval Φ P).totalDegree ≤ b ∧ l1Norm (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (small_aeval_monomial Φ hΦ m _).1.trans (hm m hm'))
  · refine (l1Norm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, l1Norm (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (small_aeval_monomial Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : Locus (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem small_coord (l : Fin d) : Small 2 1 (coord 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_e]
    exact small_X _
  · rw [coord_notFree 𝓛 a ξ ⟨l, h⟩, dependentVar]
    exact small_X_sub_C _ (shift_natAbs_le a l)

theorem small_lift_vars (m : 𝓛.γ ⊕ Fin d) :
    Small 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ Coords 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact small_X _
  · have h := small_coord 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, l1Norm_rename_eq Sum.inr_injective]; exact h.2⟩

theorem bounded_lift {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ l1Norm (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  bounded_aeval _ (small_lift_vars 𝓛 a ξ) hP

theorem bounded_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded b P) : Bounded b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (l1Norm_rename_eq hf P).trans_le hP.2⟩

theorem bounded_system {g e : ℕ} (hg : 𝓛.Size g) (heg : e ≤ g) (hξ : ∀ i, Bounded e (ξ i)) (δ : Extra 𝓛 a ξ) :
    Bounded (2 * g + 1) (system 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := bounded_lift 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [system, dependentVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (l1Norm_sub_le _ _).trans ?_⟩
    rw [X, l1Norm_monomial, l1Norm_one]
    omega
  · have h := bounded_lift 𝓛 a ξ (bounded_rename Sum.inr_injective (hξ z.1))
    rw [system, dependentVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (l1Norm_sub_le _ _).trans ?_⟩
    rw [X, l1Norm_monomial]
    have := (h.2.trans (h2 e heg))
    simp only [Int.natAbs_one]
    omega

theorem locus_size {g e : ℕ} (hg : 𝓛.Size g) (heg : e ≤ g) (hξ : ∀ i, Bounded e (ξ i)) :
    (locus 𝓛 a ξ).Size (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [locus], by simp [locus]⟩,
    fun j => bounded_system 𝓛 a ξ hg heg hξ (enum 𝓛 a ξ j)⟩

theorem exists_bounded_value {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded e (ξ i)) (l : Coords 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ point 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [point]⟩
    have := (small_X (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [point, Sum.elim_inr]
    rcases enum 𝓛 a ξ j with u | _ | z
    · have hs := small_X_sub_C u.1 (t := -shift a u.1) (by simpa using shift_natAbs_le a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [extraValue]
    · exact ⟨1, ⟨by simp, by rw [← l1Norm, l1Norm_one]; exact Nat.one_le_two_pow⟩, by simp [extraValue]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end AbcNumberFields.Relative.SystemOfState
