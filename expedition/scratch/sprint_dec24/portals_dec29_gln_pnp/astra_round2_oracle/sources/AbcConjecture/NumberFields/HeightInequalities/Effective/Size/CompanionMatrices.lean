module
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.SumsProductsStatement
import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size
open MvPolynomial

namespace AddMulMatrices

def companion {R : Type} [Ring R] (q : Polynomial R) : Matrix (Fin q.natDegree) (Fin q.natDegree) R :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = q.natDegree then -q.coeff k else 0

theorem companion_mulVec {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (q : Polynomial R) (hq : q.Monic)
    (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (companion q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree, φ (companion q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have hne : (i : ℕ) + 1 ≠ k := by omega
      simp only [companion, hne, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [companion]
    · intro k _ hk
      have hne : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [companion, hne, hd]
    · simp

theorem eval_charpoly_eq_zero {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (u : ι → K)
    (hu : u ≠ 0) (μ : K) (hM : M.mulVec u = μ • u) : M.charpoly.eval μ = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, hM]
  funext x
  simp [Matrix.scalar_apply]

theorem bounded_add {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_add_le P Q
  have h' : AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm P + AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm
    omega
  exact h.trans h'

theorem bounded_mul {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_mul_le P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

theorem bounded_one {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

theorem bounded_companion {σ : Type} {n : ℕ} (q : Polynomial (MvPolynomial σ ℤ)) (hq : ∀ k, Bounded n (q.coeff k))
    (i k : Fin q.natDegree) : Bounded n (companion q i k) := by
  unfold companion
  split_ifs
  · exact bounded_one n
  · refine ⟨by rw [totalDegree_neg]; exact (hq k).1, ?_⟩
    have h := AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm_neg (q.coeff k)
    unfold AbcNumberFields.SharpDiscriminant.StateDescentLemmas.l1Norm at h
    rw [h]
    exact (hq k).2
  · exact bounded_zero n

def kronSum {R ι κ : Type} [Semiring R] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + if p.1 = q.1 then B p.2 q.2 else 0

def kronProd {R ι κ : Type} [Semiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem kronSum_mulVec {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (φ : R →+* K) (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((kronSum A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l + m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kronSum, Fintype.sum_prod_type, map_add, add_mul,
    Finset.sum_add_distrib, apply_ite φ, map_zero, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e₁ : ∑ x, φ (A p.1 x) * (a x * b p.2) = (∑ x, φ (A p.1 x) * a x) * b p.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e₂ : ∑ x, φ (B p.2 x) * (a p.1 * b x) = a p.1 * ∑ x, φ (B p.2 x) * b x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁, e₂, hA, hB]
  ring

theorem kronProd_mulVec {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] (φ : R →+* K)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((kronProd A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l * m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kronProd, Fintype.sum_prod_type, map_mul,
    Pi.smul_apply, smul_eq_mul]
  have e : ∑ x : ι, ∑ y : κ, φ (A p.1 x) * φ (B p.2 y) * (a x * b y) =
      (∑ x : ι, φ (A p.1 x) * a x) * ∑ y : κ, φ (B p.2 y) * b y := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, hB]
  ring

end AddMulMatrices

theorem addMulMatrices : AddMulMatrices := by
  intro τ K _ y n V W α β hV hW hVn hWn hα hβ
  classical
  have hpos : ∀ q : Polynomial (MvPolynomial τ ℤ), q.Monic → ∀ x : K, q.eval₂ (aeval y).toRingHom x = 0 →
      0 < q.natDegree := by
    intro q hq x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [Polynomial.eq_one_of_monic_natDegree_zero hq h0] at hx
  have hd₁ := hpos V hV α hα
  have hd₂ := hpos W hW β hβ
  have hn : 1 ≤ n := hd₁.trans_le hVn.1
  have hu : (fun p : Fin V.natDegree × Fin W.natDegree => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hd₁⟩, ⟨0, hd₂⟩)
    simp at this
  have h₁ : ∀ i, ∑ k, (aeval y).toRingHom (AddMulMatrices.companion V i k) * α ^ (k : ℕ) = α * α ^ (i : ℕ) :=
    fun i => by rw [AddMulMatrices.companion_mulVec _ V hV α hα i, pow_succ']
  have h₂ : ∀ j, ∑ k, (aeval y).toRingHom (AddMulMatrices.companion W j k) * β ^ (k : ℕ) = β * β ^ (j : ℕ) :=
    fun j => by rw [AddMulMatrices.companion_mulVec _ W hW β hβ j, pow_succ']
  have hroot : ∀ (M : Matrix (Fin V.natDegree × Fin W.natDegree) (Fin V.natDegree × Fin W.natDegree)
      (MvPolynomial τ ℤ)) (μ : K),
      (M.map (aeval y).toRingHom).mulVec (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) =
        μ • (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) →
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M).charpoly.eval₂ (aeval y).toRingHom μ = 0 := by
    intro M μ hM
    rw [Matrix.charpoly_reindex, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    exact AddMulMatrices.eval_charpoly_eq_zero _ _ hu μ hM
  have hC₁ := AddMulMatrices.bounded_companion V hVn.2
  have hC₂ := AddMulMatrices.bounded_companion W hWn.2
  have hz := AddMulMatrices.bounded_zero (σ := τ) n
  refine ⟨V.natDegree * W.natDegree,
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (AddMulMatrices.kronSum (AddMulMatrices.companion V) (AddMulMatrices.companion W)),
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (AddMulMatrices.kronProd (AddMulMatrices.companion V) (AddMulMatrices.companion W)),
    ?_, fun i j => ⟨?_, ?_⟩,
    hroot _ _ (AddMulMatrices.kronSum_mulVec _ _ _ _ _ α β h₁ h₂),
    hroot _ _ (AddMulMatrices.kronProd_mulVec _ _ _ _ _ α β h₁ h₂)⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hVn.1 hWn.1
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AddMulMatrices.kronSum]
    refine AddMulMatrices.bounded_mono (g := n + 1) (by omega) (AddMulMatrices.bounded_add ?_ ?_)
    · split_ifs
      · exact hC₁ _ _
      · exact hz
    · split_ifs
      · exact hC₂ _ _
      · exact hz
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AddMulMatrices.kronProd]
    rw [two_mul]
    exact AddMulMatrices.bounded_mul (hC₁ _ _) (hC₂ _ _)

end AbcNumberFields.V.EffectiveHeightInequalities.Size
