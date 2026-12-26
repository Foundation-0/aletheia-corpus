/- Reading edition
Combines local norm estimates with the product formula to bound partial products and
heights of integral vectors, and derives a weighted exterior coordinate estimate.
-/

import P.ExplicitBounds.C.CompoundMatricesAndBoundedAnnihilators
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2.FiltrationPlaceBounds
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem infinite_norm_nonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem finite_norm_nonneg (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem infinite_place_apply_le_infinite_norm (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm2 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem finite_place_apply_le_finite_norm (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem finite_mul_support_finite_norm2 {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm2 v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hWitness
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hWitness
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_place_apply_le_finite_norm v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem finite_place_le_one_of_is_integral4 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem infinite_place_le_house2 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finite_norm_le_one_of_integral (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finiteNorm2 v x ≤ 1 :=
  Real.iSup_le (fun i => finite_place_le_one_of_is_integral4 v (hx i)) zero_le_one

theorem prod_pow_mult_le_pow_finrank {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem exists_common_finprod_support {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm2 v x) = ∏ v ∈ F, finiteNorm2 v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := finite_mul_support_finite_norm2 hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v hWitness => by simp [hWitness], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hWitness => by simp [hWitness]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hWitness => by simp [hWitness]

open Classical in
theorem partial_norm_prod_le_scalar_height {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm2 w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm2 v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeMultiplicativeHeight x) := by
  classical
  obtain ⟨F, hSubset18, hFProp, hProdEq11⟩ := exists_common_finprod_support hx hy B
  have hP := prod_abs_eq_one hy
  rw [hFProp, ← Finset.prod_sdiff hSubset18, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeMultiplicativeHeight x = ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) * ∏ w ∈ A, infiniteNorm2 w x ^ w.mult) *
      ((∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, finiteNorm2 v x) := by
    rw [relativeMultiplicativeHeight, hProdEq11, Finset.prod_sdiff hSubset18, Finset.prod_sdiff (Finset.subset_univ A)]
  have hComplProdLe : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm2 v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
      (Finset.prod_nonneg fun v _ => finite_norm_nonneg v x)
  have hProdANonneg : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have hProdCNonneg : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm2 v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hComplProdLe hProdANonneg) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg hProdCNonneg hX2) hProdANonneg)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x
      = ((∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm2 w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm2 v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infinite_norm_singleton_one (w : InfinitePlace K) : infiniteNorm2 w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm2]

theorem finite_norm_singleton_one (v : FinitePlace K) : finiteNorm2 v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm2]

theorem height_singleton_one : relativeMultiplicativeHeight (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeMultiplicativeHeight, infinite_norm_singleton_one, finite_norm_singleton_one]

open Classical in
theorem one_le_partial_prod_of_integral {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := partial_norm_prod_le_scalar_height (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [infinite_norm_singleton_one, mul_one]; exact hinf w)
    (fun v => by rw [finite_norm_singleton_one]; exact finite_place_le_one_of_is_integral4 v hzi) A B
  simpa [infinite_norm_singleton_one, finite_norm_singleton_one, height_singleton_one] using h

theorem height_le_partial_prod_of_integral {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeMultiplicativeHeight x ≤ (∏ w, infiniteNorm2 w x ^ w.mult) * ∏ v ∈ B, finiteNorm2 v x := by
  classical
  obtain ⟨F, hSubset18, -, hProdEq11⟩ := exists_common_finprod_support hx one_ne_zero B
  rw [relativeMultiplicativeHeight, hProdEq11, ← Finset.prod_sdiff hSubset18]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
  calc (∏ v ∈ F \ B, finiteNorm2 v x) * ∏ v ∈ B, finiteNorm2 v x ≤ 1 * ∏ v ∈ B, finiteNorm2 v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finite_norm_nonneg v x)
          fun v _ => finite_norm_le_one_of_integral v hxi) (Finset.prod_nonneg fun v _ => finite_norm_nonneg v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem weighted_wedge_coordinate_bound {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hWitness : HasFiniteSumBound v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : wedge2 (initialFamily x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, selectedWedge L J ⬝ᵥ wedge2 (initialFamily x k hk) = 0 →
      selectedWedge L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      selectedWedge L (fun a => f (minorIndices n k J a)) ⬝ᵥ wedge2 (initialFamily x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((compoundMatrix k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (selectedWedge L (fun a => f (minorIndices n k J a)) ⬝ᵥ wedge2 (initialFamily x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (minorIndices n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with hBDef
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hLiftEq
  set ω := wedge2 (initialFamily x k hk) with hExpDef
  set Y := ⨆ l, v (y l) with hYDef
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have hYBound : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [hBDef, hLiftEq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, selectedWedge L (fun a => f (minorIndices n k J a)) ⬝ᵥ ω = (compoundMatrix k B *ᵥ ω) J :=
    fun J => (compound_mulVec_eq_wedge_dotProduct L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (minorIndices n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have hProdPos : ∀ J : Fin (n.choose k), 0 < ∏ b, β (minorIndices n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have hFilterEq : (Finset.univ.filter fun J : Fin (n.choose k) => (compoundMatrix k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (eq_zero_of_compound_mulVec_eq_zero hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, hJMin⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (minorIndices n k J b)) hFilterEq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ hJMin
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((compoundMatrix k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [compound_mulVec_eq_wedge_dotProduct, dotProduct]
    have h := hWitness (Fin (n.choose k))
      (fun I' => selectedWedge L (fun a => f (minorIndices n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (hYBound I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := abs_det_le_factorial_bound_mul_prod hWitness
          (Matrix.of fun a b => L (f (minorIndices n k J b)) (minorIndices n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [selectedWedge, wedge2] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have hENonneg : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set boundConst := (κ k.factorial * E ^ k * ((∏ a, β (minorIndices n k I a))⁻¹ * (∏ b, α (minorIndices n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with hT0
  have hBoundNonneg : 0 ≤ boundConst :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
      (mul_nonneg (inv_nonneg.mpr (hProdPos I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have hTermLe : ∀ J, v (compoundMatrix k (adjugate (B * X)) I J * (compoundMatrix k B *ᵥ y) J) ≤ boundConst := by
    intro J
    by_cases hIndexJ : (compoundMatrix k B *ᵥ ω) J = 0
    · have h0 : (compoundMatrix k B *ᵥ y) J = 0 := by
        rw [compound_mulVec_eq_wedge_dotProduct]
        exact hy _ (by rw [hθ]; exact hIndexJ)
      rw [h0, mul_zero, map_zero]
      exact hBoundNonneg
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
          (mul_nonneg (inv_nonneg.mpr (hProdPos I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (abs_compound_adjugate_entry_le hWitness hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (hProdPos I).le)) (mul_nonneg (hκ _) (pow_nonneg hENonneg _))
      exact inv_anti₀ (hPα J₀) (hJMin J hIndexJ)
  have hδ : B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I =
      ∑ J, compoundMatrix k (adjugate (B * X)) I J * (compoundMatrix k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (det_pow_smul_compound_adjugate k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * boundConst := by
    rw [hδ]
    simpa [Fintype.card_fin] using hWitness (Fin (n.choose k)) _ boundConst hBoundNonneg hTermLe
  have hMinorLe : v ((compoundMatrix k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (minorIndices n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [hExpDef, ← (compound_matrix_action_laws K n k B B).2.2 (initialFamily x k hk)]
    exact abs_det_le_factorial_bound_mul_prod hWitness _ (fun a => α (minorIndices n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [initialFamily] using hG _ _)
  have hAlphaNe := (hPα J₀).ne'
  have hBetaNe := (hProdPos I).ne'
  calc v B.det ^ k * v ((compoundMatrix k (adjugate X) *ᵥ y) I) *
        v (selectedWedge L (fun a => f (minorIndices n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (compoundMatrix k (adjugate X) *ᵥ y) I) * v ((compoundMatrix k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * boundConst) *
        (κ k.factorial * ((∏ a, α (minorIndices n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum hMinorLe (v.nonneg _) (mul_nonneg (hκ _) hBoundNonneg)
    _ = _ := by
        rw [hT0, hE]
        field_simp
        ring

end ArithBounds.SubspaceTheorem2.FiltrationPlaceBounds
