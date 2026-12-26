/- Reading edition
Records 2×2 SL2 entry identities and diagonal torus actions, then uses jet constraints at
nodes to show divisibility, local regularity, affine compatible matrices, and coprime
triangular factorizations over rational functions.
-/

module
public import P.PrimeCoordinates.D.DegreeCompatibleSLTwoActions
public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.PrimeCoordinates.J.JetPairsAndDiagonalScoreRigidity

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem sl2_mul_apply (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sl2_inv_entries : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem inv_diagonalTorus_mul_entries (j : Fin 2) :
    ((diagonalTorus t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diagonalTorus t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (diagonalTorus t)
  rw [sl2_mul_apply, sl2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diagonalTorus]
theorem mul_inv_diagonalTorus_entries (i : Fin 2) :
    (g * (diagonalTorus t)⁻¹) i 0 = t * g i 0 ∧ (g * (diagonalTorus t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (diagonalTorus t)
  rw [sl2_mul_apply, sl2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diagonalTorus, mul_comm]
end Entries

theorem finiteVanishingProduct_eq_nodePoly_sq : finiteVanishingProduct n Finset.univ (fun v => (b v : OnePoint K)) = nodePoly b n * nodePoly b n := by
  rw [finiteVanishingProduct, nodePoly, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem node_pow_dvd_of_jets {D : ℕ} {x y : K[X]} (h : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((weylOrUnipotent (l v))⁻¹ 1 0) * x + C ((weylOrUnipotent (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ targetPolynomial (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := sl2_inv_entries (weylOrUnipotent (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show weylOrUnipotent (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show weylOrUnipotent (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [targetPolynomial]
  | coe w =>
    convert key using 1
    rw [show weylOrUnipotent (w : OnePoint K) 1 0 = w from rfl, show weylOrUnipotent (w : OnePoint K) 0 0 = 1 from rfl]
    simp [targetPolynomial]
    ring

private theorem mem_localRing_of_mul_eq {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * polyToRatFunc q = polyToRatFunc p) : r ∈ CoordPolynomial (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (algebraMap_ne_zero2 fun e => hq (by simp [e])) h]
  exact div_mem_regularSubalgebra p hq

theorem matrixRegularAt_node_of_jets (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = polyToRatFunc (x j) / polyToRatFunc (nodePoly b n)) (h₁ : ∀ j, g 1 j = polyToRatFunc (y j) / polyToRatFunc (nodePoly b n)) (v : Fin k) :
    matrixRegularAt (b v : OnePoint K) ((constantLift (weylOrUnipotent (l v)) * diagonalTorus (xSubCPowUnit (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := nodePoly_factor_at n hb v
  have hRightBaseQNeZero : polyToRatFunc q ≠ 0 := algebraMap_ne_zero2 fun e => hq (by simp [e])
  have hP' : polyToRatFunc (nodePoly b n) = wittVariables (b v) ^ n v * polyToRatFunc q := by rw [hP, map_mul, map_pow, algebraMap_X_sub_C]
  have row : ∀ i j, ((constantLift (weylOrUnipotent (l v)))⁻¹ * g) i j =
      polyToRatFunc (C ((weylOrUnipotent (l v))⁻¹ i 0) * x j + C ((weylOrUnipotent (l v))⁻¹ i 1) * y j) /
        polyToRatFunc (nodePoly b n) := fun i j => by
    rw [sl2_mul_apply, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [matrixRegularAt, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine mem_localRing_of_mul_eq (C ((weylOrUnipotent (l v))⁻¹ 0 0) * x j + C ((weylOrUnipotent (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (inv_diagonalTorus_mul_entries _ _ j).1, row, hP']
    simp only [xSubCPowUnit, Units.val_mk0]
    field_simp [xSubC_ne_zero]
  · obtain ⟨r, hr⟩ := node_pow_dvd_of_jets (h j) v
    refine mem_localRing_of_mul_eq r hq ?_
    rw [mul_assoc, (inv_diagonalTorus_mul_entries _ _ j).2, row, hP', hr, map_mul, map_pow, algebraMap_X_sub_C]
    simp only [xSubCPowUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [xSubC_ne_zero]
    ring

theorem exists_affineCompatible_of_jets (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteVanishingProduct n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, AffineCompatible b (fun v => weylOrUnipotent (l v)) n G g ∧ g 0 0 = polyToRatFunc x / polyToRatFunc (nodePoly b n) ∧ g 1 0 = polyToRatFunc y / polyToRatFunc (nodePoly b n) := by
  have hP := algebraMap_ne_zero2 (nodePoly_ne_zero b n)
  have hDetOne5 : polyToRatFunc x * polyToRatFunc y' - polyToRatFunc x' * polyToRatFunc y = polyToRatFunc (nodePoly b n) * polyToRatFunc (nodePoly b n) := by
    rw [← map_mul polyToRatFunc (nodePoly b n), ← finiteVanishingProduct_eq_nodePoly_sq, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![polyToRatFunc x / polyToRatFunc (nodePoly b n), polyToRatFunc x' / polyToRatFunc (nodePoly b n);
      polyToRatFunc y / polyToRatFunc (nodePoly b n), polyToRatFunc y' / polyToRatFunc (nodePoly b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, hDetOne5,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = polyToRatFunc (![x, x'] j) / polyToRatFunc (nodePoly b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = polyToRatFunc (![y, y'] j) / polyToRatFunc (nodePoly b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := natDegree_nodePoly b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, matrixRegularAt_node_of_jets hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (diagonalTorus (xPowUnit K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact div_mem_regularSubalgebra _ (eval_nodePoly_ne_zero n hs)
  · simp only [matrixRegularAt, Fin.forall_fin_two, mul_inv_diagonalTorus_entries, h₀, h₁, xPowUnit, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact X_zpow_mul_div_mem_infty _ (nodePoly_ne_zero b n) (by simp; omega)

theorem exists_model_for_weighted_support {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem exists_triangular_factorization {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : polyToRatFunc f * g 1 0 = polyToRatFunc f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, RegularAt3 (s : OnePoint K) ((g * (diagonalTorus t * upperUnipotent β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalTorus t * upperUnipotent β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have hRightBaseBezout : polyToRatFunc a * polyToRatFunc f + polyToRatFunc c * polyToRatFunc f' = 1 := by simpa using congrArg polyToRatFunc hac
  have hDetOne5 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = polyToRatFunc a * g 0 0 + polyToRatFunc c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = polyToRatFunc f * ℓ := by linear_combination (-g 0 0) * hRightBaseBezout - polyToRatFunc c * h - polyToRatFunc f * hℓ
  have e₁ : g 1 0 = polyToRatFunc f' * ℓ := by linear_combination (-g 1 0) * hRightBaseBezout + polyToRatFunc a * h - polyToRatFunc f' * hℓ
  have hEllNeZero : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at hDetOne5
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hEllNeZero
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (diagonalTorus (Units.mk0 ℓ hEllNeZero) * upperUnipotent β)) i j = polyToRatFunc (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, sl2_mul_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [diagonalTorus, upperUnipotent]
    · linear_combination ℓ⁻¹ * e₀ + polyToRatFunc f * hinv
    · linear_combination (-(g 0 0) * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1)) * hinv - polyToRatFunc c * hDetOne5
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + polyToRatFunc f' * hinv
    · linear_combination (-(g 1 0) * (polyToRatFunc a * g 0 1 + polyToRatFunc c * g 1 1)) * hinv + polyToRatFunc a * hDetOne5
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ hEllNeZero, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨mem_regularSubalgebra_iff.1 (algebraMap_mem_regularSubalgebra s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
