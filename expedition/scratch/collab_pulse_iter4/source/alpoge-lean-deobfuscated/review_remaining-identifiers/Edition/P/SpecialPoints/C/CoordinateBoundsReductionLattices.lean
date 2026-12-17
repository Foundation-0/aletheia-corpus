/- Reading edition
Defines entrywise power bounds for real vectors and proves bounds on dot products,
quadratic forms and lattice vectors after congruence reduction, plus small integer bases
for orthogonal complements.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.B.BoundedIntegerLatticeKernelBases
import P.PureShimura.C.CongruenceIntertwiningBoxSpans

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Submodule
open PureShimura2.W (IsReduced2)
open scoped PureShimura2.N.NilpotentOrbitDegeneration

def HasCoordinatePowerBound (b : ℝ) (i : ℕ) {n : ℕ} (v : Vec2 n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : Datum2}
theorem det_eq_sum_vandermonde_div (l : (n : ℝ) ≤ b) {u v : Vec2 n ℝ} (p : HasCoordinatePowerBound b i u) (q : HasCoordinatePowerBound b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have exists_injective_family_of_distinct_fibers := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg exists_injective_family_of_distinct_fibers _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg exists_injective_family_of_distinct_fibers _)))
theorem hDegBound7 (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : Vec2 D.n ℝ} (p : HasCoordinatePowerBound b 4 x) (q : HasCoordinatePowerBound b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, HasCoordinatePowerBound b 6 (ad D.L ℝ x i) := fun i j => by
    have := det_eq_sum_vandermonde_div l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, HasCoordinatePowerBound b 4 (killingMatrix2 D.L ℝ i) := fun i j => by
    have := det_eq_sum_vandermonde_div l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => det_eq_sum_vandermonde_div (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [killingMatrix2, trace, mul_apply, dotProduct] using this
  have h : HasCoordinatePowerBound b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => det_eq_sum_vandermonde_div (j := 8) l (a i) fun j => det_eq_sum_vandermonde_div l (a j) q
  have w : HasCoordinatePowerBound b 17 (twistMatrix D.L x *ᵥ v) := fun i => by
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (add_bound (i := 16) t ((q i).trans (pow_le_pow_of_le6 t (by norm_num))) ((abs_add_le _ _).trans (add_bound t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L x *ᵥ v)).trans (det_eq_sum_vandermonde_div (j := 22) l q fun i => det_eq_sum_vandermonde_div l (k i) w)
end
variable {D : Datum2} {b i j : ℕ} {x : Vec2 D.n ℝ}
theorem lexKey {P : IntGL D.n} (r : D.IntegralChangeOfBasis P (1 / b) x) (h : IsReduced2 D (b ^ i) x) (exists_injective_family_of_distinct_fibers : (0 : ℝ) < b) (m : Vec2 D.n ℤ)
    (q : 𝐐[D, x] (frameZeroSet (P.1 *ᵥ m)) (frameZeroSet (P.1 *ᵥ m)) ≤ b ^ j) : HasCoordinatePowerBound b (i + j + 2) (frameZeroSet m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : Vec2 D.n ℤ, frameZeroSet m ⬝ᵥ ((hgZero2 ℝ P)ᵀ * D.twistedKillingForm x * hgZero2 ℝ P) *ᵥ frameZeroSet m = frameZeroSet (P.1 *ᵥ m) ⬝ᵥ D.twistedKillingForm x *ᵥ frameZeroSet (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, castVec_mulVec2]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show frameZeroSet (Pi.single k 1 : Vec2 D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * frameZeroSet m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 exists_injective_family_of_distinct_fibers).le).trans
      ((c2 (frameZeroSet m)).trans ((e m).trans_le ((PureShimura2.N.NilpotentOrbitDegeneration.mk_eq_of_eventuallyEq x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 exists_injective_family_of_distinct_fibers).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ exists_injective_family_of_distinct_fibers] at h3 h4
  have h5 : |frameZeroSet m k| ≤ frameZeroSet m k ^ 2 := by rw [castIntVec_apply, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have hMulBound := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at hMulBound
  calc _ ≤ 1 * frameZeroSet m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * frameZeroSet m k ^ 2 := mul_le_mul_of_nonneg_right hMulBound (sq_nonneg _)
    _ = b ^ i * b * (χ k * frameZeroSet m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem exists_congruence_transform_bounded_coords (r : fundamentalDomainReach D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → Vec2 D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (frameZeroSet (v s)) (frameZeroSet (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => frameZeroSet (v s))) :
    ∃ δ ∈ D.level2 3, ∀ s, HasCoordinatePowerBound b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (frameZeroSet (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, act2 δ x] (frameZeroSet (δ.1 *ᵥ v s)) (frameZeroSet (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [castVec_mulVec2]; exact (hodge_form_aut_invariant (congruence_has_family_property d).1 x _ _).trans_le (q s)
  have h : IsReduced2 D (b ^ ((j + 1) * b)) (act2 δ x) := ModularFunctionBounds.SameWeightHeightLe.squareThickening (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (hgZero2 ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show hgZero2 ℝ δ *ᵥ frameZeroSet (v s) ∈ ModularFunctionBounds.SameWeightHeightLe.BoxRow D _ _ from castVec_mulVec2 δ.1 (v s) ▸ ⟨castIntVec_mem_lattice _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, castVec_mulVec2]
  exact det_eq_sum_vandermonde_div (Nat.cast_le.2 l) (u := hgZero2 ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (lexKey r h (by linarith) _ (e ▸ q' s))
theorem tensor2 {n M R : ℕ} (𝓜 : Set (Vec2 n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → Vec2 n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * matrixCentralizer (a j) i = 0) ∧
      ∀ x : Vec2 n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : Vec2 n ℚ, x = ∑ j, c j • matrixCentralizer (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.AuxiliaryGaloisFields.nsmul_eq_zero_of_mem_kernel 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [matrixCentralizer]
      exact_mod_cast q j k m u
    · simp [matrixCentralizer]
  have : K.AuxiliaryGaloisFields.finalCost Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.AuxiliaryGaloisFields.finalCost]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.AuxiliaryGaloisFields.finalCost, matrixCentralizer, Finset.sum_apply, ite_apply]

end PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
