/- Reading edition
Vectorizes matrices to rewrite Kronecker and Sylvester operators, then constructs integral
intertwining projections between two Lie representations and integral dual bases for the
centralizer algebra over a subring of ℚ.
-/

import P.PureShimura.K.KillingDualBasesForLieRepresentations
import P.PureShimura.T.TraceDualBasesOfMatrixAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.FactorNormBound
open Matrix PureShimura2.L BinaryPolynomial2
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {Γ : Subring ℚ}

def lowerUnit {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem kronecker_mulVec_vec2 {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ lowerUnit T = lowerUnit (A * T * Bᵀ) := funext fun p => by
  simp only [lowerUnit, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem vec_transpose_dot_eq_trace {K : Type} [Field K] (S T : Matrix ι ι K) : lowerUnit Sᵀ ⬝ᵥ lowerUnit T = (S * T).trace := by
  simp only [lowerUnit, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem vec_injective {K : Type} [Field K] {S T : Matrix ι ι K} (h : lowerUnit S = lowerUnit T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem smul_mem_matrix {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem mulVec_mem3 {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem single_mem (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem blockProjectionMatrix {N : ℕ} (h : D.PrimePowerOrbitLocalSpec U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, KillingProjectionData U p (killingMatrix2 D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : SquareMatrix D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • matrixCentralizer (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, matrixCentralizer, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z := fun x hx z => by
    rw [killing_symm, killing_symm x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show matrixCentralizer (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [matrixCentralizer, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (killing_det_ne_zero D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x := by
    rw [killing_symm, ← a _ (m x), killing_symm, a _ (m _), killing_symm, a _ hx, killing_symm]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def kroneckerDiff {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem sylvester_mulVec_vec {K : Type} [Field K] (A B T : Matrix ι ι K) : kroneckerDiff A B *ᵥ lowerUnit T = lowerUnit (A * T - T * B) := by
  rw [kroneckerDiff, sub_mulVec, kronecker_mulVec_vec2, kronecker_mulVec_vec2]; simp; rfl
theorem ext_of_mulVec_vec {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ lowerUnit T = B *ᵥ lowerUnit T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem vec_sub {K : Type} [Field K] (S T : Matrix ι ι K) : lowerUnit S - lowerUnit T = lowerUnit (S - T) := rfl
theorem sylvester_transpose {K : Type} [Field K] (A B : Matrix ι ι K) : (kroneckerDiff A B)ᵀ = kroneckerDiff Aᵀ Bᵀ := by
  rw [kroneckerDiff, kroneckerDiff, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure IntegralRepresentationData (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (Γ : Subring ℚ) (ρ : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ project2 U, (guardedPhi ρ ℝ x)ᵀ * Q = -(Q * guardedPhi ρ ℝ (twistMatrix D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem cellsFromWires (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (t : D.IsMinimalLie U y)
    {N : ℕ} (h : D.PrimePowerOrbitLocalSpec U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (killingMatrix2 D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ combinedFactorialBound D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : IntegralRepresentationData y U Γ ρ₁) (r₂ : IntegralRepresentationData y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := blockProjectionMatrix h u
  obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D U y t.1).2.2.1
  obtain ⟨Q₁, hQOneProp, hQOneDiv⟩ := r₁.q
  obtain ⟨Q₂, hQTwoProp, hQTwoDiv⟩ := r₂.q
  let X : Vec2 D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => kroneckerDiff (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [kroneckerDiff, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [kroneckerDiff, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have hXEq : ∀ x, X x = kroneckerDiff (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have hGuardedX : ∀ x, guardedPhi X ℝ x = kroneckerDiff (guardedPhi ρ₂ ℝ x) (guardedPhi ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply, hXEq, kroneckerDiff, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have hXMem : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (mulVec_mem3 p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (mulVec_mem3 p1 hx) _ _))
  obtain ⟨π, hPiSpec, hPiMem, hPiEq⟩ := exists_integral_projection_onto_kernel (X := X) fx t ((minLie D U y).2 t).2.1 a1 (fun x e => by
      have := mem_realSpan_centralizer_iff.1 a2 x e
      rw [ad_mul_vec_antisymm, neg_eq_zero, ad_sub, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => ext_of_mulVec_vec fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [hXEq, sylvester_mulVec_vec, vec_sub, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (hQTwoProp.kronecker hQOneProp.inv) (fun x e => ext_of_mulVec_vec fun T => by
      have s : Q₁ᵀ = Q₁ := hQOneProp.1
      have i : IsUnit Q₁.det := hQOneProp.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (guardedPhi ρ₁ ℝ x)ᵀ = -(guardedPhi ρ₁ ℝ (twistMatrix D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (guardedPhi ρ₁ ℝ x)ᵀ i, hQOneDiv x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hGuardedX, hGuardedX, sylvester_transpose, kronecker_mulVec_vec2, sylvester_mulVec_vec, sylvester_mulVec_vec, kronecker_mulVec_vec2, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, hQTwoDiv x e]
      refine congrArg lowerUnit (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨hXMem _ (single_mem j), hXMem _ (mulVec_mem3 k (single_mem j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ lowerUnit T) (a, b)
            map_add' := fun S T => vec_injective (mulVec_add π (lowerUnit S) (lowerUnit T))
            map_smul' := fun c T => vec_injective (mulVec_smul π c (lowerUnit T)) }, fun T => ⟨fun m a b => mulVec_mem3 hPiSpec (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (vec_injective ((sylvester_mulVec_vec _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (lowerUnit T) (X x) π).trans (by rw [hPiMem x e, zero_mulVec]; rfl)
  · refine (vec_transpose_dot_eq_trace ψ _).symm.trans (((dotProduct_mulVec _ π (lowerUnit T)).trans ?_).trans (vec_transpose_dot_eq_trace ψ T))
    rw [hPiEq _ fun x f => by
      rw [← mulVec_transpose, hXEq, sylvester_transpose, sylvester_mulVec_vec, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem exists_traceDualBasisPair_mem {ρ : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (one_le_I_two : i * i = -1) (alpha_add_three_le_two_pow_I_two : ∀ x ∈ U, i * ρ x = ρ x * i)
    (hiMem5 : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, IsTraceDualBasisPair B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, one_le_I_two, mul_assoc, mul_assoc, one_le_I_two]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← alpha_add_three_le_two_pow_I_two x e, mul_assoc, mul_assoc, mul_assoc, alpha_add_three_le_two_pow_I_two x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have hTraceE : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, one_le_I_two, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have hESingle : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact smul_mem_matrix u (sub_mem k (mul_mem hiMem5 (mul_mem k hiMem5)))
  exact ⟨_, _, dualPair_of_traceProjection (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, hTraceE c k, sub_self])) hTraceE, fun j => ⟨hESingle _ _, hESingle _ _⟩⟩

theorem mean2 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : IsTraceDualBasisPair B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (periodVector3 : w ∈ B) (cube_apply_eq_zero : ∀ a ∈ B, a * w = w * a) (hInverse10 : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.lieCenter o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← cube_apply_eq_zero a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.trace_averaged_mul_central (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, cube_apply_eq_zero a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w periodVector3, mul_assoc _ w, hInverse10, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 periodVector3), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev localIntegers (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem inv_natCast_mem_padicSubring {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ localIntegers l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem mem_matrix_of_inv_den_mem (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end PureShimura2.HasPermutationExpansion.FactorNormBound
