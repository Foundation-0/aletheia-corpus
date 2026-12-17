/- Reading edition
Tracks height bounds for rational matrices through products, sums, traces and
pseudoinverses, producing bounded dual bases, bounded inverses of commuting elements, and
lattice membership of scaled algebra elements.
-/

import P.PureShimura.P.PositiveInvolutionLatticeEstimates
import P.SpecialPoints.R.RationalHeightArithmetic
import P.PureShimura.D.DenominatorAndTraceBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset
open PureShimuraBounds2 (HeightAtMost2)
open PureShimuraBounds2.B (tracedHeight matrixTracedHeight heightAtMost_mono)
open GrowthBounds (ScaleAtLeast65536 E le_E_of_le)
open scoped Pointwise
def PseudoInverseHeightBound : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ScaleAtLeast65536 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, HeightAtMost2 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, HeightAtMost2 (E 1 R) (G i j)
def EntriesBounded {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, HeightAtMost2 (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem EntriesBounded.mono {x : Matrix α β ℚ} (h : EntriesBounded k Q x) (e : k ≤ l := by omega) : EntriesBounded l Q x := fun i j => heightAtMost_mono (h i j) (GrowthBounds.E_mono_index e Q)
theorem EntriesBounded.smooth_hypersurfaces_result {x : Matrix α β ℚ} (h : EntriesBounded k Q x) : matrixTracedHeight 0 (E k Q) x := fun i j => .pairSub (h i j) le_rfl
theorem smallCols.evaluation_eq_and_mem_of_height_bounds {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : smallCols U b b') (h' : smallCols U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem smallCols.sum_eq2 {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : smallCols U b b') (h' : smallCols U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.evaluation_eq_and_mem_of_height_bounds h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem span_pow_eq_adjoin (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (induction_pow (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (diagonal_equalizer_stable S (by simp [Module.finrank_matrix]))
variable (g : ScaleAtLeast65536 Q)
include g
theorem exponent_arith_bound {x : Matrix α β ℚ} {j : ℕ} (h : matrixTracedHeight j (E k Q) x) (e : j ≤ 99 := by omega) : EntriesBounded (k + 1) Q x := fun i j => (h i j).heightAtMost_E_succ g e
theorem mul_rect [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : EntriesBounded k Q x) (v : EntriesBounded k Q y) :
    EntriesBounded (k + 1) Q (x * y) := exponent_arith_bound g (matrixTracedHeight.mul (g.E k) (le_E_of_le k c) u.smooth_hypersurfaces_result v.smooth_hypersurfaces_result)
theorem sum4 {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, EntriesBounded k Q (f i)) : EntriesBounded (k + 1) Q (∑ i, f i) :=
  exponent_arith_bound g (matrixTracedHeight.sum2 (g.E k) (le_E_of_le k ((Fintype.card_fin r).trans_le c)) fun i => (u i).smooth_hypersurfaces_result)
theorem one6 [DecidableEq α] : EntriesBounded (k + 1) Q (1 : Matrix α α ℚ) := exponent_arith_bound g (matrixTracedHeight.one2 (j := 0))
theorem exists_generalized_inverse2 (lin : PseudoInverseHeightBound) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : EntriesBounded k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ EntriesBounded (k + 1) Q G := lin _ _ _ A (g.E k) (le_E_of_le k c) (le_E_of_le k d) h
variable (hnSqLe : n * n ≤ Q)
include hnSqLe
omit g in
theorem dist_sq_le_of_segment : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans hnSqLe)
theorem mul15 {x y : M n ℚ} (u : EntriesBounded k Q x) (v : EntriesBounded k Q y) : EntriesBounded (k + 1) Q (x * y) := mul_rect g (dist_sq_le_of_segment hnSqLe) u v
theorem hStepError {x : M n ℚ} (u : EntriesBounded k Q x) : HeightAtMost2 (E (k + 1) Q) x.trace :=
  (tracedHeight.sum2 (g.E k) (.pairSub (le_E_of_le k (dist_sq_le_of_segment hnSqLe))) fun i => u.smooth_hypersurfaces_result i i).heightAtMost_E_succ g
theorem dyadicScale (h : ∀ s ∈ S, EntriesBounded 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), EntriesBounded 2 Q x := fun x p i j => heightAtMost_mono
  ((induction_pow (P := fun j x => matrixTracedHeight (4 * j) Q x) matrixTracedHeight.one2 (fun _ _ _ r p => matrixTracedHeight.mul g (dist_sq_le_of_segment hnSqLe) p (r.elim (fun e => e ▸ matrixTracedHeight.one2) fun e =>
    (h _ e).smooth_hypersurfaces_result.mono (Nat.zero_le _))) _ x p i j).outputMatrix g) ((GrowthBounds.tower_mono_height (by omega) Q).trans (GrowthBounds.ultrafilterProd g hnSqLe))
variable (lin : PseudoInverseHeightBound)
include lin
theorem exists_dual_basis_bounded {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : Nondegenerate3 U) (h : ∀ x ∈ T, EntriesBounded k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, smallCols U b b' ∧ ∀ i, b i ∈ T ∧ EntriesBounded (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using hnSqLe), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := exists_generalized_inverse2 g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => hStepError g hnSqLe (mul15 g hnSqLe (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, sum4 g l fun j => exponent_arith_bound g (matrixTracedHeight.smul (g2.smooth_hypersurfaces_result i j) ((h _ (m j)).mono (l := k + 3)).smooth_hypersurfaces_result)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem exists_bounded_dual_basis (nd : Nondegenerate3 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, EntriesBounded 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    smallCols (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ EntriesBounded 7 Q (b i) ∧ EntriesBounded 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := exists_dual_basis_bounded g hnSqLe lin (span_pow_eq_adjoin S) nd (dyadicScale g hnSqLe h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (dyadicScale g hnSqLe h _ (p i).1).mono, (p i).2⟩⟩
theorem exists_bounded_commuting_inverse (f : IsTrivialOn ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : smallCols (B a).toSubmodule b b') (p : ∀ i, EntriesBounded 7 Q (b i) ∧ EntriesBounded 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ EntriesBounded 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, hDecomp⟩ := f.nu2
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.evaluation_eq_and_mem_of_height_bounds h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.sum_eq2 h, e] at n1
  obtain ⟨G, g1, g2⟩ := exists_generalized_inverse2 g lin (dist_sq_le_of_segment hnSqLe) (dist_sq_le_of_segment hnSqLe) (sum4 g l fun k => mul15 g hnSqLe (sum4 g l fun i =>
    mul15 g hnSqLe (mul15 g hnSqLe (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, hDecomp, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem pow_smul_mem_lattice (le : Algebra.adjoin ℚ S ≤ B a) (nd : Nondegenerate3 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, EntriesBounded 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : EntriesBounded 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := exists_bounded_dual_basis g hnSqLe lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := factorial_smul_rat_int_of_den_le ((hStepError g hnSqLe (mul15 g hnSqLe (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((le_E_of_le 17 hnSqLe).trans_lt l)))
  have := (induction_pow (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem mem_span_bounded {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, EntriesBounded 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ EntriesBounded 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, EntriesBounded 1 Q (single i j 1 : M n ℚ) := fun i j => exponent_arith_bound g (j := 0) fun _ _ => tracedHeight.ite6 _ tracedHeight.one2
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := exists_generalized_inverse2 g lin c' (by simpa using hnSqLe) (A := A) (k := 3) (hA ▸ fun i p =>
    exponent_arith_bound g (matrixTracedHeight.sub2 (mul15 g hnSqLe (h _).mono (o _ _)).smooth_hypersurfaces_result (mul15 g hnSqLe (o _ _) (h _).mono).smooth_hypersurfaces_result) (by omega) _ _)
  have a3 : EntriesBounded 4 Q A := hA ▸ fun i p => (exponent_arith_bound g (matrixTracedHeight.sub2 (mul15 g hnSqLe (h _).mono (o _ _)).smooth_hypersurfaces_result (mul15 g hnSqLe (o _ _) (h _).mono).smooth_hypersurfaces_result)).mono
    (by omega) _ _
  have hCentralizerIff : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (hCentralizerIff x).1 p, mulVec_zero, sub_zero]
  have hDegreeSix : EntriesBounded 6 Q P := hP ▸ exponent_arith_bound g (matrixTracedHeight.sub2 matrixTracedHeight.one2 (mul_rect g c' g2 a3).smooth_hypersurfaces_result)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hCentralizerIff _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => hDegreeSix _ _⟩)

end PureShimura2.CommutantLifting
