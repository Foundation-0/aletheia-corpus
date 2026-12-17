/- Reading edition
Extracts a bounded symplectic basis of a nondegenerate subspace from a monotone family
closed under transvection-like steps, and selects rows of a rational matrix with
invertible Gram determinant.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.E
open Matrix Submodule

theorem exists_symplectic_basis_of_nondegenerate2 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (s : ∀ u v, B u v = -B v u)
    (Z : ℕ → Set V) (hZMono : Monotone Z)
    (st : ∀ j, ∀ x ∈ Z j, ∀ y ∈ Z j, (B y x)⁻¹ • y ∈ Z (j + 1) ∧ ∀ u ∈ Z j, u + B x u • y - B y u • x ∈ Z (j + 1))
    (d j : ℕ) (U : Submodule ℚ V) (l : Module.finrank ℚ U ≤ d) (sp : U ≤ span ℚ (U ∩ Z j))
    (h : ∀ v ∈ U, (∀ u ∈ U, B u v = 0) → v = 0) : ∃ g ≤ d, ∃ b : Fin g ⊕ Fin g → V, (∀ i, b i ∈ U ∧ b i ∈ Z (j + 2 * d)) ∧
      (∀ i j, B (b i) (b j) = J (Fin g) ℚ i j) ∧ ∀ v ∈ U, (∀ i, B (b i) v = 0) → v = 0 := by
  induction d generalizing j U with
  | zero => exact ⟨0, le_rfl, isEmptyElim, isEmptyElim, isEmptyElim, fun v m _ => (finrank_eq_zero.1 (Nat.le_zero.1 l)).le m⟩
  | succ d ih => ?_
  have s0 : ∀ u, B u u = 0 := fun u => by linarith [s u u]
  by_cases z : ∀ v ∈ U, v ∈ Z j → v = 0
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim, fun v m _ => (span_eq_bot.2 fun x q => z x q.1 q.2).le (sp m)⟩
  push Not at z
  obtain ⟨x, hXMem, hXZ, x0⟩ := z
  obtain ⟨y, my, zy, e⟩ : ∃ y ∈ U, y ∈ Z (j + 1) ∧ B y x = 1 := by
    by_contra! c
    refine x0 (h x hXMem fun u m => (span_le (p := LinearMap.ker (B.flip x))).2 (fun u m => by_contra fun q =>
      c _ (U.smul_mem (B u x)⁻¹ m.1) (st j x hXZ u m.2).1 ?_) (sp m))
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ q
  have e' : B x y = -1 := by rw [s, e]
  have p : ∀ u ∈ U, u + B x u • y - B y u • x ∈ U ⊓ (LinearMap.ker (B x) ⊓ LinearMap.ker (B y)) := fun u mu =>
    ⟨sub_mem (add_mem mu (U.smul_mem _ my)) (U.smul_mem _ hXMem), by simp [s0, e'], by simp [s0, e]⟩
  obtain ⟨g, hConj, b, hScaledLe, hTagCapacity, hFirstCard⟩ := ih (j + 2) (U ⊓ (LinearMap.ker (B x) ⊓ LinearMap.ker (B y)))
    (Nat.le_of_lt_succ (lt_of_lt_of_le (finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun q => one_ne_zero (e.symm.trans (q.ge hXMem).2.2))) l))
    (fun v m => by
      have := (span_le (p := comap (LinearMap.id + (B x).smulRight y - (B y).smulRight x) (span ℚ _))).2 (fun u q =>
        subset_span (Set.mem_inter (p u q.1) ((st _ x (hZMono j.le_succ hXZ) y zy).2 u (hZMono j.le_succ q.2)))) (sp m.1)
      simpa [show B x v = 0 from m.2.1, show B y v = 0 from m.2.2] using this)
    fun v m q => h v m.1 fun u mu => by simpa [show B x v = 0 from m.2.1, show B y v = 0 from m.2.2] using q _ (p u mu)
  have c1 : ∀ i, B x (b i) = 0 := fun i => (hScaledLe i).1.2.1
  have c2 : ∀ i, B y (b i) = 0 := fun i => (hScaledLe i).1.2.2
  refine ⟨g + 1, by omega, Sum.elim (Fin.cons x fun i => b (.inl i)) (Fin.cons y fun i => b (.inr i)), ?_, ?_,
    fun v m q => hFirstCard v ⟨m, q (.inl 0), q (.inr 0)⟩ ?_⟩
  · rintro (i | i) <;> refine Fin.cases ?_ (fun i => ⟨(hScaledLe _).1.1, hZMono (by omega) (hScaledLe _).2⟩) i
    exacts [⟨hXMem, hZMono (by omega) hXZ⟩, ⟨my, hZMono (by omega) zy⟩]
  · rintro (i | i) (j | j) <;> refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [J, s0, e, e', c1, c2, s (b _) x, s (b _) y, hTagCapacity, one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro (i | i)
    exacts [q (.inl i.succ), q (.inr i.succ)]
theorem exists_row_submatrix_with_same_kernel {ι σ : Type} [Fintype σ] (M : Matrix ι σ ℚ) : ∃ m ≤ Fintype.card σ, ∃ p : Fin m → ι,
    IsUnit (M.submatrix p id * (M.submatrix p id)ᵀ).det ∧ ∀ x, M.submatrix p id *ᵥ x = 0 ↔ M *ᵥ x = 0 := by
  obtain ⟨v, a, b, c⟩ := exists_fun_fin_finrank_span_eq ℚ (Set.range M.row)
  choose p hp using a
  obtain rfl : (M.submatrix p id).row = v := funext hp
  refine ⟨_, (finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℚ).le, p, (isUnit_iff_isUnit_det _).1
    (PosDef.mul_conjTranspose_self _ (vecMul_injective_iff.2 c)).isUnit, fun x => ⟨fun h => funext fun i => ?_, fun h => funext fun i => congrFun h _⟩⟩
  exact (span_le (p := LinearMap.ker ((dotProductBilin ℚ ℚ).flip x))).2 (Set.range_subset_iff.2 (congrFun h)) (b.ge (subset_span ⟨i, rfl⟩))

end ShimuraComponentBounds.E
