/- Reading edition
Defines diagonal symmetric matrices with corner entry a and doubled weights, proves their
algebraic rules, and computes rational spans, complexifications and dimensions of the
corner-plus-torus subspaces used for mixed extensions.
-/

import P.MixedShimura.J.JacobiPointsAndSpecialSetModel

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def fiberDiagonal {R : Type} [Field R] (a : R) (w : Fin n → R) : ReducedFourVertexData (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem torusDiag_isSymm (a : R) (w : Fin n → R) : (fiberDiagonal a w).IsSymm := isSymm_diagonal _
theorem fiber_diagonal_add (a a' : R) (w w' : Fin n → R) : fiberDiagonal a w + fiberDiagonal a' w' = fiberDiagonal (a + a') (w + w') := by
  rw [fiberDiagonal, fiberDiagonal, fiberDiagonal, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem smul_fiber_diagonal (t a : R) (w : Fin n → R) : t • fiberDiagonal a w = fiberDiagonal (t * a) (t • w) := by
  rw [fiberDiagonal, fiberDiagonal, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem smul_single_eq_torusDiag (t : R) : t • (single 0 0 1 : ReducedFourVertexData (n + 1) R) = fiberDiagonal t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [fiberDiagonal, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem map_fiber_diagonal {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (fiberDiagonal a w).map f = fiberDiagonal (f a) fun j => f (w j) := by
  rw [fiberDiagonal, fiberDiagonal, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem torusDiag_apply_ne (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : fiberDiagonal a w i j = 0 := diagonal_apply_ne _ h
theorem eq_torusDiag_of_offDiag_zero [CharZero R] {s : ReducedFourVertexData (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = fiberDiagonal (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [fiberDiagonal, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, torusDiag_apply_ne _ _ e]
theorem eq_firstCol_of_succ_cols_zero {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = firstColumnMatrix n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem exists_pairing_eq_torusDiag (p q : SymplecticIndex g → R) : ∃ t, scaledBoxBudget (firstColumnMatrix n p) (firstColumnMatrix n q) = fiberDiagonal t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [scaledBoxBudget, Matrix.mul_assoc, Matrix.mul_assoc, mul_colEmbed (J (Fin g) R) p, mul_colEmbed (J (Fin g) R) q, colEmbed_transpose_mul, colEmbed_transpose_mul, ← sub_smul,
      smul_single_eq_torusDiag]⟩
variable (R) in
def firstColLinear (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := firstColumnMatrix n
  map_add' := colEmbed_add
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [firstColumnMatrix]
variable (R) in
def fiberDiagonalLinearMap (n : ℕ) : (Fin n → R) →ₗ[R] ReducedFourVertexData (n + 1) R where
  toFun := fiberDiagonal 0
  map_add' w w' := by rw [fiber_diagonal_add, add_zero]
  map_smul' t w := by rw [smul_fiber_diagonal, mul_zero]; rfl
theorem mem_span_single_sup_map_iff {L : Submodule R (Fin n → R)} {s : ReducedFourVertexData (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : ReducedFourVertexData (n + 1) R)} ⊔ L.map (fiberDiagonalLinearMap R n) ↔ ∃ w ∈ L, ∃ a, s = fiberDiagonal a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : ReducedFourVertexData (n + 1) R) + fiberDiagonalLinearMap R n w = fiberDiagonal a w := fun a w => by
    rw [smul_single_eq_torusDiag]
    exact (fiber_diagonal_add a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem rationalSpanOver_span (s : Set (Matrix μ ν ℚ)) :
    baseChangeSubmodule R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem rationalSpanOver_sup (U V : Submodule ℚ (Matrix μ ν ℚ)) : baseChangeSubmodule R (U ⊔ V) = baseChangeSubmodule R U ⊔ baseChangeSubmodule R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], rationalSpanOver_span,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem rationalSpanOver_map_linear {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    baseChangeSubmodule R (B.map f) = (spanOver2 R (B : Set (ι → ℚ))).map f' := by
  rw [baseChangeSubmodule, spanOver2, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem rationalSpanOver_cornerLine : baseChangeSubmodule R (hENondegenerate2 n) = Submodule.span R {(single 0 0 1 : ReducedFourVertexData (n + 1) R)} := by
  rw [hENondegenerate2, rationalSpanOver_span, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem mem_spanOver_top {ι : Type} [Fintype ι] (x : ι → R) : x ∈ spanOver2 R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def fiberDiagonalSubspace (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := hENondegenerate2 n ⊔ L.map (fiberDiagonalLinearMap ℚ n)
theorem mem_torusSubspace_iff {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ fiberDiagonalSubspace L ↔ ∃ w ∈ L, ∃ a, s = fiberDiagonal a w := mem_span_single_sup_map_iff
theorem mem_complex_torusSubspace_iff {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ baseChangeSubmodule ℂ (fiberDiagonalSubspace L) ↔ ∃ w ∈ spanOver2 ℂ (L : Set (Fin n → ℚ)), ∃ a, s = fiberDiagonal a w := by
  rw [fiberDiagonalSubspace, rationalSpanOver_sup, rationalSpanOver_cornerLine, rationalSpanOver_map_linear (fiberDiagonalLinearMap ℚ n) (fiberDiagonalLinearMap ℂ n) fun b =>
    (map_fiber_diagonal (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => fiberDiagonal a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact mem_span_single_sup_map_iff
theorem mem_real_firstColSpan_iff {B : Submodule ℚ (SymplecticIndex g → ℚ)} {v} :
    v ∈ baseChangeSubmodule ℝ (B.map (firstColLinear ℚ (SymplecticIndex g) n)) ↔ ∃ x ∈ spanOver2 ℝ (B : Set (SymplecticIndex g → ℚ)), firstColumnMatrix n x = v := by
  rw [rationalSpanOver_map_linear (firstColLinear ℚ (SymplecticIndex g) n) (firstColLinear ℝ (SymplecticIndex g) n) fun b => colEmbed_map _ Rat.cast_zero b]
  rfl
theorem is_split_of_invariant_submodule {𝔥 : Lie g} (h : IsSymplecticLieSubalgebra 𝔥) {B : Submodule ℚ (SymplecticIndex g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : IsSplitGadget 𝔥 (B.map (firstColLinear ℚ (SymplecticIndex g) n)) (fiberDiagonalSubspace L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := mem_torusSubspace_iff.1 hS
    exact torusDiag_isSymm a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (mul_colEmbed a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact mem_torusSubspace_iff.2 ⟨0, zero_mem L, exists_pairing_eq_torusDiag b b'⟩
theorem finrank_firstColSpan_top : Module.finrank ℚ ((⊤ : Submodule ℚ (SymplecticIndex g → ℚ)).map (firstColLinear ℚ (SymplecticIndex g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := firstColLinear ℚ (SymplecticIndex g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem finrank_torusSubspace_top : Module.finrank ℚ (fiberDiagonalSubspace (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : fiberDiagonalSubspace (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [mem_torusSubspace_iff]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, eq_torusDiag_of_offDiag_zero fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem exists_int_shift_logDiag_exp (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, size2 (fun j => hIdem4 (u j)) = fiberDiagonal 0 u + fiberDiagonal 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [fiber_diagonal_add, add_zero, size2, fiberDiagonal]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [hIdem4, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem ex_eq_of_integer_shift (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : CoordinateFamily (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (pairIndicator o j : ℂ)) ⬝ᵥ (s + fiberDiagonal 0 fun j => (k j : ℂ)) *ᵥ (fun j => (pairIndicator o j : ℂ)) / 2) =
      ex ((fun j => (pairIndicator o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (pairIndicator o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (pairIndicator o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [pairIndicator]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [pairIndicator, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (fiberDiagonal 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [fiberDiagonal, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end MixedShimura2.ProjectiveTransfer
