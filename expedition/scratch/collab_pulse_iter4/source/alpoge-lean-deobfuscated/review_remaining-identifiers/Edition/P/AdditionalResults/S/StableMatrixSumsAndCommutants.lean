/- Reading edition
Encodes sums of reduced representation matrices as a stable subgroup of a power and uses
blockwise commutation to derive a bounded commutant condition.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.CommutantBoundFromPowerSubgroups
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem pow_rho (L : TorsionPoints2.LatticeRepresentationData Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem pow_j (L : TorsionPoints2.LatticeRepresentationData Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : TorsionPoints2.ProfiniteIntegers →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp TorsionPoints2.ProfiniteIntegers.subtype

theorem reduceMod_eq_map (n : ℕ+) {κ μ : Type} (u : Matrix κ μ TorsionPoints2.ProfiniteIntegers) : TorsionPoints2.reduceMod4 n u = u.map (ev n) := rfl

theorem reduceMod_mul7 (n : ℕ+) (a b : Matrix ι ι TorsionPoints2.ProfiniteIntegers) : TorsionPoints2.reduceMod4 n (a * b) = TorsionPoints2.reduceMod4 n a * TorsionPoints2.reduceMod4 n b := by
  rw [reduceMod_eq_map, reduceMod_eq_map, reduceMod_eq_map, Matrix.map_mul]

theorem reduce_matrix_one (n : ℕ+) : TorsionPoints2.reduceMod4 n (1 : Matrix ι ι TorsionPoints2.ProfiniteIntegers) = 1 := by
  rw [reduceMod_eq_map, Matrix.map_one _ (map_zero _) (map_one _)]

theorem reduce_block_diagonal (n : ℕ+) (a : Matrix ι ι TorsionPoints2.ProfiniteIntegers) :
    TorsionPoints2.reduceMod4 n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => TorsionPoints2.reduceMod4 n a := by
  rw [reduceMod_eq_map, reduceMod_eq_map, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem submatrix_mul_block_diagonal (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem submatrix_block_diagonal_mul (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem block_mem_hom_of_pow (L : TorsionPoints2.LatticeRepresentationData Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ TorsionPoints2.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ TorsionPoints2.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [pow_j, submatrix_mul_block_diagonal, submatrix_block_diagonal_mul] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [pow_rho, submatrix_mul_block_diagonal, submatrix_block_diagonal_mul] at h
    exact h

theorem blockDiagonal_commute (L : TorsionPoints2.LatticeRepresentationData Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ TorsionPoints2.Hom L L ⊤, φ * TorsionPoints2.intMatrixCast4 (ZMod n) u = TorsionPoints2.intMatrixCast4 (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ TorsionPoints2.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * TorsionPoints2.intMatrixCast4 (ZMod n) u =
      TorsionPoints2.intMatrixCast4 (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (block_mem_hom_of_pow L hu k k')) i) i'
  have e1 := congrFun (congrFun (submatrix_block_diagonal_mul (TorsionPoints2.intMatrixCast4 (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (submatrix_mul_block_diagonal (TorsionPoints2.intMatrixCast4 (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def vectorToMatrix (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vector_to_matrix_apply (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : vectorToMatrix n p i k = p (i, k) := rfl

theorem vector_to_matrix_block_mul_vec (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    vectorToMatrix n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * vectorToMatrix n p := by
  ext i k
  simp [vector_to_matrix_apply, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem neg_eq_pred_nsmul (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem matrix_mul_list_sum (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : TorsionPoints2.LatticeRepresentationData Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, vectorToMatrix n p = (l.map fun s => TorsionPoints2.reduceMod4 n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, neg_eq_pred_nsmul]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem diagonal_equalizer_stable (L : TorsionPoints2.LatticeRepresentationData Γ ι) (n : ℕ+) : TorsionPoints2.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [pow_rho, reduce_block_diagonal, vector_to_matrix_block_mul_vec, hl, matrix_mul_list_sum, List.map_map]
  simp [Function.comp_def, map_mul, reduceMod_mul7]

theorem commutant_bound_of_sub (L : TorsionPoints2.LatticeRepresentationData Γ ι) (X : ℕ) (h : TorsionPoints2.Sub (L.pow ι) X) : TorsionPoints2.CommutantGeneratedBound L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (diagonal_equalizer_stable L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : vectorToMatrix n v = 1 := by ext i k; rfl
  have hvMem : v ∈ S L n := ⟨[1], by rw [hv1]; simp [reduce_matrix_one]⟩
  obtain ⟨q, hq⟩ := h2 v hvMem
  have hc := blockDiagonal_commute L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, vector_to_matrix_block_mul_vec, hv1, mul_one]

end TorsionPoints2.P.CommutantBoundFromPowerSubgroups

theorem TorsionPoints2.P.commutant_bound_of_pow_sub : TorsionPoints2.CommutantBoundFromPowerSubgroups := by
  intro Γ ι _ _ _ L X h
  exact TorsionPoints2.P.CommutantBoundFromPowerSubgroups.commutant_bound_of_sub L X h
