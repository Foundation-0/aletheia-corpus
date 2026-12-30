module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace AbcFoundations.ScalarExt
open PP PP.Sub FiniteLengthSystem
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem act_blockDiagonal {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => act W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = act W t fun i => x (i, j) := by
  funext k
  simp [act_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem pi_map {M : PP.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.pi fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi.2 fun j => ⟨_, mem_pi.1 hx j, (act_blockDiagonal t x j).symm⟩
  · choose x hx e using fun j => mem_map.1 (mem_pi.1 hy j)
    exact ⟨fun p => x p.2 p.1, mem_pi.2 hx, funext fun p =>
      (congrFun (act_blockDiagonal t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem pi_map_kron_le {M : PP.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.pi fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pi.2 fun j' => ?_
  have e : (fun i => act M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [act_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (mem_pi.1 hx j)

theorem pi_map_kron {M : PP.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.pi fun _ : J' => A := by
  refine le_antisymm (pi_map_kron_le P A) ?_
  rw [← Sub.map_one (Sub.pi fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← map_map]
  exact map_mono _ (pi_map_kron_le Q A)

omit [Fintype κ] [Fintype J] in
theorem selection_mul (f : κ → ι) (t : Matrix ι J R) : sel R f * t = t.submatrix f id := selectionMatrix_mul₂ f t

omit [Fintype ι] [Fintype J] in
theorem mul_selection (t : Matrix J κ R) (e : κ ≃ ι) : t * sel R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [sel]
  · simp [sel, ← e.symm_apply_eq, h.symm]

theorem length_map_of_split_injection {M : FiniteLengthSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : lg (A.map t : M.Sub κ) = lg A := by
  rw [length_eq_map_add_ker t A, ker_eq_bot h, inf_bot_eq, length_bot₂, add_zero]

theorem length_map_selection_equiv {M : FiniteLengthSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : lg (A.map (sel R e) : M.Sub κ) = lg A := by
  classical
  refine length_map_of_split_injection (s := sel R e.symm) ?_ A
  rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm, sel_id_eq_one]
end Blocks

section Reg
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def regularRepMatrix₂ (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem regularRepMatrix_apply (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    regularRepMatrix₂ b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem regularRepMatrix_algebraMap (b : Module.Basis n K F) (t : Matrix κ ι K) :
    regularRepMatrix₂ b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [regularRepMatrix₂, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : FiniteLengthSystem.{u} K}

theorem regularRepMatrix_conj [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    regularRepMatrix₂ c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * regularRepMatrix₂ c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [regularRepMatrix₂, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem length_regularMatrix_basis_indep (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    lg (M := M) ((Sub.pi fun _ : m => A).map (regularRepMatrix₂ c t)) = lg (M := M) ((Sub.pi fun _ : m' => A).map (regularRepMatrix₂ c' t)) := by
  classical
  rw [regularRepMatrix_conj c c', ← map_map, ← map_map, pi_map_kron (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine length_map_of_split_injection (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem length_regularMatrix_smulTower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    lg (M := M) ((Sub.pi fun _ : n × m => A).map (regularRepMatrix₂ (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * lg (M := M) ((Sub.pi fun _ : n => A).map (regularRepMatrix₂ b t)) := by
  have hA : (Sub.pi fun _ : n × m => A).map (sel K (Equiv.prodAssoc ι n m)) =
      Sub.pi fun _ : m => Sub.pi fun _ : n => A := by
    refine Sub.ext fun y => mem_map_selection_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_pi.2 fun j => mem_pi.2 fun l => mem_pi.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, mem_pi.2 fun p => mem_pi.1 (mem_pi.1 hy p.2) p.1, rfl⟩
  have ht : sel K (Equiv.prodAssoc κ n m) * regularRepMatrix₂ (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => regularRepMatrix₂ b t) * sel K (Equiv.prodAssoc ι n m) := by
    rw [selection_mul, mul_selection]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [regularRepMatrix₂, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← length_map_selection_equiv (Equiv.prodAssoc κ n m), map_map, ht, ← map_map, hA, pi_map, length_pi₂]
  simp

theorem length_regularMatrix_tower (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * lg (M := M) ((Sub.pi fun _ : m => A).map (regularRepMatrix₂ c (t.map φ))) =
      Fintype.card m * lg (M := M) ((Sub.pi fun _ : n => A).map (regularRepMatrix₂ b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [length_regularMatrix_basis_indep c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (length_regularMatrix_smulTower b d t A)

theorem pi_map_regularRepMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.pi fun _ : n => Sub.pi U).map (regularRepMatrix₂ b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.col (fun r => regularRepMatrix₂ b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.pi fun p : ι × n => U p.1).map (sel K (Equiv.prodAssoc Unit ι n)) =
      Sub.pi fun _ : n => Sub.pi U := by
    refine Sub.ext fun y => mem_map_selection_iff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_pi.2 fun l => mem_pi.2 fun i => mem_pi.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, mem_pi.2 fun p => mem_pi.1 (mem_pi.1 hy p.2) p.1, rfl⟩
  rw [iSup_col, ← hU, map_map, mul_selection]
  rfl
end Reg

end AbcFoundations.ScalarExt
