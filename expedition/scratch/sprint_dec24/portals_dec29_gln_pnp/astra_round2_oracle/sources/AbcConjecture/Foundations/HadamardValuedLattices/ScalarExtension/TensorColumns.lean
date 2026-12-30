module

public import AbcConjecture.Foundations.HadamardValuedLattices.ScalarExtension.RegularRepresentation

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace AbcFoundations.ScalarExt
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n] [DecidableEq n]

def coord (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem coord_tmul (l : K' →ₗ[K] K) (a : K') (w : W) : coord l (a ⊗ₜ[K] w) = l a • w := by simp [coord]

theorem coord_smul (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    coord l (c • y) = coord (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']

def one (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F) (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def form (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K

def ret (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => coord (form b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem form_apply (l : n) (a : K') : form b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_add (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_zero : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem ret_add (y y' : ι → K' ⊗[K] W) : ret b π (y + y') = ret b π y + ret b π y' := by
  funext p
  simp [ret]

omit [Fintype n] [DecidableEq n] in
theorem ret_zero : ret b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [ret]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem inj_eq_sum (x : ι × n → W) : inj K' b x = ∑ l, algebraMap F K' (b l) • one (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, one, TensorProduct.smul_tmul', Algebra.smul_def]

def basisRow (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem act_basisRow [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    act (K' ⊗[K] W) ((basisRow b ι).map (algebraMap F K')) (one K' x) = inj K' b x := by
  funext i
  simp [act_apply, basisRow, one, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]

omit [DecidableEq n] in
theorem sum_repr_tmul (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem inj_act [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (act W (regularRepMatrix₂ b t) x) = act (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, act_apply, regularRepMatrix_apply, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← sum_repr_tmul b (t k _ * _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem coord_form_smul (s : F) (y : K' ⊗[K] W) (l : n) :
    coord (form b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • coord (form b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', coord_tmul, form_apply, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl

theorem ret_act [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    ret b π (act (K' ⊗[K] W) (t.map (algebraMap F K')) y) = act W (regularRepMatrix₂ b t) (ret b π y) := by
  funext p
  simp only [ret, act_apply, map_sum, Matrix.map_apply, coord_form_smul, regularRepMatrix₂, Matrix.of_apply,
    Fintype.sum_prod_type]

theorem ret_inj (h : π 1 = 1) (x : ι × n → W) : ret b π (inj K' b x) = x := by
  funext p
  have e : ∀ s : F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [ret, inj, e, Finsupp.single_apply]

theorem exists_retraction (F K' : Type) [Field F] [Field K'] [Algebra F K'] : ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K') ≠ 0)

omit [DecidableEq n] in
theorem eventually_sum_eq {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) : ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] coord (form b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [coord_tmul, form_apply, sum_repr_tmul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]

omit [DecidableEq n] in
theorem mem_of_forall_ret [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (ret b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => eventually_sum_eq b c (y i)).exists
  have e : ∑ j ∈ s, c j • inj K' b (ret b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end AbcFoundations.ScalarExt
