/- Reading edition
Expresses multiplication in a function field basis via trace tables, defines weighted
generator sums and the subalgebra they span, and proves unique polynomial coordinates
through linear independence of powers times basis elements.
-/

module

public import P.Consequences.R.RegularDifferentialsFromTraceDuality
public import P.Consequences.T.TraceDualityByClearingDenominators
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace BasisCoordinateAlgebra

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K)

theorem aeval_t_eq_algebraMap_gen (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_basis_dual_eq_table2 (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [TraceDualCriterion.trace_pull_out_aeval, mul_comm (𝓑.dual a), 𝓑.deltaBound]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem basis_mul_dual_expansion (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← TraceToDifferentialBasis.sum_trace_smul_dual_eq 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, trace_basis_dual_eq_table2]

theorem trace_basis_eq_table_sum (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [aeval_t_eq_algebraMap_gen 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem sum_basis_mul_dual_eq_one2 : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← TraceToDifferentialBasis.sum_trace_smul_dual_eq 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← TraceToDifferentialBasis.sum_trace_smul_dual_eq 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, trace_basis_eq_table_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => trace_basis_dual_eq_table2 𝓑 l l j

end Dual

section PrimePowerCombination

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : IntegralBasisData k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def weightedGeneratorSum (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def productCoordinates (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem map_aeval_eq_aeval_map3 (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem weightedGeneratorSum_add (a b : Fin (𝓑.m + 1) → L[X]) : weightedGeneratorSum 𝓑 φ (a + b) = weightedGeneratorSum 𝓑 φ a + weightedGeneratorSum 𝓑 φ b := by
  simp [weightedGeneratorSum, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem weightedGeneratorSum_C_mul (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    weightedGeneratorSum 𝓑 φ (fun l => C c * a l) = algebraMap L A c * weightedGeneratorSum 𝓑 φ a := by
  simp [weightedGeneratorSum, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem weightedGeneratorSum_single (q : L[X]) :
    weightedGeneratorSum 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [weightedGeneratorSum, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.atZero]

omit [Algebra k L] [IsScalarTower k L A] in
theorem weightedGeneratorSum_const (c : L) :
    weightedGeneratorSum 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [weightedGeneratorSum_single, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem basis_eval_sub (a b : Fin (𝓑.m + 1) → L[X]) : weightedGeneratorSum 𝓑 φ (a - b) = weightedGeneratorSum 𝓑 φ a - weightedGeneratorSum 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← weightedGeneratorSum_add, sub_add_cancel]

theorem basis_eval_mul_basis_eval (a b : Fin (𝓑.m + 1) → L[X]) :
    weightedGeneratorSum 𝓑 φ a * weightedGeneratorSum 𝓑 φ b = weightedGeneratorSum 𝓑 φ (productCoordinates 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : weightedGeneratorSum 𝓑 φ (productCoordinates 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [weightedGeneratorSum, productCoordinates, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, weightedGeneratorSum, weightedGeneratorSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end PrimePowerCombination

section AuxiliaryLemmas6

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

omit [DecidableEq ι] in
theorem linearIndependent_pow_mul_basis (𝓑 : IntegralBasisData k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (TraceToDifferentialBasis.gen_powers_linearIndependent 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem weightedGeneratorSum_eq_zero {a : Fin (𝓑.m + 1) → P.L[X]} (h : weightedGeneratorSum 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((linearIndependent_pow_mul_basis 𝓑 N).comp e e.injective)
  have hLinIndep : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : weightedGeneratorSum 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, weightedGeneratorSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 hLinIndep (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem weightedGeneratorSum_injective {a b : Fin (𝓑.m + 1) → P.L[X]} (h : weightedGeneratorSum 𝓑 Y.y a = weightedGeneratorSum 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (weightedGeneratorSum_eq_zero Y (by rw [basis_eval_sub, h, sub_self]))

theorem aeval_coord_ne_zero {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (weightedGeneratorSum_eq_zero Y (by rw [weightedGeneratorSum_single]; exact h)) 0
  simp at this
  exact hq this

def coordinateSubalgebra : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, weightedGeneratorSum 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨productCoordinates 𝓑 a b, (basis_eval_mul_basis_eval 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, weightedGeneratorSum_add 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, weightedGeneratorSum_const 𝓑 Y.y c⟩

theorem mem_coordinateSubalgebra {f : Y.E} : f ∈ coordinateSubalgebra Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], weightedGeneratorSum 𝓑 Y.y a = f := Iff.rfl

def polynomialCoordinates (f : coordinateSubalgebra Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem weightedGeneratorSum_restrictCoordinates (f : coordinateSubalgebra Y) : weightedGeneratorSum 𝓑 Y.y (polynomialCoordinates Y f) = f := Classical.choose_spec f.2

theorem polynomial_coordinates_eq_of_basis_eval {f : coordinateSubalgebra Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : weightedGeneratorSum 𝓑 Y.y a = f) : polynomialCoordinates Y f = a :=
  weightedGeneratorSum_injective Y ((weightedGeneratorSum_restrictCoordinates Y f).trans h.symm)

theorem aeval_mem (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ coordinateSubalgebra Y := ⟨_, weightedGeneratorSum_single 𝓑 Y.y q⟩

theorem basis_mem_coordinateSubalgebra (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ coordinateSubalgebra Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [weightedGeneratorSum, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end AuxiliaryLemmas6

end BasisCoordinateAlgebra
end ArithmeticResults.Curves2
