import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem regular_castM {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    regular b (intCastMatrix₂ S t) = intCastMatrix₂ R (amplify n t) := by
  ext k i
  simp only [regular, amplify, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem regular_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : regular b (t * s) = regular b t * regular b s := by
  ext k i
  simp only [regular, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem regular_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    regular b (t + t') = regular b t + regular b t' := by
  ext k i
  simp [regular]

omit [Fintype n] in
theorem amplify_sel (f : κ → ι) : amplify n (sel ℤ f) = sel ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, sel, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem amplify_smul_one [DecidableEq ι] (q : ℤ) : amplify n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem repr_coe_of_eq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem regular_toField {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    regular b (toField t) = intCastMatrix₂ ℚ (regular ω t) := by
  ext k i
  simp only [regular, toField, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← repr_coe_of_eq b_eq]
  rfl

end AbcNumberFields.DegreeFree
