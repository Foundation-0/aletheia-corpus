/- Reading edition
Verifies the package of basic place facts for number fields, assembling multiplicativity,
inverse compatibility, nonnegativity and the remaining norm and height properties from
individual lemmas.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Arithmetic.N.NormalizedPlaceNormLaws
public import P.Arithmetic.I.IntegerPlaceBoundProperties
public import P.Arithmetic.T.TotalLogarithmicIntegerBound
public import P.Arithmetic.L.LogHeightAsPlaceSum

@[expose] public section

namespace ArithmeticCore.Complete2

theorem product_formula_properties_hold : ProductFormulaProperties := by
  intro F _ _
  exact ⟨fun w x y => ⟨ProductFormulaProperties.norm_mul2 w x y, ProductFormulaProperties.norm_inv2 w x,
      ProductFormulaProperties.norm_nonneg2 w x,
      ProductFormulaProperties.norm_eq_zero_iff2 w x, ProductFormulaProperties.norm_add_le_bound_two_mul_max w x y⟩,
    fun w N N' => ⟨ProductFormulaProperties.one_le_bound2 w N, ProductFormulaProperties.bound_mul w N N',
        ProductFormulaProperties.logNorm_nonneg w,
      ProductFormulaProperties.log_norm_le_log_bound_of_ne_one w N⟩,
    fun _ hx => ⟨ProductFormulaProperties.finite_places_norm_ne_one hx, ProductFormulaProperties.finsum_log_norm_eq_zero hx⟩,
        ProductFormulaProperties.finsum_log_bound,
    fun _ _ _ hx => ProductFormulaProperties.log_height_eq_finsum_log_sup_norm hx⟩

end ArithmeticCore.Complete2
