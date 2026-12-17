/- Reading edition
Derives a uniform bound statement from a fibre factorization hypothesis by choosing
constants for each dimension up to m and taking their supremum over a finite range.
-/

import P.PureShimura.H.HodgeRepresentationLiftData
import P.PureShimura.T.ThetaPeriodMapFrameworkStatements
import P.PureShimura.P.PolynomialGrowthSymplecticModels
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix SymplecticModel

theorem exists_bounded_choice (hBase44 : SubdataAndModularForms.AuxiliaryPolynomialExistence4) : symplecticPeriodRealization := fun m => by
  choose c hc using exists_symplectic_model_of_degree hBase44 m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 hDepthExpLower h7 hAuxBound hGrowth ⟨Q₀, q0, hDefinable⟩ => ?_⟩
  obtain ⟨g, hgSpec, U, Z, z, k⟩ := hc (degree4 a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 hDepthExpLower h7 hAuxBound hGrowth ⟨Q₀, posDef_iff_isPositiveForm.1 q0, hDefinable.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ Siegel2.siegelProof g, Siegel2.hcLe2 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := uniform_genus_bound_of_auxiliaries (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (posDef_iff_isPositiveForm.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, hgSpec, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 hQCondition hjCondition heCondition hBCondition hLarge => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, hPhiEq, hMulEqOne⟩ := k Q j e B (posDef_iff_isPositiveForm.1 p1) p2 ((eq_neg_of_add_eq_zero_left hQCondition).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := hjCondition i; ⟨a, b, c, d, f, g, h⟩) heCondition hBCondition hLarge
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact hPhiEq, by exact_mod_cast hMulEqOne⟩
end PureShimura2.ModularFunctionBounds
