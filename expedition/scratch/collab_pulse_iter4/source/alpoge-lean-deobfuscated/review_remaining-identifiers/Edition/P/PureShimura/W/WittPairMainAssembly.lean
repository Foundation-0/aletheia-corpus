/- Reading edition
Combines several hypotheses on fiber witnesses, parallel transport, gauge normal forms and
period coordinates to derive a main statement whose exact content depends on undefined
predicates.
-/

import P.PureShimura.F.FrobeniusIteratesAndLevelTranslations
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.T.TransportPackageFromTopInputs
import P.PureShimura.L.LargePrimeQuantifierCombinators
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex PreservesIntegralityOnKernel BoxTagIndex SchemeClass)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N d k : ℕ} {α β : SquareMatrix D.n ℚ} {y y' : Vec2 D.n ℝ} {E E' : EnvironmentMatrix e}
  {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
section
variable {a a' : LevelStructure2 e L} {ξ baseHom2 Γ}
variable (output : boundedFiberWitnesses) {φ : a.R →+* a.R} (l : normProduct.Lift a φ) {x : a.R →+* e.W}
include output l
end
variable {a a' : LevelStructure2 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : IsBoundedIsogeny D D p e.δ ∧ PreservesIntegralityOnKernel e.w D e.δ) (m : a ∈ e.𝒜 3) (l : normProduct.Lift a φ)
  (f : normProduct.isWeightTriangular (e.Φ a φ))
include h3 hδ m l f
variable (hBranch6 : PureShimura2.E.SourceSlot D) (m' : a' ∈ e.𝒜 3)
include hBranch6 m'
omit h3 hδ m l f hBranch6 m' in
theorem witt_pair_main_of_inputs (output : boundedFiberWitnesses) (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (quasiperiodic_lift_properties_of_inputs : QuasiperiodicLiftProperties2) (algebraic_of_fiber_relation : QuasiperiodicLiftFromTaggedIndex) : TaggedIndexHeightBounds := fun D 𝒞 g s => by
  obtain ⟨c1, _, mem_roots_map_of_eval_eq_zero⟩ := mem_roots_map_of_eval_eq_zero D 𝒞 g s
  obtain ⟨c2, -, quasiperiodic_lift_properties_of_inputs⟩ := quasiperiodic_lift_properties_of_inputs D 𝒞 g s
  obtain ⟨firstBound, -, algebraic_of_fiber_relation⟩ := algebraic_of_fiber_relation D 𝒞 g s
  obtain ⟨hRefined, -, K⟩ := forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight (Witness.core_structure_of_uniqueness ty nat hgZero2)) D 𝒞 g s
  refine ⟨c1 + c2 + firstBound + hRefined, by omega, fun p _ e u l N α hAlpha => ?_⟩
  have c := Nat.coprime_one_left p
  have one : SubmoduleModel D p 1 := ⟨1, c, absoluteHeight_self⟩
  replace K : Witness.KeyAssumptions p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, hFProp, -⟩, mem_roots_map_of_eval_eq_zero⟩ := mem_roots_map_of_eval_eq_zero p e u (by omega)
  replace quasiperiodic_lift_properties_of_inputs := quasiperiodic_lift_properties_of_inputs p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, hOrbitAux, -⟩ := id hAlpha
  replace algebraic_of_fiber_relation := algebraic_of_fiber_relation p e u (by omega) N α D.y₀ 1 1 α hAlpha one one (by simp) hα 1 c
  have hBranch6 := (model_bound_of_growth_and_coordinates D _ s e.hundred_le_lam).1
  obtain ⟨-, P, -, hLocProp, -⟩ := output.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.approxData.cover 1 (translateWitt 1 D.y₀) c (by rw [rational_action_one]; exact inChart_of_onChart o₁)
  obtain ⟨φ₀, l₀⟩ := Witness.exists_frobeniusLift e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.approxData.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.approxData.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c absoluteHeight_self u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.approxData.cover 1 (translateWitt α (translateWitt 1 D.y₀)) c (by rw [rational_action_one]; exact inChart_of_onChart hOrbitAux)
  obtain ⟨φ₁, l₁⟩ := Witness.exists_frobeniusLift e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := algebraic_of_fiber_relation a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, baseHom2, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.approxData.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← hSqrtLe4, RingHom.comp_apply, ← weightMinor_map]
    exact ((quasiperiodic_lift_properties_of_inputs a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, hZCompJ, rfl, rfl, t⟩ := algebraic_of_fiber_relation a m a' m' ξ baseHom2 E E' o o'
  obtain ⟨extensionWitness, hExtensionCond, cm, -, off, -⟩ := quasiperiodic_lift_properties_of_inputs a m a' m' N _ U x x' Γ fa
  have hIotaCompZCompJ : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp hZCompJ
  obtain ⟨_, _, v, t'⟩ := off _ hIotaCompZCompJ
  obtain ⟨w, ε, k, hWCond, hEpsilonCond, -, hKSpec⟩ := mem_roots_map_of_eval_eq_zero 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => iota_injective2 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := comp_frobenius_and_symplectic output l K m f fun G b => lowerTriangular_of_commutesWithCalc hWCond.1 hEpsilonCond (diagonal_isWeightLowerTriangular _) (hKSpec G b)
  obtain ⟨h', b'⟩ := comp_frobenius_and_symplectic output l' K m' f' (x := z.comp x') fun G b' => weightLowerTriangular_of_mul_right (isWeightTriangular_map hExtensionCond z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (det_unit_and_eq_inv_mul_vec q t1 t).ne_zero (((complexEmbedding2 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P hLocProp b b') ▸ isWeightTriangular_mul (isWeightTriangular_map (isWeightTriangular_map hExtensionCond z) _) (isWeightTriangular_map (triangular_iff.1 f) _))
  exact ⟨complex_rho_grade_one_blocks hBranch6 t t' v, complex_rho_grade_two_blocks K.hp.2 hFProp.del m l f hBranch6 m' (congruentMod_of_eqv fact_prime ev) t fun r k => by
    have := map_val9 (e.ι.comp z) U.j x x' Γ r
    rw [hIotaCompZCompJ] at this
    rw [← this, eq_zero_of_dvd_all_pow U.pad fun i => extensionWitness i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    hComp10 K.hp.2 hFProp.del m l f hBranch6 m' output l' f' t h h' (cm _ _ z _ _ P hLocProp b b')⟩
end PureShimura2.FrobeniusChartsAndTransfer.DualNumberAndFrobeniusLifts
