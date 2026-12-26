/- Reading edition
Shows that polynomial points on curves with suitable function fields have constant
parameter, using derivations and the valuation at infinity on ℚ(X) to force genus zero
otherwise.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements
public import P.Arithmetic.I.IrreducibleFromAbsoluteIrreducible
public import P.Arithmetic.D.DifferentialsRankOneOverCurve
public import P.Arithmetic.C.CurveIsFunctionField
public import P.Arithmetic.L.LogarithmicDerivativeAtPoles
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.FieldTheory.RatFunc.Valuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial IntermediateField

namespace PolynomialParameterConstant

theorem algebraMap_eq_aeval_X (g : ℚ[X]) : algebraMap ℚ[X] (RatFunc ℚ) g = aeval (RatFunc.X : RatFunc ℚ) g := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem adjoin_X_eq_top2 : ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have h : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ := fun g => by
    rw [algebraMap_eq_aeval_X]
    exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ _)
  rw [← RatFunc.num_div_denom f]
  exact div_mem (h _) (h _)

theorem transcendental_X2 : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
  convert RatFunc.transcendental_X (K := ℚ)
  exact Subsingleton.elim _ _

theorem exists_rat_func_derivation_apply_x_eq_one : ∃ δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ), δ RatFunc.X = 1 := by
  have : FiniteDimensional ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ (RatFunc ℚ) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.mpr adjoin_X_eq_top2)
  have hAlg21 := HankelDeterminantsAndCurves.CurveFieldIsOneVar.trdeg_eq_one_of_finite (F := ℚ) RatFunc.X transcendental_X2
  obtain ⟨b, hb⟩ := HankelDeterminantsAndCurves.DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hAlg21 RatFunc.X transcendental_X2
  refine ⟨(b.coord ()).compDer (KaehlerDifferential.D ℚ (RatFunc ℚ)), ?_⟩
  simp [← hb]

variable {δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)}

theorem derivation_polynomial_eq_derivative (hδ : δ RatFunc.X = 1) (g : ℚ[X]) :
    δ (algebraMap ℚ[X] (RatFunc ℚ) g) = algebraMap ℚ[X] (RatFunc ℚ) (derivative g) := by
  rw [algebraMap_eq_aeval_X, Derivation.map_aeval, hδ, smul_eq_mul, mul_one, algebraMap_eq_aeval_X]

theorem derivation_mem_valuation_subring (hδ : δ RatFunc.X = 1) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) {f : RatFunc ℚ} (hf : f ∈ O) : δ f ∈ O := by
  set N := algebraMap ℚ[X] (RatFunc ℚ) f.num
  set D := algebraMap ℚ[X] (RatFunc ℚ) f.denom
  have hD0 : D ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
  have hNumDiv : N / D = f := RatFunc.num_div_denom f
  have hDenomInvMem : D⁻¹ ∈ O := by
    by_contra h
    have hlt : O.valuation D < 1 := by
      have h1 : 1 < O.valuation D⁻¹ := by rw [← not_le, O.valuation_le_one_iff]; exact h
      rwa [O.valuation.one_lt_val_iff (inv_ne_zero hD0), inv_inv] at h1
    have hN : O.valuation N < 1 := by
      have hf1 : O.valuation f ≤ 1 := (O.valuation_le_one_iff f).mpr hf
      have : N = f * D := by rw [← hNumDiv]; field_simp
      rw [this, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hf1) hlt
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have hValLtOne : O.valuation (algebraMap ℚ[X] (RatFunc ℚ) a * N + algebraMap ℚ[X] (RatFunc ℚ) b * D) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO a))) hN
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO b))) hlt
    rw [h1, map_one] at hValLtOne
    exact lt_irrefl _ hValLtOne
  rw [← hNumDiv, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivation_polynomial_eq_derivative hδ,
    derivation_polynomial_eq_derivative hδ]
  exact O.toSubring.mul_mem (O.toSubring.pow_mem hDenomInvMem 2)
    (O.toSubring.sub_mem (O.toSubring.mul_mem (hO _) (hO _)) (O.toSubring.mul_mem (hO _) (hO _)))

theorem exists_polynomial_of_mem_valuation_subrings {F : RatFunc ℚ}
    (hF : ∀ O : ValuationSubring (RatFunc ℚ), (∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) → F ∈ O) :
    ∃ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g = F := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc ℚ) F fun v => ?_
  refine (Valuation.mem_valuationSubring_iff _ _).mp (hF _ fun g => ?_)
  rw [Valuation.mem_valuationSubring_iff, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one g

theorem const_mem_of_polys_mem (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ g : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) g ∈ O) (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ O := by
  have h : algebraMap ℚ (RatFunc ℚ) = (algebraMap ℚ[X] (RatFunc ℚ)).comp C := Subsingleton.elim _ _
  rw [h]
  exact hO _

open Classical in
def inftyValuationSubring : ValuationSubring (RatFunc ℚ) := (RatFunc.inftyValuation ℚ).valuationSubring

open Classical in
theorem mem_infty_iff (f : RatFunc ℚ) : f ∈ inftyValuationSubring ↔ RatFunc.inftyValuation ℚ f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

open Classical in
theorem inv_poly_mem_infty {g : ℚ[X]} (hg : g ≠ 0) : (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ ∈ inftyValuationSubring := by
  rw [mem_infty_iff, map_inv₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hg]
  rw [← WithZero.exp_neg, WithZero.exp_le_one_iff]
  simp

theorem X_not_mem_infty : (RatFunc.X : RatFunc ℚ) ∉ inftyValuationSubring := by
  classical
  rw [mem_infty_iff, RatFunc.inftyValuation.X, WithZero.exp_le_one_iff]
  simp

theorem one_lt_valuation_X : 1 < inftyValuationSubring.valuation (RatFunc.X : RatFunc ℚ) := by
  rw [← not_le, inftyValuationSubring.valuation_le_one_iff]
  exact X_not_mem_infty

theorem not_valuation_poly_lt_one {g : ℚ[X]} (hg : g ≠ 0) :
    ¬ inftyValuationSubring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g) < 1 := by
  have h0 : algebraMap ℚ[X] (RatFunc ℚ) g ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hg
  intro h
  have h1 : 1 < inftyValuationSubring.valuation (algebraMap ℚ[X] (RatFunc ℚ) g)⁻¹ := by
    rwa [inftyValuationSubring.valuation.one_lt_val_iff (inv_ne_zero h0), inv_inv]
  rw [← not_le, inftyValuationSubring.valuation_le_one_iff] at h1
  exact h1 (inv_poly_mem_infty hg)

theorem const_mem_infty (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c ∈ inftyValuationSubring := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := Subsingleton.elim (algebraMap ℚ (RatFunc ℚ))
    (RatFunc.C : ℚ →+* RatFunc ℚ) ▸ rfl
  rw [h, mem_infty_iff, RatFunc.inftyValuation.C _ hc0]

theorem valuation_deriv_lt_one (hδ : δ RatFunc.X = 1) {f : RatFunc ℚ} (hf : f ∈ inftyValuationSubring) :
    inftyValuationSubring.valuation (δ f) < 1 := by
  rcases eq_or_ne f 0 with rfl | hfNeZero2
  · simp
  have hc := const_mem_infty
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hfNeZero2
  have hLogDerivMem : RatFunc.X * δ f / f ∈ inftyValuationSubring := by
    have hsplit : f = aeval RatFunc.X f.num / aeval RatFunc.X f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [algebraMap_eq_aeval_X, algebraMap_eq_aeval_X]
    have hP : aeval (RatFunc.X : RatFunc ℚ) f.num ≠ 0 := by
      rw [← algebraMap_eq_aeval_X]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hnum
    have hQ : aeval (RatFunc.X : RatFunc ℚ) f.denom ≠ 0 := by
      rw [← algebraMap_eq_aeval_X]; exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr f.denom_ne_zero
    have heq : RatFunc.X * δ (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) /
        (aeval RatFunc.X f.num / aeval RatFunc.X f.denom) = RatFunc.X * δ (aeval RatFunc.X f.num) /
          aeval RatFunc.X f.num - RatFunc.X * δ (aeval RatFunc.X f.denom) / aeval RatFunc.X f.denom := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [hsplit, heq]
    exact inftyValuationSubring.toSubring.sub_mem
      (HankelDeterminantsAndCurves.LogDerivativeIntegrality2.log_derivative_mem_at_pole inftyValuationSubring hc δ hδ one_lt_valuation_X hnum)
      (HankelDeterminantsAndCurves.LogDerivativeIntegrality2.log_derivative_mem_at_pole inftyValuationSubring hc δ hδ one_lt_valuation_X f.denom_ne_zero)
  have hXNeZero : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have heq : δ f = (RatFunc.X * δ f / f) * f * RatFunc.X⁻¹ := by field_simp
  have hXInvValLt : inftyValuationSubring.valuation (RatFunc.X : RatFunc ℚ)⁻¹ < 1 :=
    (inftyValuationSubring.valuation.one_lt_val_iff hXNeZero).mp one_lt_valuation_X
  rw [heq, map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hXInvValLt
  exact mul_le_one' ((inftyValuationSubring.valuation_le_one_iff _).mpr hLogDerivMem) ((inftyValuationSubring.valuation_le_one_iff _).mpr hf)

section Embedding
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_adjoin_hom_of_polynomial_substitution {t : F} (ht : Transcendental k t) {p : k[X]} (hp : 0 < p.natDegree) :
    ∃ σ : k⟮t⟯ →+* RatFunc k, ∀ g : k[X], σ (aeval (AdjoinSimple.gen k t) g) =
      algebraMap k[X] (RatFunc k) (eval₂RingHom (algebraMap k k[X]) p g) := by
  let φ : k[X] →+* RatFunc k := (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p)
  have hφ : Function.Injective φ := by
    refine (RatFunc.algebraMap_injective k).comp fun a b hab => ?_
    rw [← sub_eq_zero]
    have h : (a - b).comp p = 0 := by
      rw [comp, ← algebraMap_eq]
      simpa [sub_eq_zero] using hab
    rcases comp_eq_zero_iff.mp h with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hle : nonZeroDivisors k[X] ≤ (nonZeroDivisors (RatFunc k)).comap φ := fun g hg => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff φ hφ).mpr (nonZeroDivisors.ne_zero hg)
  refine ⟨(RatFunc.liftRingHom φ hle).comp (RatFunc.algEquivOfTranscendental t ht).symm.toRingEquiv.toRingHom,
    fun g => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap, φ]

theorem exists_rat_func_hom_of_polynomial_solution (G : k[X][X]) {t y : F} (hM : ArithmeticResults.Curves2.importedIsModel G t y) {p q : k[X]}
    (hp : 0 < p.natDegree) (hpq : G.eval₂ (eval₂RingHom (algebraMap k k[X]) p) q = 0) :
    ∃ ι : F →+* RatFunc k, ι t = algebraMap k[X] (RatFunc k) p := by
  set E := k⟮t⟯
  obtain ⟨σ, hσ⟩ := exists_adjoin_hom_of_polynomial_substitution hM.transcendental hp
  let ψ : k[X] →+* E := (aeval (AdjoinSimple.gen k t)).toRingHom
  have hψ : (algebraMap E F).comp ψ = (aeval t : k[X] →ₐ[k] F).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hPsiInj : Function.Injective ψ := by
    intro a b hab
    have h := congrArg (algebraMap E F) hab
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at h
    exact (transcendental_iff_injective.mp hM.transcendental) h
  have hGMapRoot : aeval y (G.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hψ]
    exact hM.root
  have hn : 0 < Module.finrank E F := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional E F := Module.finite_of_finrank_pos hn
  have hyi : IsIntegral E y := IsIntegral.of_finite E y
  obtain ⟨r, hr⟩ := minpoly.dvd E y hGMapRoot
  have htop : E⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hMinpolyDeg : (minpoly E y).natDegree = G.natDegree := by
    rw [← adjoin.finrank hyi, htop, finrank_top', hM.natDegree_eq]
  have hGMapDegree : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hPsiInj G
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, natDegree_zero] at hGMapDegree
    exact absurd hGMapDegree.symm hM.natDegree_pos.ne'
  have hrDegZero : r.natDegree = 0 := by
    have h := natDegree_mul (minpoly.ne_zero hyi) hr0
    rw [← hr, hGMapDegree, hMinpolyDeg] at h
    omega
  have hrc : r.coeff 0 ≠ 0 := fun h => hr0 (by rw [eq_C_of_natDegree_eq_zero hrDegZero, h, C_0])
  let _ : Algebra E (RatFunc k) := σ.toAlgebra
  have hCompEq : σ.comp ψ = (algebraMap k[X] (RatFunc k)).comp (eval₂RingHom (algebraMap k k[X]) p) :=
    RingHom.ext fun g => hσ g
  have hAevalZero : aeval (algebraMap k[X] (RatFunc k) q) (minpoly E y) = 0 := by
    have h1 : aeval (algebraMap k[X] (RatFunc k) q) (G.map ψ) = 0 := by
      rw [aeval_def, eval₂_map, RingHom.algebraMap_toAlgebra, hCompEq, ← hom_eval₂, hpq, map_zero]
    rw [hr, eq_C_of_natDegree_eq_zero hrDegZero, map_mul, aeval_C, mul_eq_zero] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd ((map_eq_zero_iff _ (algebraMap E (RatFunc k)).injective).mp h) hrc
  have hmem : algebraMap k[X] (RatFunc k) q ∈ (minpoly E y).aroots (RatFunc k) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hyi, hAevalZero⟩
  let τ : E⟮y⟯ →ₐ[E] RatFunc k := (algHomAdjoinIntegralEquiv E hyi).symm ⟨_, hmem⟩
  let ι : F →ₐ[E] RatFunc k := τ.comp ((equivOfEq htop).symm.toAlgHom.comp topEquiv.symm.toAlgHom)
  refine ⟨ι.toRingHom, ?_⟩
  change ι t = _
  rw [← AdjoinSimple.algebraMap_gen k t, ι.commutes, RingHom.algebraMap_toAlgebra]
  have h := hσ X
  rw [aeval_X] at h
  rw [h, coe_eval₂RingHom, eval₂_X]

end Embedding

variable {K : Type} [Field K] [Algebra ℚ K]

theorem rat_smul_eq_algebra_map_mul (c : ℚ) (y : RatFunc ℚ) : c • y = algebraMap ℚ (RatFunc ℚ) c * y := by
  rw [RatFunc.smul_eq_C_mul]
  congr 1
  exact congrArg (· c) (Subsingleton.elim (RatFunc.C : ℚ →+* RatFunc ℚ) _)

theorem is_scalar_tower_of_rat_func_embedding (ι : K →ₐ[ℚ] RatFunc ℚ) :
    letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
    IsScalarTower ℚ K (RatFunc ℚ) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  refine ⟨fun c a x => ?_⟩
  rw [rat_smul_eq_algebra_map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
    mul_assoc]
  congr 1
  exact ι.commutes c

def ratFuncDifferentialMap (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) : Ω[K⁄ℚ] →ₗ[ℚ] RatFunc ℚ :=
  letI : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K (RatFunc ℚ) := is_scalar_tower_of_rat_func_embedding ι
  (Derivation.liftKaehlerDifferential (δ.compAlgebraMap K)).restrictScalars ℚ

theorem differential_map_apply_smul_D (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (a u : K) :
    ratFuncDifferentialMap ι δ (a • KaehlerDifferential.D ℚ K u) = ι a * δ (ι u) := by
  let : Algebra K (RatFunc ℚ) := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (RatFunc ℚ) := is_scalar_tower_of_rat_func_embedding ι
  simp [ratFuncDifferentialMap, Algebra.smul_def]
  rfl

theorem differential_map_mem_of_regular (ι : K →ₐ[ℚ] RatFunc ℚ) (δ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ))
    (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (S : Submodule ℚ (RatFunc ℚ))
    (hS : ∀ a ∈ O, ∀ u ∈ O, a * δ u ∈ S) {s : Ω[K⁄ℚ]} (hs : s ∈ ArithmeticResults.Curves2.regularDifferentials ℚ K) :
    ratFuncDifferentialMap ι δ s ∈ S := by
  unfold ArithmeticResults.Curves2.regularDifferentials at hs
  rw [Submodule.mem_iInf] at hs
  have h := hs (O.comap (ι : K →+* RatFunc ℚ))
  rw [Submodule.mem_iInf] at h
  have h' := h fun c => by
    rw [ValuationSubring.mem_comap]
    simpa using hO c
  clear h hs
  induction h' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [differential_map_apply_smul_D]
    exact hS _ (ValuationSubring.mem_comap.mp hc) _ (ValuationSubring.mem_comap.mp hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul]; exact S.smul_mem c hx

def valuationSubmodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := O
  add_mem' := O.add_mem _ _
  zero_mem' := O.zero_mem
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) hx

def maximalIdealSubmodule (O : ValuationSubring (RatFunc ℚ)) (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) :
    Submodule ℚ (RatFunc ℚ) where
  carrier := {x | O.valuation x < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Algebra.smul_def, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hO c))) hx

theorem mem_maximal_submodule_iff (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ c : ℚ, algebraMap ℚ (RatFunc ℚ) c ∈ O) (x : RatFunc ℚ) :
    x ∈ maximalIdealSubmodule O hO ↔ O.valuation x < 1 := Iff.rfl

theorem genus_eq_zero_of_polynomial_embedding (hK : ArithmeticResults.Curves2.IsCurveFunctionField ℚ K) (ι : K →ₐ[ℚ] RatFunc ℚ) {t : K} (ht : Transcendental ℚ t)
    {p : ℚ[X]} (hp : 0 < p.natDegree) (hι : ι t = algebraMap ℚ[X] (RatFunc ℚ) p) :
    ArithmeticResults.Curves2.genus2 ℚ K = 0 := by
  obtain ⟨δ, hδ⟩ := exists_rat_func_derivation_apply_x_eq_one
  obtain ⟨⟨t', ht', hfin⟩, -⟩ := hK
  have hAlg21 := HankelDeterminantsAndCurves.CurveFieldIsOneVar.trdeg_eq_one_of_finite t' ht'
  obtain ⟨b, hb⟩ := HankelDeterminantsAndCurves.DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hAlg21 t ht
  unfold ArithmeticResults.Curves2.genus2
  by_contra hNonzero
  have hbot : ArithmeticResults.Curves2.regularDifferentials ℚ K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hNonzero
    exact hNonzero rfl
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hsum : s = b.repr s () • KaehlerDifferential.D ℚ K t := by
    conv_lhs => rw [← b.sum_repr s]
    simp [hb]
  obtain ⟨c, hsum⟩ : ∃ c : K, s = c • KaehlerDifferential.D ℚ K t := ⟨_, hsum⟩
  have hc0 : c ≠ 0 := fun h => hs0 (by rw [hsum, h, zero_smul])
  have hF : ratFuncDifferentialMap ι δ s = ι c * algebraMap ℚ[X] (RatFunc ℚ) (derivative p) := by
    rw [hsum, differential_map_apply_smul_D, hι, derivation_polynomial_eq_derivative hδ]
  obtain ⟨g, hg⟩ := exists_polynomial_of_mem_valuation_subrings (F := ratFuncDifferentialMap ι δ s) fun O hO =>
    differential_map_mem_of_regular ι δ O (const_mem_of_polys_mem O hO) (valuationSubmodule O (const_mem_of_polys_mem O hO))
      (fun a ha u hu => O.mul_mem _ _ ha (derivation_mem_valuation_subring hδ O hO hu)) hs
  have hinf : ratFuncDifferentialMap ι δ s ∈ maximalIdealSubmodule inftyValuationSubring (const_mem_infty) :=
    differential_map_mem_of_regular ι δ inftyValuationSubring const_mem_infty _ (fun a ha u hu => by
      rw [mem_maximal_submodule_iff, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((inftyValuationSubring.valuation_le_one_iff _).mpr ha))
        (valuation_deriv_lt_one hδ hu)) hs
  have hg0 : g = 0 := by
    by_contra hg0
    rw [mem_maximal_submodule_iff, ← hg] at hinf
    exact not_valuation_poly_lt_one hg0 hinf
  rw [hg0, map_zero, eq_comm, hF, mul_eq_zero] at hg
  rcases hg with h | h
  · exact hc0 ((map_eq_zero_iff ι ι.toRingHom.injective).mp h)
  · have h' : derivative p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h
    exact hp.ne' (Polynomial.derivative_eq_zero.mp h')

theorem natDegree_eq_zero_of_const_root {G : ℚ[X][X]} (hG : Irreducible G) (hDegPos27 : 0 < G.natDegree) {c : ℚ} {q : ℚ[X]}
    (hpq : G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) (C c)) q = 0) : q.natDegree = 0 := by
  by_contra hq
  have hcomp : eval₂RingHom (algebraMap ℚ ℚ[X]) (C c) = C.comp (evalRingHom c) := by
    refine RingHom.ext fun g => ?_
    simp only [coe_eval₂RingHom, RingHom.comp_apply, coe_evalRingHom, algebraMap_eq]
    exact eval₂_at_apply C c
  rw [hcomp, ← eval₂_map, ← comp] at hpq
  have hGMapZero : G.map (evalRingHom c) = 0 := by
    rcases comp_eq_zero_iff.mp hpq with h | ⟨-, h⟩
    · exact h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      exact absurd this hq
  have hdvd : C (X - C c) ∣ G := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
    have h := congrArg (coeff · i) hGMapZero
    simpa using h
  obtain ⟨H, hH⟩ := hdvd
  rcases hG.isUnit_or_isUnit hH with h | h
  · have h' := natDegree_eq_zero_of_isUnit (isUnit_C.mp h)
    rw [natDegree_X_sub_C] at h'
    exact one_ne_zero h'
  · have h' := natDegree_mul_le (p := C (X - C c)) (q := H)
    rw [← hH, natDegree_C, natDegree_eq_zero_of_isUnit h] at h'
    omega

end PolynomialParameterConstant

open PolynomialParameterConstant in
theorem polynomial_parameter_constant_holds : PolynomialParameterConstant := by
  intro G g p q hG ⟨K, _, _, t, y, hM, hK, hgen⟩ hg hpq
  have hp : p.natDegree = 0 := by
    by_contra hp
    obtain ⟨ι, hι⟩ := exists_rat_func_hom_of_polynomial_solution G hM (Nat.pos_of_ne_zero hp) hpq
    have h0 := genus_eq_zero_of_polynomial_embedding hK ι.toRatAlgHom hM.transcendental (Nat.pos_of_ne_zero hp) hι
    omega
  refine ⟨hp, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hp] at hpq
  exact natDegree_eq_zero_of_const_root (irreducible_of_abs_irreducible G hG) hM.natDegree_pos hpq

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
