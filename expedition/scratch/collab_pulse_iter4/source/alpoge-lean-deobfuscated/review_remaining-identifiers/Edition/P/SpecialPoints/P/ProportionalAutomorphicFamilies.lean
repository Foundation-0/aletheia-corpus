/- Reading edition
Shows height dominated families never vanish on the domain and that two families of
invariant forms with equal cross products are globally proportional by a single constant.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.A.AnalyticAndHomogeneousToolkit
import P.PureShimura.P.PolynomialGrowthAutomorphicForms
import P.PureShimura.G.GeneratingSectionsAndDimension

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
open PureShimura2 MvPolynomial
open SubdataAndModularForms (coefficientSpace GradingRep)
open SubdataAndModularForms.J (mem_coefficientSpace_iff2)
variable {D : Datum2} {κ : Type} [Fintype κ] {k : ℕ} {a b : Vec2 D.n ℝ → κ → ℂ}

theorem hermitianDomain2 {r w : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} (W : HasLocalProductExpansion.LaurentPoly D 3 θ w) (d : Db D k b) :
    ∃ C : ℝ, ∀ y ∈ D.X, ∀ i, ‖θ y i‖ ^ k ≤ C * ‖b y‖ ^ w := by
  choose C hC using fun i => d.2 w (fun y => θ y i ^ k) (mul_comm w k ▸ (W.2 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  obtain ⟨C', h⟩ := Finite.exists_le C
  exact ⟨C', fun y m i => (norm_pow _ _).ge.trans ((hC i y m).trans (mul_le_mul_of_nonneg_right (h i) (by positivity)))⟩
theorem Db.discriminant_ne_zero_of_adjoint (hDistLe6 : ThetaBaseExistence) (d : Db D k b) {y} (m : y ∈ D.X) : b y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, B⟩ := hDistLe6 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  obtain ⟨C, h⟩ := hermitianDomain2 W d
  refine B.model.ne y m (funext fun i => norm_eq_zero.1 (pow_eq_zero_iff d.1.ne' |>.1 (le_antisymm ?_ (by positivity))))
  simpa [z, W.1.ne'] using h y m i
theorem proportional_of_cross_products_eq2 (lv : F.CanonicalHeights2) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) {Γ Y} (L : GradingRep D Γ Y)
    (h : ∀ i, coefficientSpace D Γ 1 k (a · i) ∧ coefficientSpace D Γ 1 k (b · i)) (d : Db D k b) (e : ∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) :
    ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y := by
  simp only [mem_coefficientSpace_iff2] at h
  obtain ⟨r, θ, 𝒯, B⟩ := hDistLe6 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  have I := fun j u m => it D 3 _ θ 𝒯 (by decide) dvd_rfl B w j Γ u m W ⟨L.1, ⟨L.2.1.ne'⟩⟩
  have n := fun y => Db.discriminant_ne_zero_of_adjoint hDistLe6 d (y := y)
  obtain ⟨C, hC⟩ := hermitianDomain2 W d
  have hCoeffBound : ∀ i, ∃ c : ℝ, ∀ y ∈ D.X, ‖a y i‖ ≤ max 1 c * ‖b y‖ := fun i => by
    obtain ⟨P, m, p⟩ := I k (fun y => a y i ^ w) ((HasLocalProductExpansion.hFinMod D).pow_mem (h i).1.1 w) fun γ g y u =>
      (congrArg (· ^ w) ((h i).1.2 γ g y u)).trans (by ring)
    refine (channelSide m (max 1 C)).imp fun c hc y u => ?_
    have ρ := norm_pos_iff.2 (n y u)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b y‖ : ℂ) ^ w)⁻¹ d.1
    have q : ‖s‖ ^ k = (‖b y‖ ^ w)⁻¹ := by rw [← norm_pow, hs, norm_inv, norm_pow, Complex.norm_real, norm_norm]
    have := hc _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => mem_roots_map_of_eval_eq_zero d.1 (by
      rw [Pi.smul_apply, norm_smul, mul_pow, q, inv_mul_le_iff₀' (by positivity)]; exact hC y u j)) _ (p s y u)
    rw [norm_mul, norm_pow, norm_pow, q, ← div_eq_inv_mul, ← div_pow] at this
    exact (div_le_iff₀ ρ).1 (mem_roots_map_of_eval_eq_zero W.1 this)
  choose c hc using hCoeffBound
  obtain ⟨c', l⟩ := Finite.exists_le c
  choose α dα eα using fun i => (h i).1.1.1
  choose β degDen eβ using fun i => (h i).2.1.1
  obtain ⟨φ, hPhiSpec, hHeightBound⟩ := denominator_mul_inv_height_pow_le dα degDen (Set.forall_mem_image.2 fun y u => (Function.ne_iff.1 (n y u)).imp fun i v => (eβ i y u).symm.trans_ne v)
    (Set.forall_mem_image.2 fun y u i j => by rw [← eα i y u, ← eα j y u, ← eβ i y u, ← eβ j y u]; exact e y u i j)
  have f : ∀ y ∈ D.X, a y = φ (D.co D.y₀ y) • b y := fun y u => funext fun i =>
    (eα i y u).trans ((hHeightBound _ ⟨y, u, rfl⟩ i).trans (congrArg _ (eβ i y u).symm))
  have H : D.IsHolomorphicAtIdentity fun y => φ (D.co D.y₀ y) := ⟨φ, hPhiSpec, fun _ _ => rfl⟩
  obtain ⟨P, m, p⟩ := I 0 _ ⟨H, max 1 c', 0, fun y u => by
      rw [pow_zero, mul_one, ← mul_le_mul_iff_left₀ (norm_pos_iff.2 (n y u)), ← norm_smul, ← f y u]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hc i y u).trans (by gcongr; exact l i)⟩ fun γ g y u => by
    have v := HasLocalProductExpansion.arithmeticAction_mem_of_terms lv (L.1 g) u
    obtain ⟨i, z⟩ := Function.ne_iff.1 (n _ v)
    refine mul_right_cancel₀ z ((congrFun (f _ v) i).symm.trans (((h i).1.2 γ g y u).trans ?_))
    show _ * a y i = _
    rw [show b (act2 γ y) i = _ * b y i from (h i).2.2 γ g y u, show a y i = _ * b y i from congrFun (f y u) i]
    ring
  refine ⟨φ (D.co D.y₀ D.y₀), fun y u => (f y u).trans (congrArg (· • _) (isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot (m.map (eval 0)).ne_zero).isDiscrete ((ho D).2.1 _ H).1 (fun x v => ?_) u
      (mem_connectedComponentIn D.mem)))⟩
  simpa using p 0 x v
theorem eval_homogeneous_scaling (lv : F.CanonicalHeights2) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) : GlobalProportionalityOfForms := fun _ _ _ _ _ _ _ => proportional_of_cross_products_eq2 lv hDistLe6 it ho

end PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
