/- Reading edition
Proves that rational vectors whose entries have numerator and denominator bounded by δ
form a finite set, via product of finite intervals, and states an assembly lemma.
-/

import P.SpecialSubvarieties.P.PolynomialSeparationOfFormSumZeros
import P.SpecialSubvarieties.B.BoundedCharacterSumsAndPolynomialZeros
import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.Shimura.C.ChartInputAssembly
import P.Shimura.F.FrameCoordinatesAndModerateGrowth
import P.Shimura.A.AutomorphicFormsFromTaggedFunctions
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.LocalUniformization Set Filter MvPolynomial
open GrowthBounds (CoordDual)
theorem finite_bounded_rat_vectors (n δ : ℕ) : {χ : Vec2 n ℚ | HeightAtMost2 δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem monotone_constant_exists (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (complexDimension2 : embeddingDomainCorrespondence) (idealUnit : domainAutomorphismProperties) (ch : convexFrameParametrization) (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition)
    (he : PureShimuraBounds2.K.polynomialMatrixDegreeBounds) : UniformBoundsExist := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, hNilpotent, ⟨c, hWitness, hWeightedBound⟩, hFirstBound, b⟩ := lm.level2
  obtain ⟨𝒯, hMod⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := productCoeff.change_support_weight_bound y.cone ch idealUnit h₀
  have top : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial)
  obtain ⟨ad, -, hSpec⟩ := (complexDimension2 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have hTopProp : TorsionMatrixCompatibility (e.hLabelCoord ⊤) (e.σ μ₀) := ⟨ad.1.left_combined_of_linear_input a.l, PureShimura2.L.compatible_of_admissible ad.2⟩
  obtain ⟨G, Φ, π, hPiProp⟩ := interp a y d t lc (anchor a).hSum8 M0 hNilpotent hTopProp
  have hAlg := (lm.alg _ _ hTopProp).1
  rw [hSpec, top] at hPiProp hAlg
  have X := fun μ m => hPiProp.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ formsLe2 D.trivialValue2 μ₀ Γ δ, ∀ p ∈ hermitianDomain2 D μ₀, F p ≠ 0 → ∃ P, CoordDual univ c P ∧
      eval (stateAt (MixedShimura2.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ hermitianDomain2 D μ₀, F μ = 0 → eval (stateAt (MixedShimura2.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (finite_bounded_rat_vectors n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      eventually_separate_form_sum_zeros idealUnit fx im h₀ e a y down2 gp hWeightedBound b k s hPiProp (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (anchor a) M0 hMod hAlg).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := hAlg.1
  choose k Q cartanForm_map_one complement_mul_add theta_structure_properties using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := exists_finite_nonvanishing_subfamily Q
  have hUniform : ∀ {c P}, CoordDual univ c P → ∀ μ ∈ hermitianDomain2 D μ₀, ∀ z ∈ levelOrbit M {e.σ μ},
      (eval (stateAt (MixedShimura2.co M) θ z) P = 0 ↔ eval (stateAt (MixedShimura2.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    MixedShimura2.eq_zero_iff_of_proportional ⟨_, _, h, h', rfl⟩ (proportional_of_mem_orbit y (a.b.hMLeB2 g r M c hWitness hWeightedBound) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (hRowEq K gp.1 (Θ := fun μ => stateAt (MixedShimura2.co M) θ (e.σ μ)) (fun i => ⟨_, ((EmbeddingCompatibility.coord_tagged_character idealUnit h₀ e a y M i.1).mul
      (EmbeddingCompatibility.theta_tagged_trivial idealUnit h₀ e a y (b.holomorphic i.2))).exists_weight_zero_form idealUnit h₀⟩) (fun μ m => hMod.ne _ (X μ m)) (fun γ u μ m => (proportional_of_mem_orbit y (a.b.hMLeB2 g r M c hWitness hWeightedBound) b (X μ m)
        ((gp.2.2 μ m _ (exists_preimage_isFrame_aut (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [PureShimura2.L.ad_zero, add_zero, mul_one]⟩)).1)
          (H := HeightAtMost2) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ formsLe2 D.trivialValue2 μ₀ Γ _ | ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ levelOrbit M (e.σ '' V)) => z₀.le (orbit_hull_mono (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | CoordDual univ _ P ∧ ∀ z ∈ levelOrbit M (e.σ '' V), eval (stateAt (MixedShimura2.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, hFirstCond, hSum8⟩ := q _ ⟨f, v⟩ ((congrFun (theta_structure_properties ⟨f, v⟩) z).symm.trans_ne x)
    hSum8 (u _ ⟨⟨⟨_, h2 j hFirstCond, cartanForm_map_one j⟩, complement_mul_add j⟩, fun z v => (congrFun (theta_structure_properties j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, hPSpec⟩ := h1 F (s v) p m' x
  refine p2 ((hUniform p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (hUniform p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (hPSpec μ (w.le m).1 ((w.le m).2 F v))
end ShimuraComponentBounds.HasBoundedDenominator
