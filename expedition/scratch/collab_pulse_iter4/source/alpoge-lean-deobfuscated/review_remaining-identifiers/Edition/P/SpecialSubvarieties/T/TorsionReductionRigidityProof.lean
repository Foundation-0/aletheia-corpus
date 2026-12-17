/- Reading edition
Combines frame, height and local inputs with the cut-out equation statement to prove the
torsion reduction rigidity property.
-/

import P.SpecialSubvarieties.W.WeightedConeImageIdeals
import P.Shimura.C.ChartInputAssembly
import P.SpecialSubvarieties.P.PrimeVanishingIdealOfCone

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex MvPolynomial PureShimura2 MixedShimura3 MixedShimura3.LocalUniformization MixedDatum
open MixedShimura2 (co)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)

theorem sector_and_auxiliary_inputs (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (cut : EquationHeightBound) : TorsionReductionRigidity := by
  classical
  intro g r M B κ _ θ c hWitness hFirstBound 𝒯 l x Δ k u M0 hMAux hSecondBound b hbInput hbAux firstCost fb hFactorAux hAnalytic2 hb p m u0
  obtain ⟨G, Φ, π, hPiProp⟩ := interp a y d t lc (anchor a).hSum8 M0 hMAux hbAux
  obtain ⟨c₀, 𝒰, c0, hFamilyProp, un⟩ := exists_local_uniformization_at_point a y (anchor a) M0 hSecondBound b hbInput (hPiProp.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π hPiProp firstCost
  have hStateAnalytic : ∀ c, AnalyticOnNhd ℂ (fun v => stateAt (co M) θ (Φ v) c) G.X := fun k v m => ((o.hAnalytic2 v m).1 k.1).mul ((o.hAnalytic2 v m).2 k.2)
  have n0 := hbInput.ne p (hPiProp.im.2 m)
  obtain ⟨hOm, hx, hOtherProp, hConnected⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.zariski_closure_is_submonoid, o.conn⟩
  clear o un hbAux
  generalize stateAt (co M) θ = Θ at *
  generalize pairedLocus l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => hPiProp.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → IsHomogeneousOfDegree W Θ k u → withinBounds W Θ (∏ c ∈ 𝒰, X c) k u := fun k u hAnalytic2 hb =>
    ⟨hb, closure_isPrime_of_cone (boundedDenominator_holds3 a) hPiProp c0 m hFamilyProp hOm hx hOtherProp hConnected hStateAnalytic hAnalytic2 hb.1 hb.2 mem_cone_iff2⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using hFamilyProp.2) n0 hFactorAux (fun c => key 1 _ (hStateAnalytic c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (hAnalytic2 _ Φ v (hPiProp.hAnalytic2 v m).1
      ((G.op.eventually_mem m).mono i)).add (MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 (analyticAt_pi_iff.2 fun c => hStateAnalytic c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, eval_smul_of_homogeneous36 h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (norm_eval_le_of_homogeneous2 h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end ShimuraComponentBounds.IsProductDecomp
