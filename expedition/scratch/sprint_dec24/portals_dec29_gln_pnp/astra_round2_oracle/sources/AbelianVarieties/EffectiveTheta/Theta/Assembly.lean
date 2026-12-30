import AbelianVarieties.EffectiveTheta.Theta.Parts
import ForMathlib.Computability.ComputablePredicates

namespace ThetaBound

theorem statement_of {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : TangentBoundEff) (kernel : TangentKernel)
    (rational : TorsionRational) (dense : TorsionDense) (equations : Equations k) (descent : Descent) : Statement := by
  intro e C gauss
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := descent e k
  have main : ThetaWith (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C gauss kernel rational dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact ComputabilityAndHeights.ComputableClosure.add (by fun_prop) (ComputabilityAndHeights.ComputableClosure.natSum (ComputabilityAndHeights.ComputableClosure.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have cM : Computable fun g => N g * (m g (N g) + 1) := ComputabilityAndHeights.ComputableClosure.mul hN (ComputabilityAndHeights.ComputableClosure.add (cm.comp .id hN) (.const 1))
    have cR : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, cM, ?_, main⟩
    exact ComputabilityAndHeights.ComputableClosure.add (ComputabilityAndHeights.ComputableClosure.mul (ComputabilityAndHeights.ComputableClosure.mul cR (ComputabilityAndHeights.ComputableClosure.add ((hc.comp .id cM).comp .fst) (.const 1))) .snd)
      (ComputabilityAndHeights.ComputableClosure.natSum (ComputabilityAndHeights.ComputableClosure.map (ComputabilityAndHeights.ComputableClosure.range cR) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end ThetaBound
