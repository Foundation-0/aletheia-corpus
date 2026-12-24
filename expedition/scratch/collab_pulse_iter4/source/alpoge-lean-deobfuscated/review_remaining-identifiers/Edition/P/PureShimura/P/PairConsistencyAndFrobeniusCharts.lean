/- Reading edition
Combines lifting, étale, and universal chart inputs to prove the adjusted degree transfer
statement, pair consistency from adjusted degree, and existence of Frobenius-compatible
chart lifts.
-/

import P.PureShimura.C.CongruenceAndFrobeniusLiftEstimates
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.Q.QuasiperiodicLiftConsequences
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits MvPolynomial
open Lie (isAutomorphismMatrix)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {L N M : ℕ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem adjusted_degree_over_transfer2 (w : boundedFiberWitnesses) (el : liftingProperty) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (intervalProjection2 : OverMapsEtale) (up : AdmissibleFamilyCondition) : AdjustedDegreeOverTransfer := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp intervalProjection2 <| forAllLargePrimesEnv_mp up <| forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ up _ intervalProjection2 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ M hMPos11 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c hC η g κ x _ x' Γ valuation_condition_algebraic_iff _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := exists_universal_chart quarterMin (exists_rat_point_near w e.toLoc) ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_of_level a')
  obtain ⟨y₀, hy0, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := quarterMin p _ _ U.S η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hMPos11 c hC M hMPos11 a' m' η g 1 primeToP_translate_one valuation_condition_algebraic_iff) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 hy0.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : SquareMatrix e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        SquareMatrix e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have hInvCancel : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : SquareMatrix e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := pow_dvd_eval_of_forall el hEtaleIdempotent cl (exists_rat_point_near w e.toLoc) ⟨a'.eq_one_of_pow_eq_one_of_reduction, a'.torsion_bound_of_projection_inputs⟩ (etale_of_level a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : SquareMatrix e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ IsInvariantFamily e N α r ∧
      IsSplitGadget e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := pow_dvd_val_of_witnesses mem_roots_map_of_eval_eq_zero hMPos11 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ baseHom2 Δ s t =>
        (q (baseHom2, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨baseHom2, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = baseHom2)
      refine Dvd.dvd.trans (dvd_of_iota_dvd e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c hC η g (e.ι.comp (z.comp ζ)) _ _ valuation_condition_algebraic_iff t.2.1
      rw [map_pow, map_natCast, map_val9, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (splitGadget_of_over h3 (dvd_mul_right _ _) valuation_condition_algebraic_iff n ?_)
      rwa [← hInvCancel _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, hInvCancel] at this)
def AdjustedImpliesPairConsistency : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  TorsionApproximation p O → (pIdeal p O).IsMaximal → exponentialTransportMatrix e N a a' κ j x x' Γ → pairConsistencyIndicator e a j x
theorem adjusted_implies_pair_consistency2 (w : boundedFiberWitnesses) (el : liftingProperty) (hEtaleIdempotent : EtaleDiagonalIdempotent) (cl : SubgroupClosureAndRationality) (quarterMin : AdmissibleExtension) (auxInput5 : ThetaTruncationEstimates) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (nb : UniversalChartLiftData) : AdjustedImpliesPairConsistency := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ M hMPos11 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := exists_universal_chart quarterMin (exists_rat_point_near w e.toLoc) ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_level a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := composeLeft (exists_rat_point_near w e.toLoc) auxInput5 o.2 k.isPrime y₀
  rw [h1.comp_j_eq] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using pow_dvd_eval_of_forall el hEtaleIdempotent cl (exists_rat_point_near w e.toLoc) ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_level a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.On2 (e.ι.comp s.1) r E} 1 (fun F q => pow_dvd_val_of_witnesses mem_roots_map_of_eval_eq_zero hMPos11 m m' P 1 F fun α r ξ baseHom2 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M hMPos11 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim)
def FrobeniusLiftChartExists2 : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ForAllCoprimeLevels e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, IsFrobeniusLiftExtension p φ φ (RingHom.id O) →
  pairConsistencyIndicator e a j x → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → ∃ (J : LocalChart4 e) (φ₀ : _) (I : inductionData a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), normProduct.Lift a φ₀ ∧ levelPowerOperator a J I.x ∧ IsFrobeniusLiftExtension p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem frobenius_lift_chart_exists (w : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (un : FrobeniusLiftStatement2) (nb : UniversalChartLiftData) (hf : UnitMinorIndependentOfLift) : FrobeniusLiftChartExists2 := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_mp hf <| forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ hf _ nb M hMPos11 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M hMPos11 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (auxInput5 p _ _ U (exists_rat_point_near w e.toLoc)).2.2.2.2.1 (weightOneMinor e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (weightMinor_map y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, hT1T2, hZilberPink⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (weightMinor_map π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := hT1T2
  have := o.2.1.isPrime
  obtain ⟨Q, -, hQPrime, hQComap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((pIdeal p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (p_dvd_map_of_p_dvd v (hZilberPink r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' fact_prime J.pad ((e3 p _ _ V (exists_rat_point_near w e.toLoc)).1 _ _ t1) φ v Q o hQPrime hQComap
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.comp_j_eq, ← t1.comp_j_eq, r2]; rfl⟩)
end PureShimura2.FrobeniusChartsAndTransfer
