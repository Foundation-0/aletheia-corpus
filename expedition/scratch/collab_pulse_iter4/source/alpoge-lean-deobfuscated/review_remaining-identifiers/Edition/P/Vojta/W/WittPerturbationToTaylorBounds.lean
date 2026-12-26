/- Reading edition
Combines a clearing hypothesis with weighted Witt perturbation bounds to obtain Taylor
bounds, controlling nNt by three growth iterations.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.T.TruncatedTaylorQuotient

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)

namespace derivativeCoordStabilityStep

theorem triple_mul_le_iterate_three {G : ℕ → ℕ} (hG : Vojta.Good G) {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G^[3] (g + n + t) := by
  have hn : n ≤ G^[1] (g + n + t) := (hG.le_growth_iterate 1 _).trans' (by omega)
  have hN' : N ≤ G^[1] (g + n + t) := hN.trans (hG.1 (by omega))
  have ht : t ≤ G^[2] (g + n + t) := (hG.le_growth_iterate 2 _).trans' (by omega)
  exact hG.val_prod_le_add (hG.val_prod_le_add hn hN') ht

end derivativeCoordStabilityStep

open FiltrationLiftExists Final3 in
theorem taylor_bound_of_geometric_witt_lift : derivativeCoordStabilityStep := by
  intro clear G G' hGG' linearPerturbation γ Φ B _ _ _ s 𝓜 I g fiberSumTensor hcomp hBounded n t hn
  obtain ⟨N, hNSpec, hN⟩ := linearPerturbation γ Φ B s 𝓜 I g fiberSumTensor hcomp hBounded
  refine ⟨n * N * t, hGG'.le (derivativeCoordStabilityStep.triple_mul_le_iterate_three hGG'.1 hNSpec) (by norm_num),
    fun p _ c hc κ l E k Q R hR hF J hJSpec => ?_⟩
  obtain ⟨ρ, hρ, hRhoResult⟩ := hN p (PrimeCoordinates.PrimeFieldClosure p) n (t + 1) c hn hc
  have hG := auxiliaryTowerEval_mem_filtration 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < pPowerWeight p a → ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJSpec (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', hRingCondition, hRingResult⟩ := exists_tower_clearing (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at hRingCondition, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, truncMap p S s n t (c' g) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (TruncQuotient p S s n t)) (c g) := fun g => by
    ext j
    simp only [truncMap, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (PrimeCoordinates.PrimeFieldClosure p) S (TruncQuotient p S s n t) _).symm
  have hSpecializedResult := isPoint_map 𝓜 (truncMap p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hSpecializedResult
  have hHighWeight : ∀ J' : WittMultiIndex fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ indexWeight p 1 J' →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (truncWittFamily p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [map_monomial_eq, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨coefficients, v', hThetaAux, hv'⟩ := hRhoResult (TruncQuotient p S s n t) (fun i => truncMap p S s n t (T i))
    (truncWittFamily p S s n t) (truncMap p S s n t Θ) (fun f => truncMap p S s n t (v f)) hSpecializedResult hHighWeight
  have hFEval := hF (TruncQuotient p S s n t) ((fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t) coefficients v'
    (fun b => Units.map (truncMap p S s n t) (u b)) hThetaAux.1 hThetaAux.2.1 hThetaAux.2.2
  have hv'' : ∀ f, WittCoeffAgreement n (v' f) (((fun f => truncMap p S s n t (v f)) *
      taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t)) f) := hv'
  have hg0 : (κ.evalFrameMonomial 𝓜 l E v' (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.evalFrameMonomial 𝓜 l E v u).coeff 0) *
        (κ.evalFrameMonomial 𝓜 l E (taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t)) 1).coeff 0 := by
    have e : (κ.evalFrameMonomial 𝓜 l E v' (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 =
        (κ.evalFrameMonomial 𝓜 l E ((fun f => truncMap p S s n t (v f)) *
          taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t))
            (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 := by
      rw [coeff_zero_auxiliary, coeff_zero_auxiliary, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, auxiliary_mul, auxiliary_map, WittVector.mul_coeff_zero, truncMap, WittVector.map_coeff]
  have hEvalMappedUnits : ev (PrimeCoordinates.PrimeFieldClosure p) _ (κ.expTower 𝓜 v' (fun b => Units.map (truncMap p S s n t) (u b))) R =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => truncMap p S s n t (κ.expTower 𝓜 v u i) *
        κ.expTower 𝓜 (taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t)) 1 i) R := by
    have h := ev_eq_of_truncate_eq (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : TowerConstants2 Φ s => n)
      (fun i => truncate_tower_congr 𝓜 κ n (fun b => Units.map (truncMap p S s n t) (u b))
        (fun g => AdditionPullback.truncate_eq_iff_coeff.2 (hv'' g)) i)
    rw [h, tower_mul, show κ.expTower 𝓜 (fun f => truncMap p S s n t (v f)) (fun b => Units.map (truncMap p S s n t) (u b))
      = fun i => truncMap p S s n t (κ.expTower 𝓜 v u i) from funext (tower_map 𝓜 κ _ v u)]
    rfl
  have hTruncEval : towerQuotientHom 𝓜 t κ v u (auxiliaryTowerEval p 𝓜 κ n l E ρ R) =
      (κ.evalFrameMonomial 𝓜 l E (taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => truncMap p S s n t (κ.expTower 𝓜 v u i) *
        κ.expTower 𝓜 (taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (towerQuotientHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (shiftedFamily2 p n ρ f)) =
        taylorFamily ρ (fun f => truncMap p S s n t (v f)) (truncWittFamily p S s n t) :=
      funext fun f => map_towerQuotientHom 𝓜 κ v u ρ f
    have hUnitsMapEq : (fun b => Units.map (WittVector.map (p := p) (towerQuotientHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) →*
          WittVector p (TruncQuotient p S s n t))
        ((1 : Bool → (WittVector p (CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : towerQuotientHom 𝓜 t κ v u ((κ.evalFrameMonomial 𝓜 l E (shiftedFamily2 p n ρ) 1).coeff 0) =
        (WittVector.map (towerQuotientHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (κ.evalFrameMonomial 𝓜 l E (shiftedFamily2 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [auxiliaryTowerEval, map_mul, map_pow, e1, ← auxiliary_map, hw, hUnitsMapEq, ev_map_eq]
    congr 1
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : TowerConstants2 Φ s => n) fun i => ?_) R
    simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_towerQuotientHom, ← tower_map 𝓜 κ (WittVector.map (p := p)
      (towerQuotientHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom) (shiftedFamily2 p n ρ) 1 i, hw, hUnitsMapEq]
  have hL : ev (PrimeCoordinates.PrimeFieldClosure p) _ ((fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t) Q =
      Ideal.Quotient.mk _ (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q) := by
    have e : (fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t =
        CoordinateFamily.map (Ideal.Quotient.mkₐ (PrimeCoordinates.PrimeFieldClosure p) (weightIdeal p S s n t) :
          (CoordPolynomial S fun _ : Fin s => n) →+* TruncQuotient p S s n t)
          (CoordinateFamily.map C T + wittVariables p _ S) := by
      rw [CoordinateFamily.map_add2]
      congr 1
    rw [e, ← ev_map_eq, Ideal.Quotient.mkₐ_eq_mk]
  have hCoeffEval : (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q).coeff J = ev (PrimeCoordinates.PrimeFieldClosure p) _ T (D p _ J Q) := by
    classical
    rw [ev_add_taylor (CoordinateFamily.map C T) (wittVariables p _ S) Q (s := insert J (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [witt_coordinate_eval_eq, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [witt_coordinate_eval_eq, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hQuotientEval : Ideal.Quotient.mk (weightIdeal p S s n t) (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerEvalHom (K := PrimeCoordinates.PrimeFieldClosure p) 𝓜 n κ v u :
          (CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) →+* S) (auxiliaryTowerEval p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hFEval, hg0, hEvalMappedUnits, map_mul, quotient_mk_C, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← hTruncEval]
    rfl
  have hcoeff : ev (PrimeCoordinates.PrimeFieldClosure p) _ T (D p _ J Q) = (κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (PrimeCoordinates.PrimeFieldClosure p) _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2)
        ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_quotient_eq hQuotientEval hJSpec
    rw [hCoeffEval, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (fiberSumTensor (WittVector p S) c' T Θ v (vanishesOnIdeal_map2 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hPowCoeffZero : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, hRingResult S v u, auxiliary_add_exponent, WittVector.mul_coeff_zero, hPowCoeffZero]
  linear_combination (-((κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (PrimeCoordinates.PrimeFieldClosure p) _ v)
    (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2) ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J))) * hab

end ArithmeticCore.V.Vojta.TransferCertificate
