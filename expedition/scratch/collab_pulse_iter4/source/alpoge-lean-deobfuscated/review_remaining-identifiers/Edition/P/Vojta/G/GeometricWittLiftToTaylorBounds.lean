/- Reading edition
Combines a clearing hypothesis with geometric Witt lifting to obtain Taylor bounds,
controlling the product nNt by a lifted growth function.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.P.PerturbedTowerFiltration

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
  ArithmeticCore.V.Vojta.TransferCertificate.PerturbedTowerFiltration
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)

private theorem self_le_apply6 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem triple_product_le_lift_of_le_growth {G G' : ℕ → ℕ} (h : Lift G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  set b := g + n + t
  have hG := h.1
  have hb : n * t ≤ G b := by
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : n * t ≤ (b + 2) ^ 2 := by
      have : n ≤ b + 2 := by omega
      have : t ≤ b + 2 := by omega
      nlinarith
    exact h3.trans (h2.trans (hG.2 b))
  have hNLeG : N ≤ G b := hN.trans (hG.1 (by omega))
  have hsq : G b * G b ≤ G^[2] b := by
    have h2 : (G b + 2) ^ 2 ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have : G b * G b ≤ (G b + 2) ^ 2 := by nlinarith
    simpa using this.trans (h2.trans (hG.2 (G b)))
  have hIterMono : G^[2] b ≤ G^[99] b :=
    Function.monotone_iterate_of_id_le (fun x => self_le_apply6 hG x) (by norm_num : 2 ≤ 99) b
  calc n * N * t = N * (n * t) := by ring
    _ ≤ G b * G b := Nat.mul_le_mul hNLeG hb
    _ ≤ G' b := hsq.trans (hIterMono.trans (h.2 b))

theorem taylor_bound_of_geometric_witt_lift : derivativeCoordStabilityStep := by
  intro clear G G' hGG' linearPerturbation γ Φ B _ _ _ s 𝓜 I g fiberSumTensor hcomp hBounded n t hn
  obtain ⟨N, hNSpec, hN⟩ := linearPerturbation γ Φ B s 𝓜 I g fiberSumTensor hcomp hBounded
  refine ⟨n * N * t, triple_product_le_lift_of_le_growth hGG' hNSpec, fun p _ c hc κ l E k Q R hR hF J hJMem => ?_⟩
  obtain ⟨ρ, hρ, hRhoResult⟩ := hN p (PrimeCoordinates.PrimeFieldClosure p) n (t + 1) c hn hc
  have hG := perturbed_transfer_mem_filtration 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((perturbedTransferPoly p 𝓜 κ n l E ρ R).coeff J).coeff a ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < intWeight p a →
        ((perturbedTransferPoly p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJMem (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', hRingCondition, hRingResult⟩ := exists_cleared_tower_rep (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at hRingCondition, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittVectorToTruncatedRing p S s n t (c' g) =
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (WeightTruncatedRing p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittVectorToTruncatedRing, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (PrimeCoordinates.PrimeFieldClosure p) S (WeightTruncatedRing p S s n t) _).symm
  have hSpecializedResult := is_point_map4 𝓜 (wittVectorToTruncatedRing p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hSpecializedResult
  have hHighWeight : ∀ J' : WittMultiIndex fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ indexWeight p 1 J' →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (truncatedWittVariables2 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [ev_truncated_witt_variables, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨coefficients, v', hThetaAux, hv'⟩ := hRhoResult (WeightTruncatedRing p S s n t) (fun i => wittVectorToTruncatedRing p S s n t (T i))
    (truncatedWittVariables2 p S s n t) (wittVectorToTruncatedRing p S s n t Θ) (fun f => wittVectorToTruncatedRing p S s n t (v f)) hSpecializedResult hHighWeight
  have hFEval := hF (WeightTruncatedRing p S s n t)
    ((fun i => wittVectorToTruncatedRing p S s n t (T i)) + truncatedWittVariables2 p S s n t) coefficients v'
    (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b)) hThetaAux.1 hThetaAux.2.1 hThetaAux.2.2
  have hv'' : ∀ f, WittCoeffAgreement n (v' f) (((fun f => wittVectorToTruncatedRing p S s n t (v f)) *
      evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f)) (truncatedWittVariables2 p S s n t)) f) := hv'
  have hg0 : (κ.evalFrameMonomial 𝓜 l E v' (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.evalFrameMonomial 𝓜 l E v u).coeff 0) *
        (κ.evalFrameMonomial 𝓜 l E (evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f))
          (truncatedWittVariables2 p S s n t)) 1).coeff 0 := by
    have e : (κ.evalFrameMonomial 𝓜 l E v' (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b))).coeff 0 =
        (κ.evalFrameMonomial 𝓜 l E ((fun f => wittVectorToTruncatedRing p S s n t (v f)) *
          evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f)) (truncatedWittVariables2 p S s n t))
          (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b))).coeff 0 := by
      rw [auxiliary_structure_coeff_zero, auxiliary_structure_coeff_zero, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, auxiliary_structure_mul, auxiliary_structure_map_ringHom, WittVector.mul_coeff_zero, wittVectorToTruncatedRing, WittVector.map_coeff]
  have hEvalMappedUnits : ev (PrimeCoordinates.PrimeFieldClosure p) _
      (κ.expTower 𝓜 v' (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b))) R =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => wittVectorToTruncatedRing p S s n t (κ.expTower 𝓜 v u i) *
        κ.expTower 𝓜 (evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f))
          (truncatedWittVariables2 p S s n t)) 1 i) R := by
    have h := ev_eq_of_truncate_eq (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : TowerConstants2 Φ s => n)
      (fun i => tower_truncate_congr 𝓜 κ n (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b))
        (fun g => AdditionPullback.truncate_eq_iff_coeff.2 (hv'' g)) i)
    rw [h, tower_mul, show κ.expTower 𝓜 (fun f => wittVectorToTruncatedRing p S s n t (v f))
        (fun b => Units.map (wittVectorToTruncatedRing p S s n t) (u b)) =
        fun i => wittVectorToTruncatedRing p S s n t (κ.expTower 𝓜 v u i) from funext (tower_map_ringHom 𝓜 κ _ v u)]
    rfl
  have hTruncEval : truncTowerEvalHom 𝓜 t κ v u (perturbedTransferPoly p 𝓜 κ n l E ρ R) =
      (κ.evalFrameMonomial 𝓜 l E (evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f))
          (truncatedWittVariables2 p S s n t)) 1).coeff 0 ^ p ^ (n - 1) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => wittVectorToTruncatedRing p S s n t (κ.expTower 𝓜 v u i) *
          κ.expTower 𝓜 (evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f))
            (truncatedWittVariables2 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map
        (truncTowerEvalHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom (perturbedUnits p n ρ f)) =
        evalPerturbation ρ (fun f => wittVectorToTruncatedRing p S s n t (v f)) (truncatedWittVariables2 p S s n t) :=
      funext fun f => trunc_tower_eval_perturbed 𝓜 κ v u ρ f
    have hUnitsMapEq : (fun b => Units.map
        (WittVector.map (p := p) (truncTowerEvalHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom :
          WittVector p (CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n)
            fun _ : Fin s => n) →* WittVector p (WeightTruncatedRing p S s n t))
        ((1 : Bool → (WittVector p (CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Φ => n)
          fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : truncTowerEvalHom 𝓜 t κ v u ((κ.evalFrameMonomial 𝓜 l E (perturbedUnits p n ρ) 1).coeff 0) =
        (WittVector.map (truncTowerEvalHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom
          (κ.evalFrameMonomial 𝓜 l E (perturbedUnits p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [perturbedTransferPoly, map_mul, map_pow, e1, ← auxiliary_structure_map_ringHom, hw, hUnitsMapEq, ev_map_eq]
    congr 1
    refine DFunLike.congr_fun
      (ev_eq_of_truncate_eq (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : TowerConstants2 Φ s => n) fun i => ?_) R
    simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_trunc_tower_eval, ← tower_map_ringHom 𝓜 κ
      (WittVector.map (truncTowerEvalHom (K := PrimeCoordinates.PrimeFieldClosure p) (n := n) 𝓜 t κ v u).toRingHom)
      (perturbedUnits p n ρ) 1, hw, hUnitsMapEq]
  have hL : ev (PrimeCoordinates.PrimeFieldClosure p) _ ((fun i => wittVectorToTruncatedRing p S s n t (T i)) + truncatedWittVariables2 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q) := by
    have e : (fun i => wittVectorToTruncatedRing p S s n t (T i)) + truncatedWittVariables2 p S s n t =
        CoordinateFamily.map (Ideal.Quotient.mkₐ (PrimeCoordinates.PrimeFieldClosure p) (highWeightIdeal2 p S s n t) :
          (CoordPolynomial S fun _ : Fin s => n) →+* WeightTruncatedRing p S s n t) (CoordinateFamily.map C T + wittVariables p _ S) := by
      rw [CoordinateFamily.map_add2]
      congr 1
    rw [e, ← ev_map_eq, Ideal.Quotient.mkₐ_eq_mk]
  have hCoeffJ : (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q).coeff J =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ T (D p _ J Q) := by
    classical
    rw [ev_add_taylor (CoordinateFamily.map C T) (wittVariables p _ S) Q (s := insert J (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [ev_witt_variables_eq_map2, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, ite_eq_left rfl,
        mul_one]
    · intro I _ hI
      rw [ev_witt_variables_eq_map2, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, ite_eq_right hI,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hQuotientEval : Ideal.Quotient.mk (highWeightIdeal2 p S s n t)
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerEvalHom 𝓜 n κ v u).toRingHom (perturbedTransferPoly p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hFEval, hg0, hEvalMappedUnits, map_mul, mk_C_eq_algebraMap2, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← hTruncEval]
    rfl
  have hcoeff : ev (PrimeCoordinates.PrimeFieldClosure p) _ T (D p _ J Q) = (κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (PrimeCoordinates.PrimeFieldClosure p) _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2)
        ((perturbedTransferPoly p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_quotient_eq_of_weight_le hQuotientEval hJMem
    rw [hCoeffJ, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (fiberSumTensor (WittVector p S) c' T Θ v (vanishes_on_ideal_map _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hPowCoeffZero : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv,
      one_pow]
  rw [hcoeff, hRingResult S v u, auxiliary_structure_of_components_add, WittVector.mul_coeff_zero, hPowCoeffZero]
  linear_combination (-((κ.evalFrameMonomial 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
    aevalTower (ev (PrimeCoordinates.PrimeFieldClosure p) _ v) (fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2)
      ((perturbedTransferPoly p 𝓜 κ n l E ρ R).coeff J))) * hab

end ArithmeticCore.V.Vojta.TransferCertificate
