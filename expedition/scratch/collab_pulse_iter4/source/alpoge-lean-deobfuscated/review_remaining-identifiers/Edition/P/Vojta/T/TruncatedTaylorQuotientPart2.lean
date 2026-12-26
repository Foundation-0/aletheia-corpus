/- Reading edition
Builds the quotient of Witt coordinate polynomials by high weight monomials with truncated
evaluation maps, proves compatibility with coefficients and truncation, and combines
geometric lifting with clearing to obtain the Taylor quotient statement.
-/

module
public import P.Vojta.W.WittTowerWeightFiltrationPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)

namespace FiltrationLiftExists
open Final3

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)

theorem isPoint_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPoint2 𝓜 c T Θ v) :
    IsPoint2 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evaluationHom2 (fun g => f (c g)) (fun i => f (T i)) P = f (evaluationHom2 c T P) := fun P => by
    rw [evaluationHom2, evaluationHom2, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalCoeffPoly (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalCoeffPoly c T Θ a) := fun a => by
    rw [evalCoeffPoly, evalCoeffPoly, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem vanishesOnIdeal_map2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : VanishesOnIdeal I c) : VanishesOnIdeal I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem witt_coordinate_eval_eq {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : CoordinateFamily p ι S)
    (Q : CoordPolynomial K dep) : ev K dep (CoordinateFamily.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_eq (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def weightIdeal : Ideal (CoordPolynomial S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ indexWeight p 1 J})

abbrev TruncQuotient : Type := CoordPolynomial S (fun _ : Fin s => n) ⧸ weightIdeal p S s n t

def truncWittFamily : CoordinateFamily p (Fin s) (TruncQuotient p S s n t) := CoordinateFamily.map (Ideal.Quotient.mk _) (wittVariables p _ S)

def truncMap : WittVector p S →+* WittVector p (TruncQuotient p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem map_monomial_eq {K : Type} [CommRing K] [Algebra K S] (Q : CoordPolynomial K fun _ : Fin s => n) :
    ev K _ (truncWittFamily p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← witt_coordinate_eval_eq p]
  exact (ev_map_eq (Ideal.Quotient.mkₐ K (weightIdeal p S s n t)) (wittVariables p _ S) Q).symm

theorem quotient_mk_C (x : S) : Ideal.Quotient.mk (weightIdeal p S s n t) (C x) = algebraMap S (TruncQuotient p S s n t) x := rfl

theorem coeff_eq_of_quotient_eq {P P' : CoordPolynomial S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (weightIdeal p S s n t) P = Ideal.Quotient.mk _ P') {J : WittMultiIndex fun _ : Fin s => n}
    (hIndexJ : indexWeight p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, weightIdeal, mem_ideal_span_monomial_image] at h
  by_contra hNonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNonzero)
  have : indexWeight p 1 J' ≤ indexWeight p 1 J := by
    rw [← add_tsub_cancel_of_le hle, multiIndexWeight_add]
    exact le_add_of_nonneg_right (indexWeight_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ indexWeight p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameExponentData Φ B s)

variable (n) in
def towerEvalHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) :
    CoordPolynomial (CoordPolynomial K fun _ : Φ => n) (fun _ : TowerConstants2 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.expTower 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def towerQuotientHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : TowerConstants2 Φ s => n) fun _ : Fin s => n) →ₐ[K] TruncQuotient p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerEvalHom 𝓜 n κ v u))

theorem towerQuotientHom_map_C (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) (P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n) :
    towerQuotientHom 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (TruncQuotient p S s n t)) (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncWittFamily p S s n t x.1.1).coeff x.1.2) P := by
  have h : (towerQuotientHom (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (TruncQuotient p S s n t)) (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncWittFamily p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [towerQuotientHom, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerEvalHom, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C]
      exact (ev_map_eq (IsScalarTower.toAlgHom K S (TruncQuotient p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [towerQuotientHom, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, truncWittFamily, CoordinateFamily.map,
        WittVector.map_coeff, AdditionPullback.witt_variable_coeff_of_lt]
  exact DFunLike.congr_fun h P

def taylorFamily {A : Type} [CommRing A] [Algebra K A] (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (w : CoordinateFamily p Φ A) (ε : CoordinateFamily p (Fin s) A) : CoordinateFamily p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : CoordIndex (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem map_towerQuotientHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (towerQuotientHom (K := K) (n := n) 𝓜 t κ v u).toRingHom (shiftedFamily2 p n ρ f) =
      taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) f := by
  rw [shiftedFamily2, map_add, map_one, taylorFamily]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact towerQuotientHom_map_C 𝓜 κ v u _

theorem truncate_map_towerQuotientHom (v : CoordinateFamily p Φ S) (u : Bool → (WittVector p S)ˣ) (i : TowerConstants2 Φ s) :
    WittVector.truncate n (WittVector.map (towerQuotientHom (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (liftedWittVariables2 p n i)) = WittVector.truncate n (truncMap p S s n t (κ.expTower 𝓜 v u i)) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, truncMap, WittVector.map_coeff, liftedWittVariables2, CoordinateFamily.map, WittVector.map_coeff,
    AdditionPullback.wittVariables_coeff (dep := fun _ : TowerConstants2 Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, towerQuotientHom, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, towerEvalHom, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C]
  rfl
end Main

end FiltrationLiftExists

open FiltrationLiftExists Final3 in
theorem taylor_quotient_of_lift_and_clearing : TaylorFromLift := by
  intro hUniformBound clear γ Φ B _ s 𝓜 I hModelCondition hcomp n t hn
  obtain ⟨N, hN⟩ := hUniformBound γ Φ B s 𝓜 I hModelCondition hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J hIndexJ => ?_⟩
  obtain ⟨ρ, hρ, hRhoResult⟩ := hN p (PrimeCoordinates.PrimeFieldClosure p) n (t + 1) c hn hc
  have hG := auxiliaryTowerEval_mem_filtration 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < pPowerWeight p a → ((auxiliaryTowerEval p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg N)), (hG J a).2⟩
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
    have := coeff_eq_of_quotient_eq hQuotientEval hIndexJ
    rw [hCoeffEval, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (hModelCondition (WittVector p S) c' T Θ v (vanishesOnIdeal_map2 _ hc) h1 h2 h3).2.1 κ.top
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

end ArithmeticCore.V.WittConstruction
