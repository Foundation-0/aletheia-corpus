/- Reading edition
Bounds Taylor coefficients of multiplicatively perturbed Witt coordinates and derives
evaluation formulas for homogeneous Laurent frame expressions in truncated polynomial
quotients.
-/

import P.Vojta.L.LaurentFrameAuxiliaryAndHeightHypotheses
import P.Vojta.J.JetBoundFiltrationAndTruncatedRing

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.Lifts3
open ArithmeticCore.V.Lifts3.TaylorQuotient ArithmeticCore.V.Lifts3.WeightBounds2
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : MonomialChartData Φ η ψ ζ)

private theorem eval_laurent_term_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    evalLaurentMonomial (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (evalLaurentMonomial v u μ) := by
  simp only [evalLaurentMonomial, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem eval_laurent_term_mul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    evalLaurentMonomial (v * w) u μ = evalLaurentMonomial v u μ * evalLaurentMonomial w 1 μ := by
  simp only [evalLaurentMonomial, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

private theorem homogeneous_factor_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.frameScale b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.frameScale b D v u f) := by
  simp only [MonomialChartData.frameScale, MonomialChartData.evalBeta, eval_laurent_term_map, map_mul, map_pow]

private theorem homogeneous_factor_mul {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.frameScale b D (v * w) u f = 𝒞.frameScale b D v u f * 𝒞.frameScale b D w 1 f := by
  simp only [MonomialChartData.frameScale, MonomialChartData.evalBeta, eval_laurent_term_mul, Pi.mul_apply]
  ring

private theorem homogeneous_factor_add_degree {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.frameScale b (D + D') v u f = 𝒞.frameScale b D v u f * v f.2 ^ D' := by
  simp only [MonomialChartData.frameScale, pow_add]
  ring

private theorem extended_coordinates_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.normalizedFrameCoords inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.normalizedFrameCoords inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [MonomialChartData.normalizedFrameCoords, Sum.elim_inl, MonomialChartData.evalLaurentEntry]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, eval_laurent_term_map]
  · simp [MonomialChartData.normalizedFrameCoords]
  · simp [MonomialChartData.normalizedFrameCoords]

private theorem extended_coordinates_mul {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.normalizedFrameCoords inv (v * w) u f i = 𝒞.normalizedFrameCoords inv v u f i * 𝒞.normalizedFrameCoords inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [MonomialChartData.normalizedFrameCoords, Sum.elim_inl, MonomialChartData.evalLaurentEntry]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, eval_laurent_term_mul]
  · simp only [MonomialChartData.normalizedFrameCoords, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [MonomialChartData.normalizedFrameCoords, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem extended_coordinates_has_witt_degree_bound {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WittAuxiliary.HasWittDegreeBound Ψ 0 m (𝒞.normalizedFrameCoords inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [MonomialChartData.normalizedFrameCoords, Sum.elim_inl, MonomialChartData.evalLaurentEntry]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [evalLaurentMonomial] using hw μ.1
  · simpa [MonomialChartData.normalizedFrameCoords] using hw (inv f.2)
  · simpa [MonomialChartData.normalizedFrameCoords] using (hw g).mul (hw (inv f.2))

private theorem homogeneous_factor_has_witt_degree_bound {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittAuxiliary.HasWittDegreeBound Ψ 0 m (𝒞.frameScale b D w 1 f) := by
  simp only [MonomialChartData.frameScale, MonomialChartData.evalBeta, evalLaurentMonomial, Pi.one_apply, one_zpow, Finset.prod_const_one,
      Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).of_eq2 (by ring)
end Classes

private abbrev DoubleWittPolynomial (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev TripleWittPolynomial (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def liftedTaylorFamily (ι : Type) (ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)) :
    CoordinateFamily p Φ (TripleWittPolynomial p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def liftedWittVariables (ι : Type) : CoordinateFamily p ι (TripleWittPolynomial p Φ ι s n) :=
  CoordinateFamily.map C (wittVariables p (fun _ : ι => n) (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n))

private theorem lifted_taylor_family_has_witt_degree_bound (hn : 0 < n) {N : ℝ} {ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J)) (f : Φ) :
    WittAuxiliary.HasWittDegreeBound (tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1)
        (liftedTaylorFamily ι ρ f) :=
  WittAuxiliary.HasWittDegreeBound.one2.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact coeff_mem_weightAtMost2 (hρ f j (by omega))

private theorem lifted_variables_has_witt_degree_bound (hn : 0 < n) (N : ℝ) (i : ι) :
    WittAuxiliary.HasWittDegreeBound (tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1)
        (liftedWittVariables p Φ s n ι i) :=
  fun j hj => by
    rw [liftedWittVariables, CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff (by omega : j < n),
        one_mul]
    exact C_X_mem_filtration _

private theorem ev_mem_triple_filtration (hn : 0 < n) (N : ℝ)
    {z : CoordinateFamily p ι (TripleWittPolynomial p Φ ι s n)}
    (hz : ∀ i, WittAuxiliary.HasWittDegreeBound (tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : CoordPolynomial (PrimeFieldClosure p) fun _ : ι => n} (hR : R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) :
    ev (PrimeFieldClosure p) _ z R ∈
      (tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ tripleFiltration_monotone algebraMap_mem_triple (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (index_weight_le_iff p hn a k).1 (mem_weightAtMost_iff.1 hR a ha)
    change perturbationWeight p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def diagonalEval : (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[PrimeFieldClosure p] CoordPolynomial (PrimeFieldClosure p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (PrimeFieldClosure p) _) X

private theorem diagonal_eval_monomial (a : WittMultiIndex fun _ : Φ => n) (r : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) :
    diagonalEval p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem diagonal_eval_mem_weight_at_most (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < perturbationWeight p a → H.coeff a = 0)) :
    diagonalEval p Φ n H ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : indexWeight p 1 a ≤ k := by
    rw [index_weight_le_iff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k := by
    rw [mem_weightAtMost_iff]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [diagonal_eval_monomial]
  exact mul_mem_weightAtMost (hH a).1 h1

variable (p s n) in
private def perturbationCoeff (ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)) (J : WittMultiIndex fun _ : Fin s => n)
    (P : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n :=
  diagonalEval p Φ n ((ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n Φ * liftedTaylorFamily Φ ρ) P).coeff J)

private theorem perturbation_coeff_mem_weight_at_most (hn : 0 < n) {N : ℕ} {ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J)) {t : ℕ}
    (J : WittMultiIndex fun _ : Fin s => n) (hIndexJ : indexWeight p 1 J ≤ t) {k : ℕ} {P : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n}
    (hP : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) : perturbationCoeff p s n ρ J P ∈ weightAtMost p _ (PrimeFieldClosure p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := ev_mem_triple_filtration hn (N : ℝ)
    (fun f => ((lifted_variables_has_witt_degree_bound (s := s) hn (N : ℝ) f).mul (lifted_taylor_family_has_witt_degree_bound (ι := Φ) hn hρ f)).of_eq2
        (by ring)) hP
  refine diagonal_eval_mem_weight_at_most hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg N))

variable (p s n) in
private def homogeneousPerturbation {η ψ ζ : Type} [Fintype η] (𝒞 : MonomialChartData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)) (f : ψ × Φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    TripleWittPolynomial p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.frameScale b E (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n (ζ ⊕ Option Φ) * 𝒞.normalizedFrameCoords inv
        (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem homogeneous_perturbation_mem_filtration (hn : 0 < n) {N : ℝ} {ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : MonomialChartData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) :
    homogeneousPerturbation p s n 𝒞 inv b E ρ f R ∈
      (tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := tripleFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (liftedTaylorFamily (ζ ⊕ Option Φ) ρ g) := lifted_taylor_family_has_witt_degree_bound hn hρ
  have hCoeffMemF : (𝒞.frameScale b E (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_filtration_zero3 Ψ (by simpa using homogeneous_factor_has_witt_degree_bound 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have hAux := ev_mem_triple_filtration hn N (z := liftedWittVariables p Φ s n (ζ ⊕ Option Φ) *
    𝒞.normalizedFrameCoords inv (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((lifted_variables_has_witt_degree_bound hn N i).mul (extended_coordinates_has_witt_degree_bound 𝒞 inv hw f i)).of_eq2 (by ring)) hR
  unfold homogeneousPerturbation
  simpa only [zero_add] using Ψ.mul hCoeffMemF hAux
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

variable (n) in
private def evalWittTower (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) :
    (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PrimeFieldClosure p] S :=
  aevalTower (ev (PrimeFieldClosure p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def truncEval (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) :
    (TripleWittPolynomial p Φ ι s n) →ₐ[PrimeFieldClosure p] TruncQuotient p S s n t :=
  (Ideal.Quotient.mkₐ (PrimeFieldClosure p) _).comp (mapAlgHom (evalWittTower n v y))

private theorem trunc_eval_eq_quotient_mk_map (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S)
    (P : TripleWittPolynomial p Φ ι s n) :
    truncEval s t v y P = Ideal.Quotient.mk (weightIdeal p S s n t)
      (MvPolynomial.map (evalWittTower n v y : (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

private theorem trunc_eval_map_C (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) (P : DoubleWittPolynomial p Φ s n) :
    truncEval s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PrimeFieldClosure p) _ fun f => WittVector.map (algebraMap S (TruncQuotient p S s n t))
          (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncWittFamily p S s n t x.1.1).coeff x.1.2) P := by
  have h : (truncEval (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PrimeFieldClosure p) _ fun f => WittVector.map (algebraMap S (TruncQuotient p S s n t))
          (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) => (truncWittFamily p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [truncEval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, evalWittTower,
          aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C]
      exact (ev_map_eq (IsScalarTower.toAlgHom (PrimeFieldClosure p) S (TruncQuotient p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [truncEval, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
          truncWittFamily, CoordinateFamily.map,
        WittVector.map_coeff, AdditionPullback.witt_variable_coeff_of_lt]
  exact DFunLike.congr_fun h P

private theorem map_lifted_taylor_family (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S)
    (ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)) (f : Φ) :
    WittVector.map (truncEval s t v y).toRingHom (liftedTaylorFamily ι ρ f) =
      taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) f := by
  rw [liftedTaylorFamily, map_add, map_one, taylorFamily]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact trunc_eval_map_C v y _

private theorem truncate_map_lifted_witt_variables (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (truncEval s t v y).toRingHom
        (liftedWittVariables p Φ s n ι i)) =
      WittVector.truncate n (truncMap p S s n t (y i)) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, truncMap, WittVector.map_coeff, liftedWittVariables, CoordinateFamily.map,
      WittVector.map_coeff,
    AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    truncEval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, evalWittTower,
        aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, quotient_mk_C]
  rfl

private theorem ev_eq_trunc_eval_of_taylor {ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)} (v : CoordinateFamily p Φ S)
    {v' : CoordinateFamily p Φ (TruncQuotient p S s n t)}
    (hv' : ∀ g, WittCoeffAgreement2 n (v' g) (truncMap p S s n t (v g) *
      taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) g))
    (P : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) :
    ev (PrimeFieldClosure p) _ v' P = truncEval s t v v
        (ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n Φ * liftedTaylorFamily Φ ρ) P) := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun g => ?_) P
  rw [AdditionPullback.truncate_eq_iff_coeff.2 (hv' g)]
  simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_map_lifted_witt_variables, map_lifted_taylor_family]

private theorem eval_diagonal_eq_ev (v : CoordinateFamily p Φ S)
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) :
    evalWittTower n v v H = ev (PrimeFieldClosure p) _ v (diagonalEval p Φ n H) := by
  have h : evalWittTower n v v = (ev (PrimeFieldClosure p) _ v).comp (diagonalEval p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, evalWittTower, diagonalEval, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, evalWittTower, diagonalEval, aevalTower_X, ev_X]
  exact DFunLike.congr_fun h H

private theorem ev_homogeneous_perturbation (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : MonomialChartData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : CoordinateFamily p Φ (DoubleWittPolynomial p Φ s n)} (v : CoordinateFamily p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : CoordinateFamily p Φ (TruncQuotient p S s n t)}
    (hv' : ∀ g, WittCoeffAgreement2 n (v' g) (truncMap p S s n t (v g) *
      taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) g))
    (f : ψ × Φ) (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    scaledWittEval (𝒞.frameScale b E v'
        (fun j => Units.map (truncMap p S s n t :
            WittVector p S →* WittVector p (TruncQuotient p S s n t)) (u j)) f) R
        (𝒞.normalizedFrameCoords inv v'
          (fun j => Units.map (truncMap p S s n t :
              WittVector p S →* WittVector p (TruncQuotient p S s n t)) (u j)) f) =
      algebraMap S (TruncQuotient p S s n t) ((𝒞.frameScale b E v u f).coeff 0 ^ p ^ (n - 1)) *
        truncEval s t v (𝒞.normalizedFrameCoords inv v u f) (homogeneousPerturbation p s n 𝒞 inv b E ρ f R) := by
  set Ψ := truncEval s t v (𝒞.normalizedFrameCoords inv v u f) with hΨ
  set w := taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) with hwDef
  set u' := fun j =>
    Units.map (truncMap p S s n t : WittVector p S →* WittVector p (TruncQuotient p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (liftedTaylorFamily (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => map_lifted_taylor_family v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (TripleWittPolynomial p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (TruncQuotient p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.frameScale b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.frameScale b E v u f).coeff 0) *
        Ψ ((𝒞.frameScale b E (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.frameScale b E v' u' f).coeff 0 =
        (𝒞.frameScale b E ((fun g => truncMap p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← homogeneous_factor_map, ← homogeneous_factor_map]
      refine congrArg (fun x => 𝒞.frameScale b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, homogeneous_factor_mul, WittVector.mul_coeff_zero, hu', homogeneous_factor_map, truncMap, WittVector.map_coeff,
        ← hw, ← h1,
      homogeneous_factor_map, WittVector.map_coeff]
    rfl
  have he : ev (PrimeFieldClosure p) _ (𝒞.normalizedFrameCoords inv v' u' f) R =
      Ψ (ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n (ζ ⊕ Option Φ) * 𝒞.normalizedFrameCoords inv
          (liftedTaylorFamily (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.normalizedFrameCoords inv v' u' f i) =
        WittVector.truncate n (𝒞.normalizedFrameCoords inv
            ((fun g => truncMap p S s n t (v g)) * w) u' f i) := by
      rw [← extended_coordinates_map, ← extended_coordinates_map]
      refine congrArg (fun x => 𝒞.normalizedFrameCoords inv x _ f i) (funext fun g => ?_)
      exact AdditionPullback.truncate_eq_iff_coeff.2 (hv' g)
    rw [e1, extended_coordinates_mul, map_mul, hu', extended_coordinates_map]
    simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_lifted_witt_variables]
    congr 1
    all_goals first | rfl | rw [extended_coordinates_map] | rw [← hw, ← h1, extended_coordinates_map]
  rw [scaledWittEval, hg, he, homogeneousPerturbation, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def liftInr (ζ : Type) : CoordPolynomial (PrimeFieldClosure p) (fun _ : Option Φ => n) →ₐ[PrimeFieldClosure p] CoordPolynomial (PrimeFieldClosure p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (PrimeFieldClosure p) _ fun o => wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr o)

private theorem ev_lift_inr {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : CoordinateFamily p (ζ ⊕ Option Φ) S)
    (X : CoordPolynomial (PrimeFieldClosure p) fun _ : Option Φ => n) :
    ev (PrimeFieldClosure p) _ z (liftInr p n ζ X) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PrimeFieldClosure p) _ z).comp (liftInr p n ζ) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, liftInr, ev_X]
    rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

private theorem lift_inr_mem_weight_at_most {ζ : Type} (hn : 0 < n) {X : CoordPolynomial (PrimeFieldClosure p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c) : liftInr p n ζ X ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c := by
  have h : aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittAuxiliary.weightFiltration2 (PrimeFieldClosure p) fun v : CoordIndex (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ a)
      (fun v : CoordIndex (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [AdditionPullback.wittVariables_coeff v.2]
      exact WittAuxiliary.X_mem_weightFiltration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (index_weight_le_iff p hn a c).1 (mem_weightAtMost_iff.1 hX a ha))
  have e : liftInr p n ζ X = aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_weightAtMost_iff]
  intro b hb
  rw [index_weight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem exists_cleared_extended_eval [Finite Φ] (clear : HomogeneousClearing) (hn : 0 < n) {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : MonomialChartData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < perturbationWeight p a → H.coeff a = 0)) :
    ∃ R' : CoordPolynomial (PrimeFieldClosure p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (v : CoordinateFamily p Φ S) (u : η → (WittVector p S)ˣ),
        ev (PrimeFieldClosure p) _ (𝒞.normalizedFrameCoords inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          evalWittTower n v (𝒞.normalizedFrameCoords inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) (hh : h ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c) =>
      clear p (PrimeFieldClosure p) Φ n c h hn hh
  choose coeffLift2 hCoeffLiftSupport hCF4 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * liftInr p n ζ (coeffLift2 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : indexWeight p 1 a ≤ k := by
      rw [index_weight_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k := by
      rw [mem_weightAtMost_iff]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := lift_inr_mem_weight_at_most (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_weightAtMost_iff.2 fun b hb => le_of_eq (mem_exactWeight_iff.1 (hCoeffLiftSupport (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_weightAtMost h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : WittMultiIndex fun _ : ζ ⊕ Option Φ => n) (r : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n),
        evalWittTower n v (𝒞.normalizedFrameCoords inv v u f) (monomial a r) =
          ev (PrimeFieldClosure p) _ v r * ev (PrimeFieldClosure p) _ (𝒞.normalizedFrameCoords inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (PrimeFieldClosure p) (fun _ : Φ => n) v).toRingHom
          (fun x : CoordIndex (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.normalizedFrameCoords inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.normalizedFrameCoords inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, ev_lift_inr, e, hCF4 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem mul_bound_mul_le_forward_step {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hGrowth⟩, hGrowthAux⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hGrowth y))
  have hIdLeG : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hIdLeG 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hGrowthAux _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

private theorem ev_add_trunc_witt_family (T : CoordinateFamily p (Fin s) S) (N : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) :
    ev (PrimeFieldClosure p) _ ((fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t) N =
      Ideal.Quotient.mk _ (ev (PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) N) := by
  have e : (fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t =
      CoordinateFamily.map (Ideal.Quotient.mkₐ (PrimeFieldClosure p) (weightIdeal p S s n t) :
        (CoordPolynomial S fun _ : Fin s => n) →+* TruncQuotient p S s n t) (CoordinateFamily.map C T + wittVariables p _ S) := by
    rw [CoordinateFamily.map_add2]
    congr 1
  rw [e, ← ev_map_eq, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_ev_add_witt_variables (T : CoordinateFamily p (Fin s) S) (N : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n)
    (J : WittMultiIndex fun _ : Fin s => n) :
    (ev (PrimeFieldClosure p) _ (CoordinateFamily.map C T + wittVariables p _ S) N).coeff J = ev (PrimeFieldClosure p) _ T (D p _ J N) := by
  classical
  rw [ev_add_taylor (CoordinateFamily.map C T) (wittVariables p _ S) N (s := insert J (wittAdditionPullback p _ (PrimeFieldClosure p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [witt_coordinate_eval_eq, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [witt_coordinate_eval_eq, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem operators_from_witt_perturbations : WittProductDerivativeStep := by
  intro clear a G G' hClearProp hUniversal2 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨fiberSumTensor, hcomp, hBounded⟩ := hvalid
  obtain ⟨N, hNG, hN⟩ := hUniversal2 γ Φ Unit s 𝓜 I g fiberSumTensor hcomp hBounded
  refine ⟨n * N * t, mul_bound_mul_le_forward_step hClearProp hNG, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hRhoProp⟩ := hN p (PrimeFieldClosure p) n (t + 1) c hn hc
  have hRhoCoeffMem : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((N : ℝ) * indexWeight p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hWittFamilySpec : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
      (Θ : WittVector p S)
      (v : CoordinateFamily p Φ S), IsWittPoint 𝓜 p c T Θ v → ∃ (thetaBase2 : WittVector p (TruncQuotient p S s n t))
        (v' : CoordinateFamily p Φ (TruncQuotient p S s n t)),
        IsWittPoint 𝓜 p c ((fun i => truncMap p S s n t (T i)) + truncWittFamily p S s n t) thetaBase2 v' ∧
        ∀ g, WittCoeffAgreement2 n (v' g) (truncMap p S s n t (v g) *
          taylorFamily ρ (fun g => truncMap p S s n t (v g)) (truncWittFamily p S s n t) g) := by
    intro S _ _ T Θ v hLocalFactor2
    have hc' : ∀ g, truncMap p S s n t (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) =
        WittVector.map (algebraMap (PrimeFieldClosure p) (TruncQuotient p S s n t)) (c g) := fun g => by
      ext j
      simp only [truncMap, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PrimeFieldClosure p) S (TruncQuotient p S s n t) _).symm
    have hResult := isPoint_map 𝓜 (truncMap p S s n t) hLocalFactor2
    simp only [hc'] at hResult
    have hHighWeight : ∀ J' : WittMultiIndex fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ indexWeight p 1 J' →
        ev (PrimeFieldClosure p) _ (truncWittFamily p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [map_monomial_eq, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hRhoProp (TruncQuotient p S s n t) (fun i => truncMap p S s n t (T i))
      (truncWittFamily p S s n t) (truncMap p S s n t Θ) (fun f => truncMap p S s n t (v f)) hResult hHighWeight
  refine ⟨fun J P => perturbationCoeff p s n ρ J P, fun J hIndexJ => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := perturbation_coeff_mem_weight_at_most hn hRhoCoeffMem J hIndexJ hP
    refine mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hRProp⟩ := hP f
    have hY := homogeneous_perturbation_mem_filtration (s := s) hn hRhoCoeffMem 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((homogeneousPerturbation p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < perturbationWeight p a →
          ((homogeneousPerturbation p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hRPrimeMem, hRPrimeProp⟩ := exists_cleared_extended_eval clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hRPrimeMem, ?_⟩
    intro S _ _ T Θ v u hLocalFactor2
    obtain ⟨thetaBase2, v', hvSpec6, hv'⟩ := hWittFamilySpec S T Θ v hLocalFactor2
    have hUnitsMapAux := hRProp (TruncQuotient p S s n t) _ thetaBase2 v'
      (fun j => Units.map (truncMap p S s n t :
          WittVector p S →* WittVector p (TruncQuotient p S s n t)) (u j)) hvSpec6
    rw [ev_eq_trunc_eval_of_taylor v hv', ev_homogeneous_perturbation hn 𝒞 𝓜.inv b E v u hv' f R, trunc_eval_eq_quotient_mk_map,
      trunc_eval_eq_quotient_mk_map, ← quotient_mk_C, ← map_mul] at hUnitsMapAux
    have hcoeff := coeff_eq_of_quotient_eq hUnitsMapAux hIndexJ
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        eval_diagonal_eq_ev] at hcoeff
    have hh := (fiberSumTensor (WittVector p S) _ T Θ v (vanishesOnIdeal_map2 _ hc) hLocalFactor2.1 hLocalFactor2.2.1 hLocalFactor2.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hCoeffPow : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (PrimeFieldClosure p) _ v (diagonalEval p Φ n _) = _
    rw [hcoeff, scaledWittEval, hRPrimeProp S v u, homogeneous_factor_add_degree, WittVector.mul_coeff_zero, hCoeffPow]
    linear_combination (-((𝒞.frameScale b E v u f).coeff 0 ^ p ^ (n - 1) *
      evalWittTower n v (𝒞.normalizedFrameCoords 𝓜.inv v u f)
          ((homogeneousPerturbation p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro hUniversal3 P P' heightBoundProd S _ _ T Θ v hLocalFactor2
    obtain ⟨thetaBase2, v', hvSpec6, hv'⟩ := hWittFamilySpec S T Θ v hLocalFactor2
    have h := heightBoundProd _ _ thetaBase2 v' hvSpec6
    rw [ev_eq_trunc_eval_of_taylor v hv', ev_eq_trunc_eval_of_taylor v hv', ← map_mul, ev_add_trunc_witt_family, trunc_eval_eq_quotient_mk_map] at h
    have hcoeff := coeff_eq_of_quotient_eq h hIndexJ
    rw [coeff_ev_add_witt_variables, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, eval_diagonal_eq_ev, eval_diagonal_eq_ev]
    rfl

end ArithmeticCore.V.FourPointHypotheses
