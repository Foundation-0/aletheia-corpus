/- Reading edition
Constructs Taylor coefficients for multiplicative Witt perturbations, bounds their
weights, and relates homogeneous chart evaluations to specialization in a truncated
polynomial quotient.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.T.TruncatedWittPerturbationQuotient

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ProjectiveEstimates.WittConstructions
  ProjectiveEstimates.WittConstructions.WittExtension ProjectiveEstimates.WittConstructions.WittSubstitution
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace WittChartTaylor

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : LaurentFrameData Φ η ψ ζ)

theorem map_unit_monomial {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    evalLaurentTerm (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (evalLaurentTerm v u μ) := by
  simp only [evalLaurentTerm, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem unit_monomial_mul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    evalLaurentTerm (v * w) u μ = evalLaurentTerm v u μ * evalLaurentTerm w 1 μ := by
  simp only [evalLaurentTerm, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem map_chart_factor {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.homogeneousFactor b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.homogeneousFactor b D v u f) := by
  simp only [LaurentFrameData.homogeneousFactor, LaurentFrameData.evalBeta, map_unit_monomial, map_mul, map_pow]

theorem chart_factor_mul {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.homogeneousFactor b D (v * w) u f = 𝒞.homogeneousFactor b D v u f * 𝒞.homogeneousFactor b D w 1 f := by
  simp only [LaurentFrameData.homogeneousFactor, LaurentFrameData.evalBeta, unit_monomial_mul, Pi.mul_apply]
  ring

theorem chart_factor_add_degree {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.homogeneousFactor b (D + D') v u f = 𝒞.homogeneousFactor b D v u f * v f.2 ^ D' := by
  simp only [LaurentFrameData.homogeneousFactor, pow_add]
  ring

theorem map_chart_coordinates {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.extendedCoordinates inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.extendedCoordinates inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [LaurentFrameData.extendedCoordinates, Sum.elim_inl, LaurentFrameData.chartCoordinate]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, map_unit_monomial]
  · simp [LaurentFrameData.extendedCoordinates]
  · simp [LaurentFrameData.extendedCoordinates]

theorem chart_coordinates_mul {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.extendedCoordinates inv (v * w) u f i = 𝒞.extendedCoordinates inv v u f i * 𝒞.extendedCoordinates inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [LaurentFrameData.extendedCoordinates, Sum.elim_inl, LaurentFrameData.chartCoordinate]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, unit_monomial_mul]
  · simp only [LaurentFrameData.extendedCoordinates, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [LaurentFrameData.extendedCoordinates, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem chart_coordinates_degree_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    WittAuxiliary.HasWittDegreeBound Ψ 0 m (𝒞.extendedCoordinates inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [LaurentFrameData.extendedCoordinates, Sum.elim_inl, LaurentFrameData.chartCoordinate]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [evalLaurentTerm] using hw μ.1
  · simpa [LaurentFrameData.extendedCoordinates] using hw (inv f.2)
  · simpa [LaurentFrameData.extendedCoordinates] using (hw g).mul (hw (inv f.2))

theorem chart_factor_degree_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittAuxiliary.Filtration2 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittAuxiliary.HasWittDegreeBound Ψ 0 m (𝒞.homogeneousFactor b D w 1 f) := by
  simp only [LaurentFrameData.homogeneousFactor, LaurentFrameData.evalBeta,
      evalLaurentTerm, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).of_eq2 (by ring)
end Classes

abbrev PerturbationPolynomial2 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Fin s => n

abbrev TaylorPolynomialRing (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  CoordPolynomial (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def perturbationFactor (ι : Type) (ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)) :
    CoordinateFamily p Φ (TaylorPolynomialRing p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def liftedWittVariables (ι : Type) : CoordinateFamily p ι (TaylorPolynomialRing p Φ ι s n) :=
  CoordinateFamily.map C (wittVariables p (fun _ : ι => n) (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n))

theorem perturbation_factor_degree_zero (hn : 0 < n) {N : ℝ} {ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J)) (f : Φ) :
    WittAuxiliary.HasWittDegreeBound (WittConstructions.WittSubstitution.levelFiltration (K := PrimeFieldClosure p) (Φ :=
        Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (perturbationFactor ι ρ f) :=
  WittAuxiliary.HasWittDegreeBound.one2.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact WittConstructions.WittSubstitution.map_C_mem_level_zero (hρ f j (by omega))

theorem lifted_witt_variables_degree_one (hn : 0 < n) (N : ℝ) (i : ι) :
    WittAuxiliary.HasWittDegreeBound (WittConstructions.WittSubstitution.levelFiltration (K := PrimeFieldClosure p) (Φ :=
        Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (liftedWittVariables p Φ s n ι i) :=
  fun j hj => by
    rw [liftedWittVariables, CoordinateFamily.map, WittVector.map_coeff, AdditionPullback.wittVariables_coeff (by omega : j < n),
        one_mul]
    exact WittConstructions.WittSubstitution.C_X_mem_level _

theorem perturbed_variables_degree_bound (hn : 0 < n) (N : ℝ)
    {z : CoordinateFamily p ι (TaylorPolynomialRing p Φ ι s n)}
    (hz : ∀ i, WittAuxiliary.HasWittDegreeBound (WittConstructions.WittSubstitution.levelFiltration (K :=
        PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : CoordPolynomial (PrimeFieldClosure p) fun _ : ι => n} (hR : R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) :
    ev (PrimeFieldClosure p) _ z R ∈
      (WittConstructions.WittSubstitution.levelFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ WittConstructions.WittSubstitution.levelFiltration_monotone
      WittConstructions.WittSubstitution.algebraMap_mem_filtration_zero3 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (WittConstructions.WittSubstitution.indexWeight_le_iff p hn a k).1 (mem_weightAtMost_iff.1 hR a ha)
    change WittConstructions.WittSubstitution.pWeight p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def diagonalEval : (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ =>
    n) →ₐ[PrimeFieldClosure p] CoordPolynomial (PrimeFieldClosure p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (PrimeFieldClosure p) _) X

theorem diagonal_eval_monomial (a : WittMultiIndex fun _ : Φ => n) (r : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) :
    diagonalEval p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem diagonal_eval_weight_bound (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittConstructions.WittSubstitution.pWeight p a → H.coeff a = 0)) :
    diagonalEval p Φ n H ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : indexWeight p 1 a ≤ k := by
    rw [WittConstructions.WittSubstitution.indexWeight_le_iff p hn]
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
def mulSubstCoeff (ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)) (J : WittMultiIndex fun _ : Fin s => n)
    (P : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n :=
  diagonalEval p Φ n ((ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n Φ * perturbationFactor Φ ρ) P).coeff J)

theorem mul_subst_coeff_mem_weight_at_most (hn : 0 < n) {N : ℕ} {ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J)) {t : ℕ}
    (J : WittMultiIndex fun _ : Fin s => n) (hIndexJ : indexWeight p 1 J ≤ t) {k : ℕ} {P : CoordPolynomial
        (PrimeFieldClosure p) fun _ : Φ => n}
    (hP : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) : mulSubstCoeff p s n ρ J P ∈ weightAtMost p _ (PrimeFieldClosure p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := perturbed_variables_degree_bound hn (N : ℝ)
    (fun f => ((lifted_witt_variables_degree_one (s := s) hn (N : ℝ) f).mul (perturbation_factor_degree_zero (ι := Φ) hn hρ f)).of_eq2
        (by ring)) hP
  refine diagonal_eval_weight_bound hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_weightAtMost_iff.2 fun b hb => ((mem_weightAtMost_iff.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg N))

variable (p s n) in
def homogeneousTaylorPolynomial {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentFrameData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)) (f : ψ × Φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    TaylorPolynomialRing p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.homogeneousFactor b E (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n (ζ ⊕ Option Φ) * 𝒞.extendedCoordinates inv
        (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f) R

theorem homogeneous_taylor_weight_bound (hn : 0 < n) {N : ℝ} {ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (N * indexWeight p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : LaurentFrameData Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) :
    homogeneousTaylorPolynomial p s n 𝒞 inv b E ρ f R ∈
      (WittConstructions.WittSubstitution.levelFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := WittConstructions.WittSubstitution.levelFiltration (K := PrimeFieldClosure p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, WittAuxiliary.HasWittDegreeBound Ψ 0 (n - 1) (perturbationFactor (ζ ⊕ Option Φ) ρ g) :=
      perturbation_factor_degree_zero hn hρ
  have hCoeffMemF : (𝒞.homogeneousFactor b E (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    WittConstructions.WittSubstitution.pow_mem_filtration_zero2 Ψ
        (by simpa using chart_factor_degree_zero 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have hAux := perturbed_variables_degree_bound hn N (z := liftedWittVariables p Φ s n (ζ ⊕ Option Φ) *
    𝒞.extendedCoordinates inv (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((lifted_witt_variables_degree_one hn N i).mul (chart_coordinates_degree_zero 𝒞 inv hw f i)).of_eq2 (by ring)) hR
  unfold homogeneousTaylorPolynomial
  simpa only [zero_add] using Ψ.mul hCoeffMemF hAux
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

variable (n) in
def evalWittTower (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) :
    (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ι => n) →ₐ[PrimeFieldClosure p] S :=
  aevalTower (ev (PrimeFieldClosure p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def evalTaylorQuotient (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) :
    (TaylorPolynomialRing p Φ ι s n) →ₐ[PrimeFieldClosure p] WittConstructions.WittExtension.TruncatedRing p S s n t :=
  (Ideal.Quotient.mkₐ (PrimeFieldClosure p) _).comp (mapAlgHom (evalWittTower n v y))

theorem eval_taylor_quotient_eq_mk (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S)
    (P : TaylorPolynomialRing p Φ ι s n) :
    evalTaylorQuotient s t v y P = Ideal.Quotient.mk (WittConstructions.WittExtension.truncationIdeal p S s n t)
      (MvPolynomial.map (evalWittTower n v y : (CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ =>
          n) fun _ : ι => n) →+* S)
          P) := rfl

theorem eval_taylor_quotient_map_C (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) (P : PerturbationPolynomial2 p Φ s n) :
    evalTaylorQuotient s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (PrimeFieldClosure p) _
          fun f => WittVector.map (algebraMap S (WittConstructions.WittExtension.TruncatedRing p S s n t))
          (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) =>
            (WittConstructions.WittExtension.truncatedWittVariables p S s n t x.1.1).coeff x.1.2) P := by
  have h : (evalTaylorQuotient (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (PrimeFieldClosure p) _
          fun f => WittVector.map (algebraMap S (WittConstructions.WittExtension.TruncatedRing p S s n t))
          (v f)).toRingHom
        (fun x : CoordIndex (fun _ : Fin s => n) =>
            (WittConstructions.WittExtension.truncatedWittVariables p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [evalTaylorQuotient, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, evalWittTower,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, WittConstructions.WittExtension.mk_C_eq_algebraMap]
      exact (ev_map_eq (IsScalarTower.toAlgHom (PrimeFieldClosure p) S (WittConstructions.WittExtension.TruncatedRing p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [evalTaylorQuotient, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        WittConstructions.WittExtension.truncatedWittVariables, CoordinateFamily.map, WittVector.map_coeff,
            AdditionPullback.witt_variable_coeff_of_lt]
  exact DFunLike.congr_fun h P

theorem map_perturbation_factor (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S)
    (ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)) (f : Φ) :
    WittVector.map (evalTaylorQuotient s t v y).toRingHom (perturbationFactor ι ρ f) =
      WittConstructions.WittExtension.perturbedFamily ρ
          (fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g))
              (WittConstructions.WittExtension.truncatedWittVariables p S s n t) f := by
  rw [perturbationFactor, map_add, map_one, WittConstructions.WittExtension.perturbedFamily]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact eval_taylor_quotient_map_C v y _

theorem truncate_map_lifted_witt_variables (v : CoordinateFamily p Φ S) (y : CoordinateFamily p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (evalTaylorQuotient s t v y).toRingHom
      (liftedWittVariables p Φ s n ι i)) = WittVector.truncate n (WittConstructions.WittExtension.truncatedWittMap p S s n t (y
          i)) := by
  refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
  rw [WittVector.map_coeff, WittConstructions.WittExtension.truncatedWittMap, WittVector.map_coeff,
      liftedWittVariables, CoordinateFamily.map,
    WittVector.map_coeff, AdditionPullback.wittVariables_coeff (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalTaylorQuotient, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, evalWittTower, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        WittConstructions.WittExtension.mk_C_eq_algebraMap]
  rfl

theorem ev_perturbed_family {ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)} (v : CoordinateFamily p Φ S)
    {v' : CoordinateFamily p Φ (WittConstructions.WittExtension.TruncatedRing p S s n t)}
    (hv' : ∀ g, Construction6.coeffsAgreeBelow n (v' g) (WittConstructions.WittExtension.truncatedWittMap p S s n t (v g) *
      WittConstructions.WittExtension.perturbedFamily ρ
          (fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g))
              (WittConstructions.WittExtension.truncatedWittVariables p S s n t) g))
    (P : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) :
    ev (PrimeFieldClosure p) _ v' P = evalTaylorQuotient s t v v
        (ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n Φ * perturbationFactor Φ ρ) P) := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun g => ?_) P
  rw [AdditionPullback.truncate_eq_iff_coeff.2 (hv' g)]
  simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_map_lifted_witt_variables, map_perturbation_factor]

theorem eval_witt_tower_diagonal (v : CoordinateFamily p Φ S)
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : Φ => n) :
    evalWittTower n v v H = ev (PrimeFieldClosure p) _ v (diagonalEval p Φ n H) := by
  have h : evalWittTower n v v = (ev (PrimeFieldClosure p) _ v).comp (diagonalEval p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, evalWittTower, diagonalEval, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, evalWittTower, diagonalEval, aevalTower_X, ev_X]
  exact DFunLike.congr_fun h H

theorem homogeneous_eval_perturbed_chart (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : LaurentFrameData Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : CoordinateFamily p Φ (PerturbationPolynomial2 p Φ s n)} (v : CoordinateFamily p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : CoordinateFamily p Φ (WittConstructions.WittExtension.TruncatedRing p S s n t)}
    (hv' : ∀ g, Construction6.coeffsAgreeBelow n (v' g) (WittConstructions.WittExtension.truncatedWittMap p S s n t (v g) *
      WittConstructions.WittExtension.perturbedFamily ρ
          (fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g))
              (WittConstructions.WittExtension.truncatedWittVariables p S s n t) g))
    (f : ψ × Φ) (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n) :
    leadingProduct (𝒞.homogeneousFactor b E v'
        (fun j => Units.map (WittConstructions.WittExtension.truncatedWittMap p S s n t :
          WittVector p S →* WittVector p (WittConstructions.WittExtension.TruncatedRing p S s n t)) (u j)) f) R
        (𝒞.extendedCoordinates inv v'
          (fun j => Units.map (WittConstructions.WittExtension.truncatedWittMap p S s n t :
            WittVector p S →* WittVector p (WittConstructions.WittExtension.TruncatedRing p S s n t)) (u j)) f) =
      algebraMap S (WittConstructions.WittExtension.TruncatedRing p S s n t) ((𝒞.homogeneousFactor b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        evalTaylorQuotient s t v (𝒞.extendedCoordinates inv v u f) (homogeneousTaylorPolynomial p s n 𝒞 inv b E ρ f R) := by
  set Ψ := evalTaylorQuotient s t v (𝒞.extendedCoordinates inv v u f) with hΨ
  set w := WittConstructions.WittExtension.perturbedFamily ρ
      (fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g))
          (WittConstructions.WittExtension.truncatedWittVariables p S s n t) with hwDef
  set u' := fun j =>
    Units.map (WittConstructions.WittExtension.truncatedWittMap p S s n t : WittVector p S →* WittVector p
        (WittConstructions.WittExtension.TruncatedRing p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (perturbationFactor (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => map_perturbation_factor v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (TaylorPolynomialRing p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (WittConstructions.WittExtension.TruncatedRing p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.homogeneousFactor b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.homogeneousFactor b E v u f).coeff 0) *
        Ψ ((𝒞.homogeneousFactor b E (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.homogeneousFactor b E v' u' f).coeff 0 =
        (𝒞.homogeneousFactor b E
            ((fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← map_chart_factor, ← map_chart_factor]
      refine congrArg (fun x => 𝒞.homogeneousFactor b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, chart_factor_mul, WittVector.mul_coeff_zero, hu', map_chart_factor, WittConstructions.WittExtension.truncatedWittMap,
        WittVector.map_coeff,
      ← hw, ← h1, map_chart_factor, WittVector.map_coeff]
    rfl
  have he : ev (PrimeFieldClosure p) _ (𝒞.extendedCoordinates inv v' u' f) R =
      Ψ (ev (PrimeFieldClosure p) _ (liftedWittVariables p Φ s n (ζ ⊕ Option Φ) * 𝒞.extendedCoordinates inv
          (perturbationFactor (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.extendedCoordinates inv v' u' f i) =
        WittVector.truncate n (𝒞.extendedCoordinates inv
            ((fun g => WittConstructions.WittExtension.truncatedWittMap p S s n t (v g)) * w) u' f i) := by
      rw [← map_chart_coordinates, ← map_chart_coordinates]
      refine congrArg (fun x => 𝒞.extendedCoordinates inv x _ f i) (funext fun g => ?_)
      exact AdditionPullback.truncate_eq_iff_coeff.2 (hv' g)
    rw [e1, chart_coordinates_mul, map_mul, hu', map_chart_coordinates]
    simp only [CoordinateFamily.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_map_lifted_witt_variables]
    congr 1
    all_goals first | rfl | rw [map_chart_coordinates] | rw [← hw, ← h1, map_chart_coordinates]
  rw [leadingProduct, hg, he, homogeneousTaylorPolynomial, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def includeOptionCoords (ζ : Type) : CoordPolynomial (PrimeFieldClosure p) (fun _ : Option Φ =>
    n) →ₐ[PrimeFieldClosure p] CoordPolynomial (PrimeFieldClosure p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (PrimeFieldClosure p) _ fun o => wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr o)

theorem ev_include_option_coords {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : CoordinateFamily p (ζ ⊕ Option Φ) S)
    (X : CoordPolynomial (PrimeFieldClosure p) fun _ : Option Φ => n) :
    ev (PrimeFieldClosure p) _ z (includeOptionCoords p n ζ X) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (PrimeFieldClosure p) _ z).comp (includeOptionCoords p n ζ) = ev (PrimeFieldClosure p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, includeOptionCoords, ev_X]
    rw [AdditionPullback.wittVariables_coeff (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

theorem include_option_coords_weight_bound {ζ : Type} (hn : 0 < n) {X : CoordPolynomial (PrimeFieldClosure p) fun _ :
    Option Φ => n} {c : ℝ}
    (hX : X ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c) : includeOptionCoords p n ζ X ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c := by
  have h : aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittAuxiliary.weightFiltration2 (PrimeFieldClosure p) fun v : CoordIndex (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ a)
      (fun v : CoordIndex (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [AdditionPullback.wittVariables_coeff v.2]
      exact WittAuxiliary.X_mem_weightFiltration _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (WittConstructions.WittSubstitution.indexWeight_le_iff p hn a c).1 (mem_weightAtMost_iff.1 hX a ha))
  have e : includeOptionCoords p n ζ X = aeval (fun v : CoordIndex (fun _ : Option Φ => n) =>
      (wittVariables p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_weightAtMost_iff]
  intro b hb
  rw [WittConstructions.WittSubstitution.indexWeight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem clear_chart_tower_coefficients [Finite Φ] (clear : WittPerturbations.WittHomogenization) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : LaurentFrameData Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : CoordPolynomial (CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < WittConstructions.WittSubstitution.pWeight p a → H.coeff a = 0)) :
    ∃ R' : CoordPolynomial (PrimeFieldClosure p) (fun _ : ζ ⊕ Option Φ =>
        n), R' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (v : CoordinateFamily p Φ S) (u : η → (WittVector p S)ˣ),
        ev (PrimeFieldClosure p) _ (𝒞.extendedCoordinates inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          evalWittTower n v (𝒞.extendedCoordinates inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n) (hh : h ∈ weightAtMost p _ (PrimeFieldClosure p) 1 c) =>
      clear p (PrimeFieldClosure p) Φ n c h hn hh
  choose coeffLift2 hCoeffLiftSupport hCF4 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * includeOptionCoords p n ζ (coeffLift2 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : indexWeight p 1 a ≤ k := by
      rw [WittConstructions.WittSubstitution.indexWeight_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ =>
        n) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k := by
      rw [mem_weightAtMost_iff]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := include_option_coords_weight_bound (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_weightAtMost_iff.2 fun b hb => le_of_eq (mem_exactWeight_iff.1 (hCoeffLiftSupport (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_weightAtMost h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : WittMultiIndex fun _ : ζ ⊕ Option Φ => n) (r : CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => n),
        evalWittTower n v (𝒞.extendedCoordinates inv v u f) (monomial a r) =
          ev (PrimeFieldClosure p) _ v r * ev (PrimeFieldClosure p) _ (𝒞.extendedCoordinates inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (PrimeFieldClosure p) (fun _ : Φ => n) v).toRingHom
          (fun x : CoordIndex (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.extendedCoordinates inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.extendedCoordinates inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, ev_include_option_coords, e, hCF4 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end WittChartTaylor

end ArithBounds.ProjectiveEstimates.OrderedLevels
