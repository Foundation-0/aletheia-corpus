/- Reading edition
Constructs the universal ring of invertible frames intertwining Lie structure constants
and the grading, proves its universal property, finite presentation and smoothness away
from bad primes, yielding a conditional uniform torsion bound.
-/

import Mathlib
import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix MvPolynomial
open normProduct (GradedPairingData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : GradedPairingData} {n N : ℕ}

theorem ad_map_comp2 (P : isChartPlace A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : Vec2 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [isChartPlace.ad, continuous_ad, Matrix.sum_apply, map_sum]

theorem ad_map8 (L : LieLattice2 N) (ψ : B →+* B') (x : Vec2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem grading_map2 (ψ : B →+* B') : (intervalGrading s B).map ψ = intervalGrading s B' := by
  ext i j; by_cases h : i = j <;> simp [intervalGrading, diagonal_apply, h]

theorem ad_mulVec_eq_sum (L : LieLattice2 N) (g : SquareMatrix N B) (x : Vec2 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem chart_ad_single (P : isChartPlace A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [isChartPlace.ad, continuous_ad, Pi.single_apply]

theorem frameCondition_of_basis {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = intervalGrading s B * g) :
    IsCompatibleGauge P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [isChartPlace.ad, continuous_ad, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [ad_mulVec_eq_sum, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem frameCondition_basis_eq {P : isChartPlace A s.N n} {φ : A →+* B} {g : SquareMatrix s.N B} (h : IsCompatibleGauge P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [chart_ad_single] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev MatrixCoordRing := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def genericMatrix3 : SquareMatrix N (MatrixCoordRing A N) := Matrix.of fun i j => X (i, j)

variable (P : isChartPlace A s.N n)

def frameIdeal : Ideal (MatrixCoordRing A s.N) := Ideal.span
  ({r | ∃ i a b, r = (genericMatrix3 A s.N * (P.c i).map (algebraMap A (MatrixCoordRing A s.N)) -
      ad s.L (MatrixCoordRing A s.N) (fun a => genericMatrix3 A s.N a i) * genericMatrix3 A s.N) a b} ∪
    {r | ∃ a b, r = (genericMatrix3 A s.N * P.ad (algebraMap A (MatrixCoordRing A s.N)) (algebraMap A _ ∘ P.h) - intervalGrading s (MatrixCoordRing A s.N) * genericMatrix3 A s.N) a b})

abbrev FrameRing (w : MatrixCoordRing A s.N) := Localization.Away (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w))

def frameQuotientMap (w : MatrixCoordRing A s.N) : MatrixCoordRing A s.N →+* FrameRing P w :=
  (algebraMap (MatrixCoordRing A s.N ⧸ frameIdeal P) (FrameRing P w)).comp (Ideal.Quotient.mk (frameIdeal P))

def frameBaseMap (w : MatrixCoordRing A s.N) : A →+* FrameRing P w := (frameQuotientMap P w).comp (algebraMap A (MatrixCoordRing A s.N))

def universalFrame (w : MatrixCoordRing A s.N) : SquareMatrix s.N (FrameRing P w) := (genericMatrix3 A s.N).map (frameQuotientMap P w)

theorem basis_relation_map (f : MatrixCoordRing A s.N →+* B) (i : Fin s.N) :
    (genericMatrix3 A s.N * (P.c i).map (algebraMap A (MatrixCoordRing A s.N)) - ad s.L (MatrixCoordRing A s.N) (fun a => genericMatrix3 A s.N a i) * genericMatrix3 A s.N).map f =
      (genericMatrix3 A s.N).map f * (P.c i).map (f.comp (algebraMap A (MatrixCoordRing A s.N))) -
        ad s.L B (fun a => (genericMatrix3 A s.N).map f a i) * (genericMatrix3 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ad_map8, Matrix.map_map]
  rfl

theorem grading_relation_map (f : MatrixCoordRing A s.N →+* B) :
    (genericMatrix3 A s.N * P.ad (algebraMap A (MatrixCoordRing A s.N)) (algebraMap A _ ∘ P.h) - intervalGrading s (MatrixCoordRing A s.N) * genericMatrix3 A s.N).map f =
      (genericMatrix3 A s.N).map f * P.ad (f.comp (algebraMap A (MatrixCoordRing A s.N))) (f.comp (algebraMap A (MatrixCoordRing A s.N)) ∘ P.h) -
        intervalGrading s B * (genericMatrix3 A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ad_map_comp2, grading_map2]
  rfl

theorem frameIdeal_le_ker (f : MatrixCoordRing A s.N →+* B) (hf : IsCompatibleGauge P (f.comp (algebraMap A (MatrixCoordRing A s.N))) ((genericMatrix3 A s.N).map f)) :
    frameIdeal P ≤ RingHom.ker f := by
  rw [frameIdeal, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := basis_relation_map P f i
    rw [frameCondition_basis_eq hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := grading_relation_map P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem universalFrame_condition (w : MatrixCoordRing A s.N) : IsCompatibleGauge P (frameBaseMap P w) (universalFrame P w) := by
  have hq : ∀ r ∈ frameIdeal P, frameQuotientMap P w r = 0 := fun r hr => by
    simp only [frameQuotientMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (frameQuotientMap P w ((genericMatrix3 A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := FrameRing P w) (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w))
  refine frameCondition_of_basis ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, universalFrame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (frameQuotientMap P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := basis_relation_map P (frameQuotientMap P w) i
    have z : (genericMatrix3 A s.N * (P.c i).map (algebraMap A (MatrixCoordRing A s.N)) - ad s.L (MatrixCoordRing A s.N) (fun a => genericMatrix3 A s.N a i) * genericMatrix3 A s.N).map
        (frameQuotientMap P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := grading_relation_map P (frameQuotientMap P w)
    have z : (genericMatrix3 A s.N * P.ad (algebraMap A (MatrixCoordRing A s.N)) (algebraMap A _ ∘ P.h) - intervalGrading s (MatrixCoordRing A s.N) * genericMatrix3 A s.N).map
        (frameQuotientMap P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem frameRing_hom_ext_quot (w : MatrixCoordRing A s.N) (y₁ y₂ : FrameRing P w →+* B) (h : y₁.comp (frameQuotientMap P w) = y₂.comp (frameQuotientMap P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [frameQuotientMap, RingHom.comp_assoc] using h

theorem frameRing_hom_ext (w : MatrixCoordRing A s.N) (y₁ y₂ : FrameRing P w →+* B) (h1 : y₁.comp (frameBaseMap P w) = y₂.comp (frameBaseMap P w))
    (h2 : (universalFrame P w).map y₁ = (universalFrame P w).map y₂) : y₁ = y₂ := by
  refine frameRing_hom_ext_quot P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun idx24 => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [frameBaseMap, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 idx24.1) idx24.2
    simpa [universalFrame, genericMatrix3] using this

theorem exists_unique_frameRing_lift (w : MatrixCoordRing A s.N) (φ : A →+* B) (g : SquareMatrix s.N B) (hg : IsCompatibleGauge P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun idx24 : Fin s.N × Fin s.N => g idx24.1 idx24.2) w)) :
    ∃! y : FrameRing P w →+* B, y.comp (frameBaseMap P w) = φ ∧ (universalFrame P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun idx24 : Fin s.N × Fin s.N => g idx24.1 idx24.2) with hRealization
  have hMapGenericMatrix : (genericMatrix3 A s.N).map ev = g := by ext i j; simp [genericMatrix3, ev]
  have hEvCompAlgebraMap : ev.comp (algebraMap A (MatrixCoordRing A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : IsCompatibleGauge P (ev.comp (algebraMap A (MatrixCoordRing A s.N))) ((genericMatrix3 A s.N).map ev) := by rw [hMapGenericMatrix, hEvCompAlgebraMap]; exact hg
  have hIdealLeKerEv := frameIdeal_le_ker P ev hgi
  set quotientEval := Ideal.Quotient.lift (frameIdeal P) ev (fun a ha => (RingHom.mem_ker).1 (hIdealLeKerEv ha)) with hDerivAux5
  have hu : IsUnit (quotientEval (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w))) := by
    rw [hDerivAux5, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hMapGenericMatrix]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := FrameRing P w) (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w)) hu with hy
  have hYCompEqEv : y.comp (frameQuotientMap P w) = ev := by
    ext r
    · simp [y, frameQuotientMap, quotientEval, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, frameQuotientMap, quotientEval, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => frameRing_hom_ext P w y' y ?_ ?_⟩
  · rw [frameBaseMap, ← RingHom.comp_assoc, hYCompEqEv, hEvCompAlgebraMap]
  · rw [universalFrame, Matrix.map_map, ← RingHom.coe_comp, hYCompEqEv, hMapGenericMatrix]
  · rw [h1, frameBaseMap, ← RingHom.comp_assoc, hYCompEqEv, hEvCompAlgebraMap]
  · rw [h2, universalFrame, Matrix.map_map, ← RingHom.coe_comp, hYCompEqEv, hMapGenericMatrix]

theorem frameCondition_map {φ : A →+* B} {g : SquareMatrix s.N B} (h : IsCompatibleGauge P φ g) (ψ : B →+* B') :
    IsCompatibleGauge P (ψ.comp φ) (g.map ψ) := by
  refine frameCondition_of_basis (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (frameCondition_basis_eq h i)
    simp only [Matrix.map_mul, ad_map8, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, ad_map_comp2, grading_map2] at e
    simpa [Function.comp_def] using e

theorem eval_universal_eq_lift (w : MatrixCoordRing A s.N) (y : FrameRing P w →+* B) (r : MatrixCoordRing A s.N) :
    MvPolynomial.eval₂Hom (y.comp (frameBaseMap P w)) (fun idx24 : Fin s.N × Fin s.N => (universalFrame P w).map y idx24.1 idx24.2) r =
      y (frameQuotientMap P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (frameBaseMap P w)) (fun idx24 : Fin s.N × Fin s.N => (universalFrame P w).map y idx24.1 idx24.2) =
      y.comp (frameQuotientMap P w) := MvPolynomial.ringHom_ext (fun a => by simp [frameBaseMap, MvPolynomial.algebraMap_eq])
    (fun idx24 => by simp [universalFrame, genericMatrix3])
  exact congrArg (fun f : MatrixCoordRing A s.N →+* B => f r) this

theorem isUnit_of_isUnit_mod_square_zero (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have hMulSubOneSqZero : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -hMulSubOneSqZero
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem frameBaseMap_formally_smooth (hW : squareZeroFrameLifting) (P : isChartPlace A s.N s.m) (hWithin5 : P.withinBounds) (w : MatrixCoordRing A s.N) (h2 : IsUnit (2 : FrameRing P w))
    (hk : IsUnit (killingMatrix2 s.L (FrameRing P w)).det) : (frameBaseMap P w).FormallySmooth := by
  letI := (frameBaseMap P w).toAlgebra
  show Algebra.FormallySmooth A (FrameRing P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have hCompQuotient : (f : FrameRing P w →+* B ⧸ I).comp (frameBaseMap P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (universalFrame P w).map (f : FrameRing P w →+* B ⧸ I) with hgb
  have hQuotientInput2 : IsCompatibleGauge P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← hCompQuotient]; exact frameCondition_map P (universalFrame_condition P w) _
  set g : SquareMatrix s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have hMapGEqGb : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have hRingCond : UniformResiduesBelowDepth s B := by
    constructor
    · refine isUnit_of_isUnit_mod_square_zero I hI _ ?_
      have := h2.map (f : FrameRing P w →+* B ⧸ I)
      have e : (f : FrameRing P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine isUnit_of_isUnit_mod_square_zero I hI _ ?_
      have := hk.map (f : FrameRing P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : FrameRing P w →+* B ⧸ I)) (killingMatrix2 s.L (FrameRing P w)) = killingMatrix2 s.L (B ⧸ I) := by
        ext i j; simp [killingMatrix2]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (killingMatrix2 s.L B) = killingMatrix2 s.L (B ⧸ I) := by
        ext i j; simp [killingMatrix2]
      rwa [e1, ← e2] at this
  have hIdealMulSelf : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', hgLift2, hLiftCond⟩ := hW s A B P (algebraMap A B) hWithin5 hRingCond I g hIdealMulSelf (by rw [hMapGEqGb]; exact hQuotientInput2)
  have hgLiftMap : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← hMapGEqGb]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (hLiftCond i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun idx24 : Fin s.N × Fin s.N => g' idx24.1 idx24.2) w) := by
    refine isUnit_of_isUnit_mod_square_zero I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun idx24 : Fin s.N × Fin s.N => g' idx24.1 idx24.2) w) =
        (f : FrameRing P w →+* B ⧸ I) (frameQuotientMap P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← eval_universal_eq_lift P w (f : FrameRing P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, hCompQuotient]
      congr 1
      funext idx24
      simp only [Function.comp_apply]
      rw [← hgb, ← hgLiftMap, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := FrameRing P w)
      (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w))
    have : frameQuotientMap P w ((genericMatrix3 A s.N).det * w) = frameQuotientMap P w (genericMatrix3 A s.N).det * frameQuotientMap P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := exists_unique_frameRing_lift P w (algebraMap A B) g' hgLift2 hw
  have hcomm : ∀ a, y (algebraMap A (FrameRing P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : FrameRing P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine frameRing_hom_ext P w _ _ ?_ ?_
  · rw [hCompQuotient]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (frameBaseMap P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← hgLiftMap, ← hy2, Matrix.map_map]
    rfl

theorem frameIdeal_fg : (frameIdeal P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (genericMatrix3 A s.N * (P.c i).map (algebraMap A (MatrixCoordRing A s.N)) -
        ad s.L (MatrixCoordRing A s.N) (fun a => genericMatrix3 A s.N a i) * genericMatrix3 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (genericMatrix3 A s.N * (P.c t.1).map (algebraMap A (MatrixCoordRing A s.N)) -
          ad s.L (MatrixCoordRing A s.N) (fun a => genericMatrix3 A s.N a t.1) * genericMatrix3 A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (genericMatrix3 A s.N * P.ad (algebraMap A (MatrixCoordRing A s.N)) (algebraMap A (MatrixCoordRing A s.N) ∘ P.h) -
        intervalGrading s (MatrixCoordRing A s.N) * genericMatrix3 A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (genericMatrix3 A s.N * P.ad (algebraMap A (MatrixCoordRing A s.N))
          (algebraMap A (MatrixCoordRing A s.N) ∘ P.h) - intervalGrading s (MatrixCoordRing A s.N) * genericMatrix3 A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem frameBaseMap_finite_presentation (w : MatrixCoordRing A s.N) : (frameBaseMap P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact frameIdeal_fg P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * w)))

theorem frameBaseMap_smooth_away_killing (hW : squareZeroFrameLifting) (P : isChartPlace A s.N s.m) (hWithin5 : P.withinBounds) (u : MatrixCoordRing A s.N) (N₀ : ℕ)
    (hN : (killingMatrix2 s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (frameBaseMap P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := FrameRing P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (FrameRing P (C (N₀ : A) * u)) (Ideal.Quotient.mk (frameIdeal P) ((genericMatrix3 A s.N).det * (C (N₀ : A) * u)))
      = frameQuotientMap P _ (genericMatrix3 A s.N).det * ((N₀ : FrameRing P (C (N₀ : A) * u)) * frameQuotientMap P _ u) := by
    rw [← RingHom.comp_apply, ← frameQuotientMap, map_mul (frameQuotientMap P _), map_mul (frameQuotientMap P _),
      map_natCast (C : A →+* MatrixCoordRing A s.N) N₀, map_natCast (frameQuotientMap P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : FrameRing P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨frameBaseMap_formally_smooth hW P hWithin5 _ ?_ ?_, frameBaseMap_finite_presentation P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := FrameRing P (C (N₀ : A) * u)) h2
    simpa using this
  · have hKillingMatrixCast : killingMatrix2 s.L (FrameRing P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (killingMatrix2 s.L ℤ) := by
      ext i j; simp [killingMatrix2]
    rw [hKillingMatrixCast, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (FrameRing P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem eq_zero_of_all_complex_points_zero {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hnNe2
    have hu := hunit _ (hint n (by exact_mod_cast hnNe2))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have hnNe2 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have hMapIntCast : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have hCastNe5 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n hnNe2)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : GradedPairingData} {n N : ℕ}

def linearSubstitution5 (g : SquareMatrix N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem linearSubstitution_comp2 (a b : SquareMatrix N B) (F : MvPolynomial (Fin N) B) :
    linearSubstitution5 b (linearSubstitution5 a F) = linearSubstitution5 (a * b) F := by
  have : (linearSubstitution5 b).comp (linearSubstitution5 a) = linearSubstitution5 (a * b) := by
    unfold linearSubstitution5
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem linearSubstitution_one (F : MvPolynomial (Fin N) B) : linearSubstitution5 (1 : SquareMatrix N B) F = F := by
  unfold linearSubstitution5
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem substitute_eq_linearSubstitution (g : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom B) g Q = linearSubstitution5 g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold hbStep linearSubstitution5
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem substitute_map (g : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (hbStep (Int.castRingHom B) g Q) = hbStep (Int.castRingHom B') (g.map ψ) Q := by
  unfold hbStep
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem linearSubstitution_map (g : SquareMatrix N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (linearSubstitution5 g F) = linearSubstitution5 (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold linearSubstitution5
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem matrix_inv_map (g : SquareMatrix N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : isChartPlace A s.N n)

def invariantDefect (φ : A →+* B) (g : SquareMatrix s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  linearSubstitution5 g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem invariantDefect_map (φ : A →+* B) (g : SquareMatrix s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (invariantDefect P φ g Q) = invariantDefect P (ψ.comp φ) (g.map ψ) Q := by
  rw [invariantDefect, invariantDefect, map_sub, linearSubstitution_map, matrix_inv_map g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem invariantDefect_eq_zero_iff {φ : A →+* B} {g : SquareMatrix s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    invariantDefect P φ g Q = 0 ↔ hbStep (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [invariantDefect, sub_eq_zero, substitute_eq_linearSubstitution]
  constructor
  · intro h
    rw [← h, linearSubstitution_comp2, nonsing_inv_mul _ hd, linearSubstitution_one]
  · intro h
    rw [← h, linearSubstitution_comp2, mul_nonsing_inv _ hd, linearSubstitution_one]

theorem frame_ratio_unit_intertwines {φ : A →+* B} {g g' : SquareMatrix s.N B} (hg : IsCompatibleGauge P φ g) (hg' : IsCompatibleGauge P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with hWitness
  have hy : y = g' *ᵥ v := by rw [hWitness, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← hWitness]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem substitute_mul (a b : SquareMatrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    hbStep (Int.castRingHom B) (a * b) Q = linearSubstitution5 b (hbStep (Int.castRingHom B) a Q) := by
  rw [substitute_eq_linearSubstitution, substitute_eq_linearSubstitution, linearSubstitution_comp2]

def rationalDefect (δ : SquareMatrix N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  hbStep (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem exists_rational_defect_complex_points {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : DefinesGroup H 𝒬) (S : Finset (SquareMatrix s.N ℚ))
    (hS : ∀ g, PureShimura2.Lie.isAutomorphismMatrix H.L g → ∃ δ ∈ S, ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ ⊤, g = k * normProduct.ratMatrixToComplex δ)
    (ε : A →+* ℂ) (g : SquareMatrix s.N ℂ) (hg : IsCompatibleGauge P ε g) (hε : ∃ g', EquivariantBasisChanges P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, invariantDefect P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rationalDefect δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have hWithinTop : FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := frame_ratio_unit_intertwines P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, hDeltaSpec⟩ := (hc ℂ hWithinTop k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [invariantDefect, ← hg'.2 Q hQ, substitute_eq_linearSubstitution, linearSubstitution_comp2, ← substitute_eq_linearSubstitution, hak, substitute_mul, hDeltaSpec Q hQ, ← substitute_eq_linearSubstitution,
    rationalDefect, map_sub, substitute_map, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem defect_coeff_finite_product_zero {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : SquareMatrix s.N R₁) (hg : IsUnit g) (S : Finset (SquareMatrix s.N ℚ))
    (hSpecialize3 : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, invariantDefect P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (rationalDefect δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (rationalDefect δ Q).coeff m),
      ((v.den : R₁) * (invariantDefect P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine eq_zero_of_all_complex_points_zero htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := hSpecialize3 y
  have hc : y ((invariantDefect P ι g Q).coeff m) = (((rationalDefect δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (invariantDefect_map P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((rationalDefect δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((rationalDefect δ Q).coeff m).den : ℂ) * ((((rationalDefect δ Q).coeff m).num : ℂ) / (((rationalDefect δ Q).coeff m).den : ℂ)) =
      (((rationalDefect δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : GradedPairingData}

theorem isReduced_of_smooth (hR : SmoothImpliesReduced) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem finiteType_of_finite_presentation [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem torsion_free_of_smooth [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have hCastNonZeroDivisor : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) hCastNonZeroDivisor
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem exists_smooth_universal_invariant_frame (hW : squareZeroFrameLifting) (hR : SmoothImpliesReduced) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : isChartPlace A s.N s.m) (sh : TaggedSlotIndex s H μ 𝒬) (ok : P.withinBounds) (hC : ∀ ε : A →+* ℂ, ∃ g, EquivariantBasisChanges P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : SquareMatrix s.N R), 0 < N₁ ∧ ι.Smooth ∧ EquivariantBasisChanges P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, EquivariantBasisChanges P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, hShapeCond, -⟩ := sh.standard_statement
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (killingMatrix2 s.L ℤ).det ≠ 0 := by
    have h := hShapeCond.killingMatrix2
    rw [← hL] at h
    intro h0; apply h
    have : killingMatrix2 s.L ℚ = (Int.castRingHom ℚ).mapMatrix (killingMatrix2 s.L ℤ) := by ext i j; simp [killingMatrix2]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (rationalDefect p.2 p.1).coeffs) with hCast2
  set N₁ : ℕ := 2 * (killingMatrix2 s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have hWNonzero : ∀ v ∈ W, v ≠ 0 := fun v hWitness => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hWitness
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have hNOnePos3 : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v hWitness => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (hWNonzero v hWitness)))
  have hKillingDetDvd : (killingMatrix2 s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (killingMatrix2 s.L ℤ).det ∣ |(killingMatrix2 s.L ℤ).det|) _) _
  have hTwoDvdN : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have hReducedCriterion := frameBaseMap_smooth_away_killing hW P ok 1 N₁ hKillingDetDvd hTwoDvdN
  haveI : IsReduced (FrameRing P (C (N₁ : A) * 1)) := isReduced_of_smooth hR _ hReducedCriterion
  have hSmoothConsequence := finiteType_of_finite_presentation _ (RingHom.smooth_def.mp hReducedCriterion).2
  haveI : Algebra.FiniteType ℤ (FrameRing P (C (N₁ : A) * 1)) := by
    convert hSmoothConsequence
    exact Subsingleton.elim _ _
  have htf := torsion_free_of_smooth _ hReducedCriterion
  have hg₁ : IsUnit (universalFrame P (C (N₁ : A) * 1)) := (universalFrame_condition P _).1
  have hSpecialize3 : ∀ y : FrameRing P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      invariantDefect P (y.comp (frameBaseMap P _)) ((universalFrame P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (rationalDefect δ Q) :=
    fun y => exists_rational_defect_complex_points P H 𝒬 hL hinv S hS _ _ (frameCondition_map P (universalFrame_condition P _) y) (hC _)
  have hF := defect_coeff_finite_product_zero P htf 𝒬 (frameBaseMap P _) (universalFrame P _) hg₁ S hSpecialize3
  set R₁ := FrameRing P (C (N₁ : A) * 1) with hR₁
  set ι₁ := frameBaseMap P (C (N₁ : A) * 1) with hι₁
  set g₁ := universalFrame P (C (N₁ : A) * 1) with hG1Def
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (invariantDefect P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (rationalDefect δ Q).coeff m)).erase 0, ((v.den : R₁) * (invariantDefect P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with hUDef2
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have hSupportCoeffUnit : ∀ Q ∈ 𝒬, ∀ m ∈ (invariantDefect P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (rationalDefect δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (invariantDefect P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (rationalDefect δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (invariantDefect P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (invariantDefect P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (rationalDefect δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (invariantDefect P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((invariantDefect P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (invariantDefect P ι₁ g₁ Q).support
    · have hCoeffCond := hF Q hQ m
      have hu := hSupportCoeffUnit Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (rationalDefect δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at hCoeffCond
        have e0 : (((0 : ℚ).den : R₁) * (invariantDefect P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (invariantDefect P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at hCoeffCond
        have := congrArg (algebraMap R₁ (Localization.Away U)) hCoeffCond
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) hCoeffCond
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have hgOneMapUnit : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have hLocalizedCond : EquivariantBasisChanges P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨frameCondition_map P (universalFrame_condition P _) _, fun Q hQ => ?_⟩
    rw [← invariantDefect_eq_zero_iff P hgOneMapUnit, ← invariantDefect_map P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have hLocalizationSmooth : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp hReducedCriterion ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), hNOnePos3, hLocalizationSmooth, hLocalizedCond, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun idx24 : Fin s.N × Fin s.N => g idx24.1 idx24.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun idx24 : Fin s.N × Fin s.N => g idx24.1 idx24.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, hLiftSpec⟩ := exists_unique_frameRing_lift P _ x g hg.1 hw
  have hCoeffMapZero : ∀ Q ∈ 𝒬, ∀ m, y₁ ((invariantDefect P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (invariantDefect_map P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have hMapGEq : g₁.map y₁ = g := hy2
    rw [e1, e2, hMapGEq, (invariantDefect_eq_zero_iff P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, hUDef2, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v hWitness
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, hCoeffMapZero Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨hCoeffNeZero, hMemImage⟩ := Finset.mem_erase.mp hWitness
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hMemImage
    have hCoeffMemW : (rationalDefect δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ hCoeffNeZero⟩
    intro h0
    apply hN
    have hd : ((rationalDefect δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hCoeffMemW) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((rationalDefect δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((rationalDefect δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((rationalDefect δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((rationalDefect δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine hLiftSpec _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem invariantFrame_map {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : GradedPairingData} {n : ℕ} {P : isChartPlace A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : SquareMatrix s.N B}
    (h : EquivariantBasisChanges P 𝒬 φ g) (ψ : B →+* B') : EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨frameCondition_map P h.1 ψ, fun Q hQ => ?_⟩
  rw [← substitute_map, h.2 Q hQ, MvPolynomial.map_map]

theorem exists_complex_point_avoiding_integers {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (hIndexJ : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have hMapJNeTop : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, hLocalizationEq⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at hLocalizationEq
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp hLocalizationEq
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have hTEqJ : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply hIndexJ n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← hTEqJ, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, hMapJLeMaximal⟩ := Ideal.exists_le_maximal _ hMapJNeTop
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hnNe2
    have hu := hunit _ (hint n (by exact_mod_cast hnNe2))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have hnNe2 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have hCastNe5 : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n hnNe2)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hMapJLeMaximal (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def primeLiftingProperty : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem conditional_torsion_bound_of_lifting (hW : squareZeroFrameLifting) (hR : SmoothImpliesReduced) (hP : primeLiftingProperty) : ConditionalRationalTorsionBound := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, hRingSpec, hiso, huniq⟩ := exists_smooth_universal_invariant_frame hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hRingSpec
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with hZDef
  have hZClosed : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with hJDef2
  have hZeroLocusEqZ : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZClosed.closure_eq]
  have hIndexJ : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra hNonzero
    push_neg at hNonzero
    obtain ⟨ε, hε⟩ := exists_complex_point_avoiding_integers J hNonzero
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← hZeroLocusEqZ, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, hMNeZero, hMZeroSpec3⟩ := hIndexJ
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr hMNeZero), hRingSpec, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← hZeroLocusEqZ, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub hMZeroSpec3
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact invariantFrame_map hiso y

theorem prime_lifting_property_holds : primeLiftingProperty := by
  intro A R k _ _ _ _ _ hft x q hq hPointCond
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← hPointCond, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra hNonzero
    have ha : a ∉ RingHom.ker x := fun h => hNonzero (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have hYCompPi : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [hYCompPi]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [hYCompPi, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [hYCompPi, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem conditional_torsion_bound (hW : squareZeroFrameLifting) (hR : SmoothImpliesReduced) : ConditionalRationalTorsionBound := conditional_torsion_bound_of_lifting hW hR prime_lifting_property_holds

end PureShimura2.matrixSubring2
