/- Reading edition
Shows automorphisms fixing algebraic numbers fix the chosen root of unity, transport
homogeneous evaluations across projectively equal vectors, and derive Galois equivariance
of coordinate models from integrality data.
-/

import P.PureShimura.C.CountableFieldGaloisDescent
import P.PureShimura.I.IntegerMatrixCastsAndCongruences
import P.PureShimura.A.AlgebraicCoefficientsViaSpecialPoints
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.firstRadius
open Matrix MvPolynomial Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.EntrywiseAnalyticAt.P PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open PureShimura2.heightSubmodule.P (mem_algebraicNumbers_iff3)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers GaloisRelated)
open W (reindexRat survives CoordinateRankEmbedding scaledOrbitSet RationalImageAndCanonicalHeightBound)
variable {D D' : Datum2} {C : D.ThetaFamilyData} {C' : D'.ThetaFamilyData} {M M' r r' q L : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {z' : Vec2 D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, NonzeroScalarProportional (z y) (z y') → ∃ γ ∈ D.level2 M, y' = act2 γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgNumbers, σ a = a) → ∀ y y', GaloisRelated D.X (C.θ M) σ y y' → NonzeroScalarProportional (fun i => σ (z y i)) (z y')
theorem fixes_root_of_unity (s : ∀ a ∈ AlgNumbers, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (mem_algebraicNumbers_iff3.2 (C.base M p d).2)
theorem slotDegree {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : NonzeroScalarProportional (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (TranscendenceData.toFiltration_smul2 h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem eqv_of_bounds (monoElt : ModelChartReductionBridge) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) {w Δ : ℕ} (E : CoordinateRankEmbedding D M w z Δ) (Z : scaledOrbitSet D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨⟨β, hβ⟩, -⟩ := monoElt D
  have hZNeZero : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, hIndexJ⟩ := E.theta_tangent_eq_zero_of_proportional β hβ y hy
    hIndexJ (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, hZNeZero, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, hK6, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hK6.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ homogeneous_mul (E.coordForm i) (homogeneous_pow3 (E.coordForm j) k))
  have hHomogeneousEval : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.IsAutomorphicForm M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (mem_algebraicNumbers_iff3.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (hZNeZero y' h.2.1)
  refine proportional_of_cross_mul_eq (fun o => hZNeZero y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (hZNeZero y' h.2.1) fun i l => ?_
  have key := congrArg σ (eq_zero_of_eventually_zero_convex c (homogeneous_mul (E.coordForm i) (hHomogeneousEval ((r1 l j).map σ.symm.toRingHom))).1.1
    (homogeneous_mul (E.coordForm l) (hHomogeneousEval ((r1 i j).map σ.symm.toRingHom))).1.1 (hHomogeneousEval (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := slotDegree h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (fixes_root_of_unity s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := slotDegree h'
  obtain ⟨v, hWitness⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun hWitness i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun hWitness a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : GaloisTransportOfHomomorphisms) (b : RationalIsomorphismData D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (hLPos9 : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' hLPos9 d d'
theorem both (s : ∀ a ∈ AlgNumbers, σ a = a) {y y' u} (m : C.GaloisCompatibleData σ y y' u) (g : sameValueAt L (u L) 1) :
    NonzeroScalarProportional (fun i => σ (z y i)) (z y') ∧ NonzeroScalarProportional (fun i => σ (z' (reindexRat α y) i)) (z' (reindexRat α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (fixes_root_of_unity s E.pos.1 E.pos.2)).2 _ _ _ m
    (sameValueAt_trans ((C.wf _ _ _ _ m).2.2.2.1 M L hLPos9 d) (sameValueAt_of_dvd d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 hLPos9 d' (fixes_root_of_unity s E'.pos.1 E'.pos.2) m g)⟩
theorem exists_galois_extension_containing (a2 : Siegel2.F.GaloisTransitivity) (c2 : F.hTwoLeC) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (survives (z y)) ℂ, FiniteDimensional (survives (z y)) K ∧
    IsGalois (survives (z y)) K ∧ finrank (survives (z y)) K ∣ Nat.card (SquareMatrix D.n (ZMod L))ˣ ∧ survives (z' (reindexRat α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨hLPos9.ne'⟩
  have := (units_finite_and_card_le D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[survives (z y)] ℂ, ∀ a ∈ AlgNumbers, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : AlgNumbers ≤ survives (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[survives (z y)] ℂ, ∃ v, C.GaloisCompatibleData σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ hLPos9 d3 (fixes_root_of_unity (s σ) hLPos9 d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' hLPos9 d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ survives (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (proportional_of_cross_mul_eq (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (roundedWeight_le_scaled E.pos.2 g1))).1
    rw [arithmetic_action_inv_apply2] at this
    exact ⟨_, this⟩
  choose v hWitness using ex
  have un : ∀ {σ u u'}, C.GaloisCompatibleData σ y y u → C.GaloisCompatibleData σ y y u' → sameValueAt L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, hBetaMem, hBetaAction, hBetaAux⟩ := (correspondenceOfDatum C).modularAction m (one_mem _) (by rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply]; exact m')
    obtain rfl := scaleFactor5.ChartAssembly.linear_combination_not_torsion c2 hBetaMem hy hBetaAction.symm
    simpa only [Units.val_one, mul_one, one_mul] using hBetaAux L hLPos9
  let f : (ℂ ≃ₐ[survives (z y)] ℂ) →* SquareMatrix D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (correspondenceOfDatum C).one' hy (one_mem _)
    rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at m
    exact (sameValueAt_iff_map_eq.1 (un m (hWitness 1))).trans (map_one _)⟩, fun σ τ => (sameValueAt_iff_map_eq.1 (un (C.mul _ _ _ _ _ _ _ (hWitness τ) (hWitness σ)) (hWitness (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, hKCondition, hKAddTwo, hLower, hFirstTerm⟩ := exists_root3 a2 (countable_generated_field (z y)) f.toHomUnits
  refine ⟨K, hKCondition, hKAddTwo, hLower, sup_le (fun a h => hFirstTerm a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    hFirstTerm _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' hLPos9 d d' (s σ) (hWitness σ) (sameValueAt_iff_map_eq.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' hLPos9 d d' in
theorem embed2 (a2 : Siegel2.F.GaloisTransitivity) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (c2 : F.hTwoLeC) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : UniformizationReduction := fun monoElt _ _ fn _ S D D' r r' M M' w w' z z' Δ N hPos13 E E' Z Z' => by
  replace E := eqv_of_bounds monoElt height_bound_of_offdiag E Z
  replace E' := eqv_of_bounds monoElt height_bound_of_offdiag E' Z'
  have hK6 : ∀ D : Datum2, 0 < (killingMatrix2 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)))
  have hLPos9 := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hPos13 2) (hK6 D)) (hK6 D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (killingMatrix2 D.L ℤ).det.natAbs * (killingMatrix2 D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs * M ∣ L := ⟨(killingMatrix2 D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs * M' ∣ L := ⟨(killingMatrix2 D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have hDvd := (dvd_mul_left _ _).trans d2
  have hPosOfDvd := E.pos.2.trans d3
  rw [← hL] at hLPos9 ⊢
  have : NeZero L := ⟨hLPos9.ne'⟩
  have := (units_finite_and_card_le D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (units_finite_and_card_le D.n).2, fun α I hIndexCondition => ?_⟩
  obtain ⟨α', b⟩ := exists_inverse_bi_invariant I hIndexCondition
  have hGaloisProjectiveImage : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgNumbers, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (reindexRat α y') i * z' y' j = t * σ (z (reindexRat α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ hLPos9 hPosOfDvd (fixes_root_of_unity s hLPos9 hPosOfDvd)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E hLPos9 hDvd d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ AlgNumbers algebraicNumbers_countable4.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ AlgNumbers algebraicNumbers_countable4.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := hGaloisProjectiveImage σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (SquareMatrix n (ZMod L))ˣ) I.2.1.symm]
    exact exists_galois_extension_containing fn b E' E hLPos9 hDvd d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := hGaloisProjectiveImage σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := exists_galois_extension_containing fn b.symm E E' hLPos9 d3 d2 a2 c2 (y := reindexRat α y) (b.hom.1.2 y hy)
    rw [← reindex_mul, b.inv.2, reindex_one] at this
    exact this

end PureShimura2.ModelValuationsAndHeights.firstRadius
