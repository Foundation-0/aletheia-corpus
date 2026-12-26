/- Reading edition
Shows smoothness of charts is preserved by pullback, products, extensions and inversion,
and that argument control is monotone in the level. Combines these with earlier rules to
derive the eight-level Ackermann domination.
-/

import Mathlib
import P.AdditionalResults.L.LiftedCurveArgumentBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.AckermannDomination

open Metric Set Module Filter Topology ChartCalculus

theorem chart_fn_pullback {X Y : Type} {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) :
    ArithmeticCompatibleForms D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smooth_prod {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} (hC : IsCOneChart C) (hD : IsCOneChart D) : IsCOneChart (C.abelianProd D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem smooth_ext {C : LocalAlgebraicChart X} (hC : IsCOneChart C) : IsCOneChart (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem smooth_invert {C : LocalAlgebraicChart X} (hC : IsCOneChart C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    IsCOneChart (C.localize g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem argument_control_mono {C : LocalAlgebraicChart X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : FiniteIndexZilberPink C α ξ K c)
    (hα : α ≤ α') : FiniteIndexZilberPink C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, hWitnessEnd⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => poly_map_mono_degree (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, hWitnessEnd⟩

def prodRearrange (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end EffectiveZilberPink.K.AckermannDomination

namespace EffectiveZilberPink.K

open Metric Set Module Filter Topology ChartCalculus AckermannDomination

theorem dominates_ack_eight_proof (h1 : AdjointPairs) (hAckInput : ChartCountingTransferProperties) (h2b : AlgebraicAdjoinRules) (hIterInput2 : FrameStabilityRules) (h7 : ComplexEquationZeroCount) : DominatesAckEight := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg hNLe hFI hc hKLe M W _ _ _ hM V _ _ _ F hF Z hZCond
  set Dg : LocalAlgebraicChart (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).localize g).G⟩ with hDEq10
  have hSP := smooth_prod hN.smooth hD
  have hS0 : IsCOneChart ((C.abelianProd D).ext W) := smooth_ext hSP
  have hS1 : IsCOneChart (((C.abelianProd D).ext W).ext ℂ) := smooth_ext hS0
  have hK0 : HasZeroCountBound ((C.abelianProd D).ext W) b := (hAckInput _ W (C.abelianProd D) ⟨univ, ∅⟩ b).2.1 hSP hKLe
  have hK1 : HasZeroCountBound (((C.abelianProd D).ext W).ext ℂ) b := (hAckInput _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : ArithmeticCompatibleForms (((C.abelianProd D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine chart_fn_pullback (C := D.ext ℂ) (D := ((C.abelianProd D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := smooth_invert hS1 ((h1 _ _).1 hS1 ℝ 2 _ (decode2 h1 hg1))
  have hExtN := (hIterInput2 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', hEtaBound10⟩ := (hIterInput2 _ _ (C.ext W) 30 _ (by norm_num) hExtN).2.2 Dg η hNLe
  have hK' : HasZeroCountBound ((C.ext W).abelianProd Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (hAckInput _ _ _ ((C.ext W).abelianProd Dg) _).1 (prodRearrange X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (prodRearrange X W).injective.injOn (fun p _ => ⟨(prodRearrange X W).differentiableAt, by
        rw [(prodRearrange X W).fderiv]; exact (prodRearrange X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have hRestrictedF : IsPolyMap (((C.abelianProd D).ext W).adjoinComplex fun x => r x.1.2) M F := by
    intro l
    refine mono18 (C := (C.abelianProd (D.adjoinComplex r)).ext W)
      (C' := ((C.abelianProd D).ext W).adjoinComplex fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', hFExtension⟩ := (h2b _ _ b M hS0).2.2 _ V F hRestrictedF
  have hSwappedF : IsPolyMap ((C.ext W).abelianProd Dg) (M + 30) (fun p => F' (prodRearrange X W p)) := by
    intro l
    refine .mono (by omega) (chart_fn_pullback (C := ((C.abelianProd D).ext W).ext ℂ) (D := (C.ext W).abelianProd Dg) (prodRearrange X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (prodRearrange X W).symm (x, r x.1.2) with hι
  have hIotaInjective : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((prodRearrange X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).abelianProd Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (prodRearrange X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (mass_normalized_level_mono hN' (by omega)) (argument_control_mono (hEtaBound10 K c hFI) (by omega)) hSwappedF ?_
  · rw [Finset.card_image_of_injective _ hIotaInjective] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have hOneLeShiftPow : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := hZCond x hx
  have hXMemExt : x ∈ ((C.abelianProd D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).abelianProd Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((hFExtension x hXMemExt).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have hHasFDeriv := (differentiable_at_of_poly_map h1 hN'.smooth hSwappedF hpU).hasFDerivAt
  have hCDiffAtIota : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((hEtaBound10 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have hRDiffAtX : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have hIotaHasFDeriv : HasFDerivAt ι (((prodRearrange X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (prodRearrange X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hRDiffAtX.hasFDerivAt)
  have hDomainNhds := hS0.1.mem_nhds hXMemExt
  have e1 := ((hHasFDeriv.comp x hIotaHasFDeriv).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset hDomainNhds fun y hy => hFExtension y hy)).fderiv
  have e2 := ((hCDiffAtIota.hasFDerivAt.comp x hIotaHasFDeriv).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset hDomainNhds fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have hSliceHasFDeriv : HasFDerivAt (fun y : ℂ => (prodRearrange X W).symm (x, y)) (((prodRearrange X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (prodRearrange X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have hSliceFDerivEq : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (prodRearrange X W).symm (x, y)) hCDiffAtIota.hasFDerivAt hSliceHasFDeriv).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (prodRearrange X W p), c p.2)) (ι x)) := by
    rw [(hHasFDeriv.prodMk hCDiffAtIota.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (prodRearrange X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have hSwapDecomp : (prodRearrange X W).symm (z, y) = (prodRearrange X W).symm (z, y') + (prodRearrange X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have hDerivAtYAltZero : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((prodRearrange X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have hDerivAtYZero : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((prodRearrange X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [hSwapDecomp, map_add, hDerivAtYAltZero, zero_add] at hDerivAtYZero
    have hYSubZero : y - y' = 0 := (hc _ hz).2.2.1 (by rw [hSliceFDerivEq, map_zero]; exact hDerivAtYZero)
    have hYEq : y = y' := sub_eq_zero.1 hYSubZero
    have hZZero : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [hYEq] at this
      exact this)
    rw [hYEq, hy', hZZero, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (prodRearrange X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end EffectiveZilberPink.K
