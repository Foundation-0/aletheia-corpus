import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassHomomorphism
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Lattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation
import AbelianVarieties.IsogenyEstimate.Velu.Part01

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

theorem u2_leg (l : ℂ) (L : PeriodPair) (hf : shiftedWeierstrassCubic L (a2 l) = f l) :
    (∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) = weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b) ∧
      (∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (weierstrassParametrisation L (a2 l) (Leg l)) := by
  have h := IsogenyEstimate.TranscendenceArgument.U2_holds L (a2 l)
  rw [latticeCubicCurve_eq_leg L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem wp_sum (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (hLL : L.lattice ≤ L'.lattice)
    [Finite (latticeImageSubgroup L L' (a2 l) (Leg l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - a2 l / 3 =
      xc (weierstrassParametrisation L (a2 l) (Leg l) z) + ∑ T ∈ (cstar_finite l (latticeImageSubgroup L L' (a2 l) (Leg l))).toFinset,
        (xc (weierstrassParametrisation L (a2 l) (Leg l) z + T) - xc T) := by
  set C := latticeImageSubgroup L L' (a2 l) (Leg l) with hC
  set S := weierstrassParametrisation L (a2 l) (Leg l) z with hS
  have hfin : (C : Set (Leg l).toAffine.Point).Finite := Set.toFinite _
  have hLz : z ∉ L.lattice := fun h => hz (hLL h)
  have key := tsum_cosets l L L' hadd hker hLL hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [wp_fiber L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_C_split l C] at key
  obtain ⟨h0m, h0ψ⟩ := rep_spec l L L' hadd 0 C.zero_mem
  have h0L : rep l L L' 0 ∈ L.lattice := (hker _).mp h0ψ
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, h0L⟩,
    PeriodPair.weierstrassP_coe L ⟨_, h0L⟩, sub_zero] at key
  have hterm : ∀ T ∈ (cstar_finite l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        xc (S - T) - xc T := by
    intro T hT
    rw [mem_cstar_fin] at hT
    obtain ⟨hm, hψ⟩ := rep_spec l L L' hadd T hT.1
    have hnL : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (hker _).mpr h)
    have hzn : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hLL h) hm; rwa [sub_add_cancel] at this)
    have e1 := (xc_psiE_and_yc_psiE l L hker _ hzn).1
    have e2 := (xc_psiE_and_yc_psiE l L hker _ hnL).1
    rw [psi_sub l L hadd, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [xL]
    ring
  rw [Finset.sum_congr rfl hterm] at key
  have hS' := (xc_psiE_and_yc_psiE l L hker z hLz).1
  have hr := sum_neg_reindex l C (fun T => xc (S + T) - xc T)
  simp only [abscissa_neg, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [xL]
  ring

theorem derivWeierstrassP_sum (hadd : ∀ a b : ℂ, weierstrassParametrisation L (a2 l) (Leg l) (a + b) =
      weierstrassParametrisation L (a2 l) (Leg l) a + weierstrassParametrisation L (a2 l) (Leg l) b)
    (hker : ∀ z : ℂ, weierstrassParametrisation L (a2 l) (Leg l) z = 0 ↔ z ∈ L.lattice) (hLL : L.lattice ≤ L'.lattice)
    [Finite (latticeImageSubgroup L L' (a2 l) (Leg l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    yL L' z = ∑ᶠ T ∈ (latticeImageSubgroup L L' (a2 l) (Leg l) : Set (Leg l).toAffine.Point),
      IsogenyEstimate.V.yc (weierstrassParametrisation L (a2 l) (Leg l) z + T) := by
  set C := latticeImageSubgroup L L' (a2 l) (Leg l) with hC
  set S := weierstrassParametrisation L (a2 l) (Leg l) z with hS
  have hfin : (C : Set (Leg l).toAffine.Point).Finite := Set.toFinite _
  have key := tsum_cosets l L L' hadd hker hLL hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [tsum_eq_derivWeierstrassP_sub L] at key
  have hterm : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = IsogenyEstimate.V.yc (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := rep_spec l L L' hadd T hT
    have hzn : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (hLL h) hm; rwa [sub_add_cancel] at this)
    have e1 := (xc_psiE_and_yc_psiE l L hker _ hzn).2
    rw [psi_sub l L hadd, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, IsogenyEstimate.V.yc (S + -T) = ∑ T ∈ hfin.toFinset, IsogenyEstimate.V.yc (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl hterm,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.UniformisationDescent

theorem U3a_holds : IsogenyEstimate.TranscendenceArgument.U.U3a := by
  intro l L L' hf hLL
  obtain ⟨hadd, hker, -⟩ := u2_leg l L hf
  obtain ⟨hl0, hl1⟩ := l_ne l L hadd hker
  have := finite_latticeImage l L L' hadd hker hLL
  refine ⟨inferInstance, fun z hz => ?_⟩
  have hLz : z ∉ L.lattice := fun h => hz (hLL h)
  have hSC : ∀ T ∈ latticeImageSubgroup L L' (a2 l) (Leg l), weierstrassParametrisation L (a2 l) (Leg l) z ≠ IsogenyEstimate.V.bc l ℂ T := by
    intro T hT he
    rw [pointBaseChange_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff l L L' hadd T).mp hT
    have := (psi_eq_of_sub_mem l L hadd hker z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hLL this) hw; rwa [sub_add_cancel] at h2)
  have h1 := IsogenyEstimate.V.V1b_holds ℂ l hl0 hl1 (latticeImageSubgroup L L' (a2 l) (Leg l)) ℂ
    (weierstrassParametrisation L (a2 l) (Leg l) z) hSC
  simp only [pointBaseChange_self, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (IsogenyEstimate.V.VeluTranslates.cstar_finite l _)] at h1
  rw [wp_sum l L L' hadd hker hLL z hz, ← (xc_psiE_and_yc_psiE l L hker z hLz).1]
  exact h1.symm

theorem U3b_holds : IsogenyEstimate.TranscendenceArgument.U.U3b := by
  intro l L L' hf hLL z hz
  obtain ⟨hadd, hker, -⟩ := u2_leg l L hf
  obtain ⟨hl0, hl1⟩ := l_ne l L hadd hker
  have := finite_latticeImage l L L' hadd hker hLL
  have hLz : z ∉ L.lattice := fun h => hz (hLL h)
  have hSC : ∀ T ∈ latticeImageSubgroup L L' (a2 l) (Leg l), weierstrassParametrisation L (a2 l) (Leg l) z ≠ IsogenyEstimate.V.bc l ℂ T := by
    intro T hT he
    rw [pointBaseChange_self] at he
    obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff l L L' hadd T).mp hT
    have := (psi_eq_of_sub_mem l L hadd hker z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (hLL this) hw; rwa [sub_add_cancel] at h2)
  have h1 := IsogenyEstimate.V.V1c_holds ℂ l hl0 hl1 (latticeImageSubgroup L L' (a2 l) (Leg l)) ℂ
    (weierstrassParametrisation L (a2 l) (Leg l) z) hSC
  simp only [pointBaseChange_self, Algebra.algebraMap_self] at h1
  rw [derivWeierstrassP_sum l L L' hadd hker hLL z hz, ← (xc_psiE_and_yc_psiE l L hker z hLz).1,
    ← (xc_psiE_and_yc_psiE l L hker z hLz).2]
  exact h1.symm

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.V.VeluTranslates

noncomputable section

theorem ordinate_sq_eq_cubic_eval (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    yL L z ^ 2 = (shiftedWeierstrassCubic L c).eval (xL L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [yL, xL, shiftedWeierstrassCubic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem velu_equation_eval_of_repAt (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (Cg : AddSubgroup (Leg l).toAffine.Point)
    [Finite Cg] (a v w : ℂ) (h : RepAt (RingHom.id ℂ) a (IsogenyEstimate.V.VeluX₂ l Cg) v w) :
    (f l).eval a * w ^ 2 = (g l Cg).eval v := by
  obtain ⟨p, q, hq, hz, hv, hw⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have H := IsogenyEstimate.V.velu_equation₂ ℂ l hl0 hl1 Cg
  rw [hz, ratFuncDeriv_div p q hq0] at H
  have hqa := am_ne hq0
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (a2 l) * p ^ 2 * q + C (l - 5 * t1 l Cg) * p * q ^ 2 +
        C (-4 * a2 l * t1 l Cg - 7 * t2 l Cg) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (am_inj H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq hv hw
  rw [hv, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.UniformisationDescent IsogenyEstimate.V.VeluTranslates

theorem U3c_holds : IsogenyEstimate.TranscendenceArgument.U.U3c := by
  intro l L L' hf hLL
  obtain ⟨hadd, hker, -⟩ := u2_leg l L hf
  obtain ⟨hl0, hl1⟩ := l_ne l L hadd hker
  have := finite_latticeImage l L L' hadd hker hLL
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (shiftedWeierstrassCubic L' (a2 l)).eval (xL L' (a2 l) z) = (g l (latticeImageSubgroup L L' (a2 l) (Leg l))).eval (xL L' (a2 l) z) := by
    intro z hz
    have hLz : z ∉ L.lattice := fun h => hz (hLL h)
    have hSC : ∀ T ∈ latticeImageSubgroup L L' (a2 l) (Leg l), weierstrassParametrisation L (a2 l) (Leg l) z ≠ IsogenyEstimate.V.bc l ℂ T := by
      intro T hT he
      rw [pointBaseChange_self] at he
      obtain ⟨w, hw, rfl⟩ := (mem_latticeImage_iff l L L' hadd T).mp hT
      have := (psi_eq_of_sub_mem l L hadd hker z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (hLL this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, hkey⟩ := setting l (latticeImageSubgroup L L' (a2 l) (Leg l)) (weierstrassParametrisation L (a2 l) (Leg l) z) hSC
    have hrep := repAt_veluX l (latticeImageSubgroup L L' (a2 l) (Leg l)) (xc (weierstrassParametrisation L (a2 l) (Leg l) z))
      (fun T hT => (hkey T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have hv := velu_equation_eval_of_repAt l hl0 hl1 _ _ _ _ hrep
    have ev := hrep.eval_eq
    have ha := (U3a_holds l L L' hf hLL).2 z hz
    have hb := U3b_holds l L L' hf hLL z hz
    rw [← (xc_psiE_and_yc_psiE l L hker z hLz).1, ev.1] at ha
    rw [← (xc_psiE_and_yc_psiE l L hker z hLz).1, ev.2] at hb
    have hy := ordinate_sq_eq_cubic_eval L (a2 l) z hLz
    rw [hf, ← (xc_psiE_and_yc_psiE l L hker z hLz).1] at hy
    rw [← ordinate_sq_eq_cubic_eval L' (a2 l) z hz, show xL L' (a2 l) z = PeriodPair.weierstrassP L' z - a2 l / 3 from rfl,
      ha, hb, mul_pow, hy, hv]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := IsogenyEstimate.TranscendenceArgument.weierstrassP_surjective_off_lattice L' (t + a2 l / 3)
  have e : xL L' (a2 l) z = t := by simp only [xL, hzt]; ring
  rw [← e]
  exact key z hz

end IsogenyEstimate.TranscendenceArgument

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def bAS (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem periodBasis_coe (L : PeriodPair) (i : Fin 2) : ((bAS L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem periodBasis_repr (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (bAS L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • bAS L 0 + b • bAS L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, periodBasis_coe, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem u3d (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : shiftedWeierstrassCubic L (a2 l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    IsogenyEstimate.ord l (latticeImageSubgroup L L' (a2 l) (Leg l)) = M.det.natAbs := by
  obtain ⟨hadd, hker, -⟩ := u2_leg l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have hLL : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (Leg l).toAffine.Point :=
    (psiHom l L hadd).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : latticeImageSubgroup L L' (a2 l) (Leg l) = φ.range := by
    rw [latticeImage_eq_map l L L' hadd, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hker' : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, psiHom, AddMonoidHom.mk'_apply, hker]
    rfl
  show Nat.card (latticeImageSubgroup L L' (a2 l) (Leg l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hker']
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => hLL hx) (bAS L) (bAS L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((bAS L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hLL (bAS L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [periodBasis_coe]; simp [h0])
  have v1 : (⟨((bAS L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), hLL (bAS L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [periodBasis_coe]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [periodBasis_repr, periodBasis_repr]
  simp
  ring

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

theorem U3d_holds : IsogenyEstimate.TranscendenceArgument.U.U3d := by
  intro l L L' M hf h0 h1
  exact UniformisationDescent.u3d l L L' M hf h0 h1

theorem U3_holds : IsogenyEstimate.TranscendenceArgument.U.U3 :=
  ⟨U3a_holds, U3b_holds, U3c_holds, U3d_holds, U3e_holds⟩

end IsogenyEstimate.TranscendenceArgument
