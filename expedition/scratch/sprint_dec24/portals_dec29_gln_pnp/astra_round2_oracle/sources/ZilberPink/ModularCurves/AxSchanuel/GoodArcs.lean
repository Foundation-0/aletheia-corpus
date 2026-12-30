import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.DenseArcs

open Metric Topology Filter
open scoped MatrixGroups

theorem den_ne (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at him hre
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at hre
  have hd : g 1 1 = 0 := by exact_mod_cast hre
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at hdet
  simp at hdet

theorem moebiusActionComplex_mem_upperHalfPlane (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) : moebiusActionComplex g z ∈ UpperHalfPlaneSet₅ := by
  have h : moebiusActionComplex g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ZilberPinkModularCurves.I.mobius_eq_coe_smul g ⟨z, hz⟩
  show 0 < (moebiusActionComplex g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem mobius_inj (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) (hw : w ∈ UpperHalfPlaneSet₅) (h : moebiusActionComplex g z = moebiusActionComplex g w) :
    z = w := by
  have h1 : moebiusActionComplex g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ZilberPinkModularCurves.I.mobius_eq_coe_smul g ⟨z, hz⟩
  have h2 : moebiusActionComplex g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    ZilberPinkModularCurves.I.mobius_eq_coe_smul g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem differentiableAt_mobius (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) : DifferentiableAt ℂ (moebiusActionComplex g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (den_ne g hz)

theorem act_mem {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ HcN n) :
    act γ z ∈ HcN n :=
  Set.mem_univ_pi.2 fun k => moebiusActionComplex_mem_upperHalfPlane (γ k) (Set.mem_univ_pi.1 hz k)

theorem act_diffOn {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (act γ) (HcN n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (differentiableAt_mobius (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem expTwoPiI_differentiable : Differentiable ℂ ee := fun u => by unfold ee; fun_prop

theorem beta_diffAt {n : ℕ} (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (ee u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (ee u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (expTwoPiI_differentiable u))

theorem arc_diffAt {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) :
    DifferentiableAt ℂ (arcOf γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (differentiableAt_mobius (γ k) (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k)).comp u (beta_diffAt P hu k)

theorem arc_mem {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) :
    arcOf γ P u ∈ HcN n :=
  Set.mem_univ_pi.2 fun k => moebiusActionComplex_mem_upperHalfPlane (γ k) (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu k)

theorem arc_comp {n : ℕ} {C : Curve n} {α : ℂ → Fin n → ℂ} (hα : IsArc C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (HcN n)) :
    DifferentiableOn ℂ (fun u => F (α u)) UpperHalfPlaneSet₅ := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (arc_diffAt γ P hu).differentiableWithinAt)
    (fun u hu => arc_mem γ P hu)

theorem vanish_of_uncountable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UpperHalfPlaneSet₅) {T : Set ℂ}
    (hT : T ⊆ UpperHalfPlaneSet₅) (hTc : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ UpperHalfPlaneSet₅, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ UpperHalfPlaneSet₅ ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact hTc ((ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.zeros_countable_hc f hf p hp hfp).mono hsub)

theorem vanish_transfer {n : ℕ} {C : Curve n} {α α' : ℂ → Fin n → ℂ} (hα' : IsArc C α')
    (hI : ¬ (α '' UpperHalfPlaneSet₅ ∩ α' '' UpperHalfPlaneSet₅).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (HcN n)) (h : ∀ u ∈ UpperHalfPlaneSet₅, F (α u) = 0) :
    ∀ u ∈ UpperHalfPlaneSet₅, F (α' u) = 0 := by
  refine vanish_of_uncountable (arc_comp hα' hF) (T := {u | u ∈ UpperHalfPlaneSet₅ ∧ α' u ∈ α '' UpperHalfPlaneSet₅})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, hv, hvz⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, hv, hvz⟩, rfl⟩
  · rintro u ⟨_, v, hv, hvu⟩
    rw [← hvu]
    exact h v hv

theorem coord_fibre {n : ℕ} {C : Curve n} (γ : Fin n → SL(2, ℤ)) (P : Piece n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u i = z}.Countable := by
  by_cases hne : {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := hne
  have hex : ∃ p ∈ UpperHalfPlaneSet₅, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.zeros_countable_hc (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((beta_diffAt P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, huz⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact mobius_inj (γ i) (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu i)
      (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu0 i) (huz.trans hz.symm)

theorem fibre_countable {n : ℕ} {C : Curve n} {α : ℂ → Fin n → ℂ} (hα : IsArc C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ UpperHalfPlaneSet₅ ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u = z} ⊆ {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (coord_fibre γ P hP hi (z i)).mono hsub

theorem mobius_mul_T_zpow (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    moebiusActionComplex (g * ModularGroup.T ^ m) z = moebiusActionComplex g (z + m) := by
  simp only [moebiusActionComplex, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem arc_shift {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) (u : ℂ) :
    arcOf (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = arcOf γ P (u + 1) := by
  funext k
  show moebiusActionComplex (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = moebiusActionComplex (γ k) (P.β (u + 1) k)
  rw [mobius_mul_T_zpow, Piece.β_add_one]
  push_cast
  rfl

end ZilberPinkModularCurves.I.DenseArcs

namespace ZilberPinkModularCurves.I

open ZilberPinkModularCurves.I.DenseArcs

theorem I1a_holds : I1a := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' UpperHalfPlaneSet₅ ∩ α '' UpperHalfPlaneSet₅).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (HcN n) →
      ((∀ u ∈ UpperHalfPlaneSet₅, F (α u) = 0) ↔ ∀ u ∈ UpperHalfPlaneSet₅, F (α' u) = 0) :=
    fun F hF => ⟨vanish_transfer hα' hI F hF, vanish_transfer hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem I1b_holds : I1b := fun _ _ _ hα hS z => fibre_countable hα hS z

theorem I1c_holds : I1c := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO hpick
  have hT : ∀ m ∈ {m : ι | ¬ Good α0 (A m)}, {u | u ∈ UpperHalfPlaneSet₅ ∧ α u ∈ A m '' UpperHalfPlaneSet₅}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (I1a_holds n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => fibre_countable hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have hWc : (⋃ z ∈ W, {u | u ∈ UpperHalfPlaneSet₅ ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => fibre_countable hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ Good α0 (A m)}, {u | u ∈ UpperHalfPlaneSet₅ ∧ α u ∈ A m '' UpperHalfPlaneSet₅}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (hWc.union hBc).mono ?_
  rintro u ⟨huO, hu⟩
  by_cases huW : α u ∈ W
  · exact Or.inl (Set.mem_biUnion huW ⟨hO huO, rfl⟩)
  · have hbad : ¬ Good α0 (A (pick u)) := hu.resolve_left huW
    obtain ⟨v, hv, hvu⟩ := hpick u huO huW
    exact Or.inr (Set.mem_biUnion (x := pick u) hbad ⟨hO huO, v, hv, hvu⟩)

theorem I1d_holds : I1d := by
  intro n α0 γ α hα hγα α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (act γ z)) (HcN n) :=
    hF.comp (act_diffOn γ) (fun z hz => act_mem γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (hγα F hF)

theorem I1e_holds : I1e := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ UpperHalfPlaneSet₅ := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [arc_shift, sub_add_cancel] at this
  · intro h1 u hu
    rw [arc_shift]
    have hu' : u + 1 ∈ UpperHalfPlaneSet₅ := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end ZilberPinkModularCurves.I
