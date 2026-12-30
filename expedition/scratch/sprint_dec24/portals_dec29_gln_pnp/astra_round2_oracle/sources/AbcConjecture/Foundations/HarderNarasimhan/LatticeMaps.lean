module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeDegree
import AbcConjecture.Foundations.HarderNarasimhan.CurveMaps.SubbundleMaps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace Cv
set_option linter.unusedSectionVars false
section Hom
variable {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
  (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
include hφ in
theorem isCurve_hom (x : Cv Λ M) : IsCurvePoint Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, CurveMaps.near_hom φ hφ h⟩
def hom : Cv Λ M →o Cv Λ N := ⟨fun x => ⟨_, isCurve_hom φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem val_hom (x : Cv Λ M) : val (hom φ hφ x) = val x := hφ _
theorem hom_top : hom φ hφ (⊤ : Cv Λ M) = ⊤ :=
  Cv.ext fun s => (congrArg (φ.app Unit) (top_ev s)).trans (φ.app_top.trans (top_ev s).symm)
theorem hom_inf (x y : Cv Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ValLat.eq_of_le_of_val_le ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [val_hom]
  exact tendsto_nhds_unique (tendsto_inf _ _)
    ((tendsto_inf x y).congr fun s => ((congrArg val (φ.app_inf _ _)).symm.trans (hφ _)).symm)
theorem hom_sup (x y : Cv Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (ValLat.eq_of_le_of_val_le ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := ValLat.modular (hom φ hφ x) (hom φ hφ y)
  rw [← hom_inf, val_hom, val_hom, val_hom] at this
  rw [val_hom]
  linarith [ValLat.modular x y]
theorem degree_hom_le (x : Cv Λ M) : dg (hom φ hφ x) ≤ dg x :=
  CurveMaps.degree_le_of_near fun _ _ 𝔟 h => ⟨_, CurveMaps.near_hom φ hφ h, (𝔟.hom_rank_degree φ hφ).2.2.le⟩
private theorem hom_gen (f : ℕ) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_rank_degree φ hφ).2.1.2 h) :=
  Cv.ext fun s => (CurveMaps.at_hom φ hφ 𝔟 f s).symm
theorem con_hom (s : OnePoint K) (z : M.F) (x : Cv Λ M) : con s (FiniteLengthSystem.mapFiltration₂ φ hφ z) (hom φ hφ x) = con s z x := by
  simpa using CurveMaps.con_map_eq (hom φ hφ).monotone (val_hom φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [hom_gen, con_gen, CurveMaps.conAt_hom, one_mul]) x
end Hom
section Mob
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem isCurve_mobius (x : Cv Λ M) : IsCurvePoint Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, CurveMaps.near_mobius_twist γ h⟩
def mobiusFun (x : Cv Λ M) : Cv Λ M := ⟨fun s => x.1 (γ • s), isCurve_mobius γ x⟩
def mobiusOrderIso : Cv Λ M ≃o Cv Λ M where
  toFun := mobiusFun γ
  invFun := mobiusFun γ⁻¹
  left_inv x := Cv.ext fun s => by simp [mobiusFun]
  right_inv x := Cv.ext fun s => by simp [mobiusFun]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [mobiusFun] using this, fun h s => h _⟩
theorem val_mobius (x : Cv Λ M) : val (mobiusOrderIso γ x) = val x := val_ev _ x
theorem degree_mobius (x : Cv Λ M) : dg (mobiusOrderIso γ x) = dg x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : Cv Λ M), dg (mobiusOrderIso γ x) ≤ dg x := fun γ x =>
    CurveMaps.degree_le_of_near fun _ _ 𝔟 h => ⟨_, CurveMaps.near_mobius_twist γ h, (𝔟.mobius_rank_finDeg_degree _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg dg ((mobiusOrderIso γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem con_mobius (s : OnePoint K) (z : M.F) (x : Cv Λ M) : con s z (mobiusOrderIso γ x) = con (γ • s) z x := by
  refine (CurveMaps.con_map_eq (mobiusOrderIso γ).monotone (val_mobius γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : mobiusOrderIso γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.subbundleMobius (CurveMaps.twist Λ f γ)) ((𝔟.mobius_rank_finDeg_degree _).2.1.2 h) :=
    Cv.ext fun s => (CurveMaps.at_mobius_twist γ 𝔟 f s).symm
  rw [e, con_gen, CurveMaps.contactAt_mobius_twist, one_mul]
end Mob
theorem isCurve_up (x : Cv Λ M) : IsCurvePoint Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, CurveMaps.near_up h⟩
theorem isCurve_root (x : Cv Λ M) : IsCurvePoint Λ fun s => x.1 (Λ.root 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, CurveMaps.near_root h⟩
def upFun (x : Cv Λ M) : Cv Λ M := ⟨fun s => x.1 (Λ.up 1 s), isCurve_up x⟩
def rootFun (x : Cv Λ M) : Cv Λ M := ⟨fun s => x.1 (Λ.root 1 s), isCurve_root x⟩
def frob : Cv Λ M ≃o Cv Λ M where
  toFun := upFun
  invFun := rootFun
  left_inv x := Cv.ext fun s => by simp [upFun, rootFun, Lev.up_root]
  right_inv x := Cv.ext fun s => by simp [upFun, rootFun, Lev.root_up]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.root 1 s)
    simpa [upFun, Lev.up_root] using this, fun h s => h _⟩
theorem frob_apply (x : Cv Λ M) (s : OnePoint K) : (frob x).1 s = x.1 (Λ.up 1 s) := rfl
theorem val_frob (x : Cv Λ M) : val (frob x) = val x := val_ev _ x
theorem degree_frobenius (x : Cv Λ M) : dg (frob x) = Λ.q * dg x := by
  rw [← one_mul (dg (frob x)), ← Nat.cast_one]
  refine le_antisymm (CurveMaps.mul_degree_le_of_near one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, CurveMaps.near_up h, ?_⟩)
    (CurveMaps.mul_degree_le_of_near Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull_rank_degree Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [frob_apply, Lev.up_root] using CurveMaps.near_root h
  · rw [CurveMaps.mul_div_Q_succ, Nat.cast_one, one_mul]
private theorem frob_gen (f : ℕ) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) :
    frob (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_rank_degree Λ).2.1.2 h) :=
  Cv.ext fun s => (CurveMaps.at_pull_up 𝔟 f s).symm
theorem con_frob (s : OnePoint K) (z : M.F) (x : Cv Λ M) :
    con s ((Λ.q : ℝ≥0) • z) (frob x) = Λ.q * con (Λ.up 1 s) z x :=
  CurveMaps.con_map_eq frob.monotone val_frob Λ.q.cast_nonneg (fun f 𝔟 h => by rw [frob_gen, con_gen, CurveMaps.conAt_pull]) x
section Degen
variable {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N)
theorem exists_degen : ∃ F : Cv Λ M →o Cv Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => ValLat.d1 ((F x).1 s) (d.gr Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using CurveMaps.exists_degen_generic (Λ := Λ) d
  refine ⟨⟨F, fun x y h => CurveMaps.le_of_generic (hF x) (hF y) fun s => (d.gr Unit).monotone (h s)⟩,
    fun x => CurveMaps.val_of_generic (hF x) fun s => (d.lengthGr Unit _).trans (val_ev s x),
    CurveMaps.eq_of_generic (hF ⊤) ?_, hF⟩
  simp only [top_ev, d.gr_top, ValLat.d1_self, tendsto_const_nhds]
def degen : Cv Λ M →o Cv Λ N := (exists_degen d).choose
theorem val_degen (x : Cv Λ M) : val (degen d x) = val x := (exists_degen d).choose_spec.1 x
theorem degen_top : degen d (⊤ : Cv Λ M) = ⊤ := (exists_degen d).choose_spec.2.1
theorem tendsto_degen (x : Cv Λ M) :
    Tendsto (fun s => ValLat.d1 ((degen d x).1 s) (d.gr Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_degen d).choose_spec.2.2 x
theorem degen_gen (f : ℕ) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) :
    degen d (gen Λ f 𝔟 h) = gen Λ f (𝔟.degen d) (𝔟.degen_spec d h).1 :=
  CurveMaps.eq_of_generic (tendsto_degen d _) (CurveMaps.tendsto_at_degen d h f)
theorem degree_degeneration_le (x : Cv Λ M) : dg (degen d x) ≤ dg x := by
  refine CurveMaps.degree_le_of_near fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.degen_spec d h.1
  have near := (d1_le_iff x (gen Λ f 𝔟 h.1) ε).2 h.2
  have near' := (ValLat.d1_map_le (degen d).monotone (val_degen d) x (gen Λ f 𝔟 h.1)).trans near
  rw [degen_gen] at near'
  exact ⟨𝔟.degen d, ⟨fin, (d1_le_iff (degen d x) (gen Λ f _ fin) ε).1 near'⟩, le⟩
end Degen
end Cv
end HarderNarasimhan
end AbcFoundations
