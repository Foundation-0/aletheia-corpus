module

public import AbcConjecture.Foundations.JetTheory.Bands.Star
public import AbcConjecture.Foundations.JetTheory.Bands.Ultraproducts
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames
import AbcConjecture.Foundations.JetTheory.Bands.EquivariantMaps.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {a₂ : Act (FinitaryGL p) N}
open Member
def defect (x x' z : M.F) : ℝ := -(ip z x + ip z x')
structure Fib (X : Member a) (ε : ℝ) where
  H : Vec p → M.F
  H_g : ∀ (g : FinitaryGL p) j, j ≠ 0 → a.fil (reidx p shE g) (H j) = H (g.1 j)
  H_smul : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).clip A) ≤ dist X.lineStar (X.lineStar.clip A) + ε
  norm : |nrm (H (e p 0)) - nrm X.lineStar| ≤ ε
  mean : |(H (e p 0)).mean| ≤ ε
  kept : ∀ i ≤ 2, defect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  ipV : |ip (H (e p 0)) (X.f 0) + ip (H (e p 0)) (X.f 1) - (p + 1) * nrm (X.f 0) ^ 2| ≤ ε
  plane : (p ^ 2 + p + 1) * (X.theta - p * nrm (X.f 0) ^ 2) ≤
    sR (fun s => H (vecAt s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace Fib
variable {X : Member a} {ε : ℝ} (Φ : Fib X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := tb fun n => Φ.H (e p n)
def bl : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := ip Φ.H₀ (X.f 0) - (p + 1) * nrm (X.f 0) ^ 2 / 2
def KeptBy (G : Member a) (η : ℝ) : Prop := ∀ i ≤ 2, defect (G.f i) (G.h i) Φ.H₀ ≤ η
def Pos (η : ℝ) (Z : M.F) : Prop :=
  X.KeepsAt 0 Z → ∑ s, ip (X.F (vecAt s)) Z - η * nrm Z ≤ ip Φ.H₀ Z
def Var (η : ℝ) (Y : Member a) : Prop :=
  X.KeepsAt 0 (Y.f 0) → Y.theta ≤ X.theta + 2 * (p + 1) * ip Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + nrm (Y.f 0 ⊞₂ X.h 0)) ^ 2
def Stable (η : ℝ) : Prop :=
  ∀ (N : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom N.toPP)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := N) (φ.app ι A) = FiniteLengthSystem.lg A) (n n' : N.F), Fil.Opp n n' →
    (∀ x, Fil.Keeps n n' (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x)) →
    ∑ s, ip (FiniteLengthSystem.mapFiltration₂ φ (h Unit) (X.F (vecAt s))) n - η * nrm n ≤ ip (FiniteLengthSystem.mapFiltration₂ φ (h Unit) Φ.H₀) n
theorem exch : IsExchangeableSeq fun n => Φ.H (e p n) := fun i j =>
  ⟨a.fil (reidx p shE (finitarySwap p i j)), FlatFamily.act_isometry a _, FlatFamily.act_smul a _, fun n => by
    rw [Φ.H_g _ _ (e_ne_zero n), FlatFamily.finitarySwap_basis]⟩
theorem b_fixed (g : FinitaryGL p) : a.fil (reidx p shE g) Φ.b = Φ.b := by
  refine Φ.exch.isometry_fixes_tailBarycenter (FlatFamily.act_isometry a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.H_g _ _ (e_ne_zero n), hn]
theorem fil_reindex_bl_eq (g : FinitaryGL p) : a.fil (reidx p shE g) Φ.bl = Φ.bl := by
  rw [bl, FlatFamily.act_box, FlatFamily.act_smul, Φ.b_fixed, FlatFamily.sh_h_zero]
variable [IsAlgClosed K] (hM : M.mass = 1)
open EquivariantMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem exists_map (i : EquivariantHom a a₂) : ∃ Φ' : Fib (X.mapH i) ε, ∀ j, Φ'.H j = i.fil (Φ.H j) := by
  refine ⟨{
    H j := i.fil (Φ.H j)
    H_g g j hj := by rw [← i.fil_act, Φ.H_g g j hj]
    H_smul c j hc := by rw [Φ.H_smul c j hc]
    tail A := by
      rw [lineStar_mapEquivariant, hom_tail, hom_tail]
      exact Φ.tail A
    norm := by
      rw [lineStar_mapEquivariant, hom_nrm, hom_nrm]
      exact Φ.norm
    mean := by
      rw [hom_mean]
      exact Φ.mean
    kept n hn := by simpa only [defect, mapEquivariant_F, mapEquivariant_H, inner_equivariantHom_fil] using Φ.kept n hn
    ipV := by simpa only [mapEquivariant_F, inner_equivariantHom_fil, hom_nrm] using Φ.ipV
    plane := ?_ }, fun _ => rfl⟩
  simpa only [theta_mapEquivariant, mapEquivariant_F, mapEquivariant_H, hom_nrm, ← hom_smul, ← hom_box, sR_hom] using Φ.plane
def map (i : EquivariantHom a a₂) : Fib (X.mapH i) ε := (Φ.exists_map hM i).choose
theorem map_H (i : EquivariantHom a a₂) (j) : (Φ.map hM i).H j = i.fil (Φ.H j) := (Φ.exists_map hM i).choose_spec j
theorem map_b (i : EquivariantHom a a₂) : (Φ.map hM i).b = i.fil Φ.b := by
  rw [b, b, Φ.exch.map_tailBarycenter (hom_isometry i)]
  exact congrArg tb (funext fun n => Φ.map_H hM i _)
theorem map_planeBarycenter (i : EquivariantHom a a₂) : (Φ.map hM i).bl = i.fil Φ.bl := by
  rw [bl, bl, map_b, hom_box, hom_smul]
  rfl
theorem map_sig (i : EquivariantHom a a₂) : (Φ.map hM i).sig = i.fil Φ.sig := by
  rw [sig, sig, H₀, map_H, hom_box, hom_smul, opposite_V_mapEquivariant]
theorem map_keptBy (i : EquivariantHom a a₂) {G η} (h : Φ.KeptBy G η) : (Φ.map hM i).KeptBy (G.mapH i) η := fun n hn => by
  simpa only [defect, map_H, mapEquivariant_F, mapEquivariant_H, inner_equivariantHom_fil] using h n hn
end Fib
def Fib.Good {X : Member a₂} (Φ : Fib X 0) (i : EquivariantHom a a₂) : Prop :=
  (∀ Z, Φ.Pos 0 (i.fil Z)) ∧ ∀ Y : Member a, Φ.Var 0 (Y.mapH i)

end AbcFoundations.JetTheory
