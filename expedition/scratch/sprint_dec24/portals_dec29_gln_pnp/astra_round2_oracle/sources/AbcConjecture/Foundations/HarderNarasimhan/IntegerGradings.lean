module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.HarderNarasimhan.GradingCuts.AssociatedGraded
import AbcConjecture.Foundations.HarderNarasimhan.GradingCuts.Mesh

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

structure Cells (M : FiniteLengthSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  opp : Fil.Opp z z'
  int : IsIntegerLabel z R
namespace Cells
variable (c : Cells M)
theorem int' : IsIntegerLabel c.z' c.R := GradingCuts.intLab_opp c.opp c.int
theorem opp_smul (n : ℕ) : Fil.Opp ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.opp.smul n
def smul (n : ℕ) : Cells M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.opp_smul n, c.int.smul n⟩
def grSub (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ directSumSub fun _ => c.z.step m) ⊔ directSumSub fun _ => c.z.step (m + 1)) ⊓ directSumSub fun _ => c.z'.step (-m)
private theorem isCut : GradingCuts.IsCut c.z c.z' c.R (GradingCuts.exists_isCut c.opp c.int).choose :=
  (GradingCuts.exists_isCut c.opp c.int).choose_spec
theorem grSub_mono (ι : Type) [Fintype ι] : Monotone (c.grSub ι) := GradingCuts.gr_mono
theorem length_grSub (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteLengthSystem.lg (c.grSub ι S) = FiniteLengthSystem.lg S := c.isCut.length_associatedGraded S
theorem grSub_top (ι : Type) [Fintype ι] : c.grSub ι ⊤ = ⊤ := c.isCut.gr_top
theorem grSub_bot (ι : Type) [Fintype ι] : c.grSub ι ⊥ = ⊥ := c.isCut.gr_bot
theorem map_grSub_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.grSub ι A).map t ≤ c.grSub κ (A.map t) := c.isCut.map_gr_le t A
theorem grSub_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.grSub ι (B.comap t) ≤ (c.grSub κ B).comap t := c.isCut.gr_comap_le t B
theorem grSub_oplus {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.grSub (ι ⊕ κ) (A.oplus B) = (c.grSub ι A).oplus (c.grSub κ B) := c.isCut.gr_oplus A B
def degen : FiniteLengthSystem.Degen M M where
  gr ι _ := ⟨c.grSub ι, c.grSub_mono ι⟩
  lengthGr ι _ := c.length_grSub ι
  gr_top ι _ := c.grSub_top ι
  map_le := c.map_grSub_le
  le_comap := c.grSub_comap_le
  gr_oplus := c.grSub_oplus
theorem keeps_grSub (S : M.Sub Unit) : Fil.KeepsSub c.z c.z' (c.grSub Unit S) := c.isCut.keepsSub_gr S
theorem grSub_eq {S : M.Sub Unit} (h : Fil.KeepsSub c.z c.z' S) : c.grSub Unit S = S := c.isCut.gr_eq h
theorem inner_degeneration (x : M.F) : ip (c.degen.fil x) c.z = ip x c.z := by
  have law : Fil.law2 (c.degen.fil x) c.z = Fil.law2 x c.z := Fil.jointLaw_unique _ _ fun a b =>
    (Fil.jointLaw_Ici_prod_Ici x c.z a b).trans (c.isCut.length_gr_inf_step (x.step a) b).symm
  rw [Fil.ip_eq_integral_law2, Fil.ip_eq_integral_law2, law]
end Cells

theorem Cells.exists_idem (c : Cells M) : ∃ π : ℤ → M.toPP.defEnd, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, PP.Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, PP.Sub.mapEnd (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, PP.Sub.mapEnd (π i) ⊤) ∧
    ∀ S : M.Sub Unit, Fil.KeepsSub c.z c.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S :=
  have h := c.isCut
  ⟨GradingCuts.cell _, h.cell_idem, fun _ _ => h.cell_orth, h.sum_cell, h.img_cell, h.step_eq_iSup, h.step_eq_iSup',
    h.keepsSub_iff⟩
theorem exists_cells' {n n' : M.F} (h : Fil.Opp n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : Cells M, c.R = R ∧ c.z = intPart R ((δ⁻¹ • n).addConst θ) ∧
      (∀ S, Fil.KeepsSub n n' S → Fil.KeepsSub c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := GradingCuts.comp_mesh (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (GradingCuts.lev_mesh pos) (GradingCuts.lev_mesh' pos), eq ▸ intLab_intPart R _⟩, rfl, eq,
    fun _ => h.keepsSub_comp _ (GradingCuts.lev_mesh pos) (GradingCuts.lev_mesh' pos), fun _ => GradingCuts.comp_mesh'_step pos n'⟩
theorem exists_cells {n n' : M.F} (h : Fil.Opp n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : Cells M, c.R = R ∧ c.z = intPart R ((δ⁻¹ • n).addConst θ) ∧
      ∀ S, Fil.KeepsSub n n' S → Fil.KeepsSub c.z c.z' S :=
  (exists_cells' h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end HarderNarasimhan
namespace JetTheory
export HarderNarasimhan (Cells)
end JetTheory
end AbcFoundations
