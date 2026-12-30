module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.Equivariance
public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.GenericFibers
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Action
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
open HarderNarasimhan HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {m : ℕ}

theorem stab_iff {f : M.toPP.defEnd} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ el T, f.1 x ∈ el T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem mem_elements_mapEnd {f : M.toPP.defEnd} {T : M.Sub Unit} {y : M.W} :
    y ∈ el (T.mapEnd f) ↔ ∃ x ∈ el T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : IntGrading M}
theorem π_out (hG : G.Bdd m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem fn_eq (hG : G.Bdd m) (f : ℤ → K) : G.fn f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.ext_right fun j => ?_
  rw [G.fn_mul_π, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.orth i j hi, _root_.smul_zero]
  · intro hj
    rw [π_out hG hj, mul_zero]
theorem sum_π (hG : G.Bdd m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toPP.defEnd => f.1 x) ((fn_eq hG 1).symm.trans G.fn_one)
  simpa [LinearMap.sum_apply] using h
theorem π_mem_ge (i : ℤ) (x : M.W) : (G.π i).1 x ∈ el (G.ge i) :=
  elements_mono (le_iSup₂ (f := fun l (_ : l ≥ i) => im (G.π l)) i le_rfl) (mem_elements_mapEnd.2 ⟨x, trivial, rfl⟩)
theorem π_eq_zero {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ el (G.ge j)) : (G.π i).1 x = 0 := by
  have : (G.ge j).mapEnd (G.π i) ≤ ⊥ := by
    rw [G.mapEnd_ge]
    refine iSup₂_le fun l hl => le_of_elements_subset fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := mem_elements_mapEnd.1 hy
    rw [G.orth i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from elements_mono this (mem_elements_mapEnd.2 ⟨x, hx, rfl⟩)) ()
theorem smul_w_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.w).step a = G.ge ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [Fil.smul_step (by positivity)]
  push_cast
  rfl
theorem π_mem_smul_w (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ el ((((2 * n : ℕ) : ℝ≥0) • G.w).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fil.zero_step, mem_elements_iff₂]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [smul_w_step hn, this, Int.ceil_intCast]
    exact π_mem_ge i x
theorem le_of_mem_smul_w {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ el ((((2 * n : ℕ) : ℝ≥0) • G.w).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, HCone.zero_smul] at ha hx
    rw [Fil.zero_step, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [smul_w_step hn] at hx
    refine hi (π_eq_zero (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : PreSL2Structure M} (hS : S.toIntGrading.Bdd m)
include hS
theorem u_eq (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toIntGrading.ext_right fun j => S.toIntGrading.ext_left fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.U_deg, mul_assoc, S.orth _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.u_up α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.u_low, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.U_deg, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem v_eq (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toIntGrading.ext_right fun j => S.toIntGrading.ext_left fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.V_deg, ← mul_assoc, S.orth _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.v_low β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.v_up, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.V_deg,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : SL2Structure M)
def polyRep (hS : S.toIntGrading.Bdd m) : PolyRep K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toPP.defEnd.val.toRingHom.toMonoidHom).comp S.ρ
  ρ_lower α := (congrArg Subtype.val ((S.ρ_lower α).trans (u_eq hS α))).trans (by simp)
  ρ_upper β := (congrArg Subtype.val ((S.ρ_upper β).trans (v_eq hS β))).trans (by simp)
  ρ_diag t := (congrArg Subtype.val ((S.ρ_diag t).trans (fn_eq hS _))).trans (by simp)

theorem exists_rep [Infinite K] (hS : S.toIntGrading.Bdd m) : ∃ R : Rep K M.W m, R.toPolyRep = polyRep S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (polyRep S hS).exists_ext
  exact ⟨⟨polyRep S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.orth i j h),
    fun i hi => congrArg Subtype.val (π_out hS hi), fun i l => congrArg Subtype.val (S.V_deg i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem polyRep_stable_elements (hS : S.toIntGrading.Bdd m) {T : M.Sub Unit} (hT : S.Stable T) : (polyRep S hS).Stable (el T) :=
  fun l => ⟨stab_iff.1 (hT.2 l).1, stab_iff.1 (hT.2 l).2⟩

theorem ρ_π_mem_box (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.Stable (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ el (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      el ((((2 * n : ℕ) : ℝ≥0) • autFiltration (S.ρ g) S.toIntGrading.w ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine elements_mono (Fil.inf_le_box_step _ _ _ _) ⟨?_, stab_iff.1 (S.stab_ρ hy g) _ (stab_iff.1 (hy.1 i) x hx)⟩
  rw [← autFiltration_smul, autFiltration_step]
  exact mem_elements_mapEnd.2 ⟨_, π_mem_smul_w n i x, rfl⟩

theorem mean_automorphism_eq (u : M.toPP.defEndˣ) (x : M.F) : (autFiltration u x).mean = x.mean := by
  rw [autFiltration, FiniteLengthSystem.mapFiltration₂, Fil.mean_mapVal]
theorem mean_flag_eq_zero (s : OnePoint K) : (S.wh s).mean = 0 := by
  have h : S.toIntGrading.w.mean + S.toIntGrading.w'.mean = 0 := by rw [← Fil.mean_box, S.toIntGrading.opp_w, Fil.mean_zero]
  rw [← S.wh_infty_eq_toIntGrading, SL2Structure.wh, mean_automorphism_eq] at h
  rw [SL2Structure.wh, mean_automorphism_eq]
  linarith

end AbcFoundations.JetTheory.SectionTransport
