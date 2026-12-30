module

public import AbcConjecture.Foundations.Places.PointedProduct.Shift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub HCone

namespace FiniteLengthSystem
section Classes
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepsIn (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem StepsIn.zero (c : PP.Closed 𝒲) : StepsIn 𝒲 0 := fun a => by
  rw [Fil.zero_step]
  split_ifs
  exacts [c.top_mem Unit, c.bot Unit]
theorem StepsIn.smul (c : PP.Closed 𝒲) {y : M.F} (hy : StepsIn 𝒲 y) (t : ℝ≥0) : StepsIn 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [HCone.zero_smul]; exact StepsIn.zero c
  · exact fun a => Fil.smul_step ht y a ▸ hy _
theorem StepsIn.sh (C : M.FChain) (c : Fin C.n → ℝ) {y : M.F} (hy : StepsIn 𝒲 y) :
    StepsIn (C.cellsCl 𝒲) (C.sh c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem StepsIn.grFil (C : M.FChain) {y : M.F} (hy : StepsIn 𝒲 y) : StepsIn (C.grCl 𝒲) (C.grFil y) :=
  fun _ => ⟨_, hy _, rfl⟩

def FChain.Along (C : M.FChain) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem FChain.Along.mem {C : M.FChain} {z : M.F} (hC : C.Along z) (c : PP.Closed 𝒲) (hz : StepsIn 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.top_mem Unit, c.bot Unit, hz a]
theorem exists_along_near (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.FChain) (c : Fin C.n → ℝ), C.Along T ∧ nrm (C.sh c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := exists_chain_near (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, HCone.zero_smul, Fil.zero_step]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (Fil.smul_step h T a)⟩)]

variable (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲) (c' : PP.Closed 𝒲')
include h c c'
theorem Indep.box_assoc {x y z : M.F} (hx : StepsIn 𝒲 x) (hy : StepsIn 𝒲 y) (hz : StepsIn 𝒲' z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine Fil.box_assoc_of_distrib fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.sup_inf_pow c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [pow_unit] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.FChain} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem FChain.sh_box_indep (l : Fin C.n → ℝ) {y z : M.F} (hy : StepsIn 𝒲 y) (hz : StepsIn 𝒲' z) :
    C.sh l (y ⊞₂ z) = C.sh l y ⊞₂ C.grFil z := by
  rw [← C.sh_zero, C.sh_box l 0 fun j a b => FChain.cell_inf_cell_le h c c' hC j (hy a) (hz b), add_zero]
theorem FChain.grFil_box_indep {y z : M.F} (hy : StepsIn 𝒲' y) (hz : StepsIn 𝒲' z) :
    C.grFil (y ⊞₂ z) = C.grFil y ⊞₂ C.grFil z := by
  refine (Fil.box_eq_of_levels (fun a b => ?_) (by simp only [C.mean_grFil, Fil.mean_box, le_refl])).symm
  rw [C.grFil_step, C.grFil_step, C.grFil_step, ← FChain.grMap_inf h c c' hC (hy a) (hz b)]
  exact (C.grMap Unit).monotone (Fil.inf_le_box_step y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hv : HasUnits v) (C : M.FChain) (l : Fin C.n → ℝ)
include hm

theorem FChain.abs_level_le {V : M.F} (hV : V.mean = 0) : |C.level l| ≤ nrm (C.sh l V) := by
  have := Fil.abs_mean_le_nrm (L := C.gr.Sub Unit) (C.mass_gr.trans hm) (C.sh l V)
  rwa [C.mean_sh, hV, zero_sub, abs_neg] at this

include hv
theorem FChain.joinDegree_sh_eq_sub_level (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.sh l (y i)) β = jd v (fun i => C.grFil (y i)) β - Fintype.card ρ * C.level l := by
  have h₁ := joinDegree_box_le (C.mass_gr.trans hm) hv (C.sh l 0) (fun i => C.sh 0 (y i)) β
  have h₂ := joinDegree_box_le (C.mass_gr.trans hm) hv (C.sh (-l) 0) (fun i => C.sh l (y i)) β
  have e : C.level (-l) = -C.level l := by simp [FChain.level]
  simp only [C.sh_zero_box, add_zero, neg_add_cancel, C.mean_sh, Fil.mean_zero, e] at h₁ h₂
  simp only [C.sh_zero] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.level l| ≤ η)
include hη
theorem FChain.joinDegree_sh_le (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.sh l (y i)) β ≤ jd v y β + Fintype.card ρ * η := by
  have h₁ : jd v (fun i => C.grFil (y i)) β ≤ jd v y β := joinDegree_degeneration_le hm hv C.cellDegen y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.joinDegree_sh_eq_sub_level hm hv]
  linarith
theorem FChain.sub_le_joinDegree_shift {T : M.F} (hT : T.mean = 0) (na : ∀ a, T.law {a} = 0) (hC : C.Along T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ jd v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ jd v (fun i => C.sh l (y i)) β := by
  have h₁ : L ≤ jd v (fun i => C.grFil (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (joinDegree_box_le_gr hm hv hT na C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.joinDegree_sh_eq_sub_level hm hv]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure Bigr (𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteLengthSystem.{u} K
  mass : N.mass = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  𝒱' : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : PP.Closed 𝒱
  closed' : PP.Closed 𝒱'
  indep : N.Indep 𝒱 𝒱'
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepsIn 𝒲 y → StepsIn 𝒱 (G y)
  steps' : ∀ y, StepsIn 𝒲' y → StepsIn 𝒱' (G' y)
  small : nrm (G (ϱ • T)) ≤ η
  small' : nrm (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasUnits v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn 𝒲' (y' i)) →
      jd v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ jd v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasUnits v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn 𝒲' (y' i)) →
      (∀ (σ : ℝ≥0) i, StepsIn 𝒲' (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ jd v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ jd v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_bigr (hm : M.mass = 1) (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲) (c' : PP.Closed 𝒲') {T T' : M.F}
    (hT : StepsIn 𝒲 T) (hT' : StepsIn 𝒲' T') (m₀ : T.mean = 0) (m₀' : T'.mean = 0) (na : ∀ a, T.law {a} = 0)
    (na' : ∀ a, T'.law {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (Bigr 𝒲 𝒲' T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := exists_along_near T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exists_along_near (C.grFil T') ϱ hη
  have mC := hC.mem c hT
  have hm₁ := C.mass_gr.trans hm
  have h₁ : C.gr.Indep (C.grCl 𝒲') (C.cellsCl 𝒲) := Indep.symm (FChain.indep_gr h c mC)
  have c₁ := FChain.closed_cellsCl c mC
  have c₁' := FChain.closed_grCl h c c' mC
  have mC' := hC'.mem c₁' (hT'.grFil C)
  have lev : |C.level l| ≤ η := (C.abs_level_le hm l (by rw [Fil.mean_smul, m₀, mul_zero])).trans hl
  have lev' : |C'.level l'| ≤ η :=
    (C'.abs_level_le hm₁ l' (by rw [Fil.mean_smul, C.mean_grFil, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, StepsIn 𝒲 y → StepsIn 𝒲' y' →
      C'.grFil (C.sh l y) ⊞₂ C'.sh l' (C.grFil y') = C'.sh l' (C.sh l (y ⊞₂ y')) := fun hy hy' => by
    rw [FChain.sh_box_indep h c c' mC l hy hy', box_comm (C.sh l _),
      FChain.sh_box_indep h₁ c₁' c₁ mC' l' (hy'.grFil C) (hy.sh C l), box_comm]
  refine ⟨{
    N := C'.gr
    mass := C'.mass_gr.trans hm₁
    𝒱 := C'.grCl (C.cellsCl 𝒲)
    𝒱' := C'.cellsCl (C.grCl 𝒲')
    closed := FChain.closed_grCl h₁ c₁' c₁ mC'
    closed' := FChain.closed_cellsCl c₁' mC'
    indep := Indep.symm (FChain.indep_gr h₁ c₁' mC')
    G y := C'.grFil (C.sh l y)
    G' y := C'.sh l' (C.grFil y)
    steps y hy := (hy.sh C l).grFil C'
    steps' y hy := (hy.grFil C).sh C' l'
    small := (C'.nrm_grFil _).trans_le hl
    small' := by rwa [C.grFil_smul]
    upper := fun hv y y' β hy hy' => ?_
    lower := fun hv y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.joinDegree_sh_le hm₁ hv l' lev' (fun i => C.sh l (y i ⊞₂ y' i)) β,
      C.joinDegree_sh_le hm hv l lev (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.sub_le_joinDegree_shift hm₁ hv l' lev' ((C.mean_grFil T').trans m₀') (fun a => by rw [C.law_grFil, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.grFil T' ⊞₂ C.sh l (y i ⊞₂ y' i) = C.sh l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [FChain.sh_box_indep h c c' mC l (hy i) (hy' i), FChain.sh_box_indep h c c' mC l (hy i) (hs σ i),
        FChain.grFil_box_indep h c c' mC (hT'.smul c' σ) (hy' i), C.grFil_smul, box_comm (C.sh l _),
        box_comm (C.sh l _),
        h₁.box_assoc c₁' c₁ ((hT'.grFil C).smul c₁' σ) ((hy' i).grFil C) ((hy i).sh C l)]
    simp only [e]
    refine C.sub_le_joinDegree_shift hm hv l lev m₀ na hC _ β fun τ => ?_
    simp only [fun i => (h.box_assoc c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end FiniteLengthSystem
end AbcFoundations
