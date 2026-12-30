module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionLaws
public import AbcConjecture.Foundations.HarderNarasimhan.RangeChange.NodeCondition
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace RangeChange
open PP PP.Sub
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k k' : ℕ}

def lab (D : Data M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem label_mono (D : Data M k) (v : Fin k) : Monotone (lab D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

theorem mem_Gam {D : Data M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.Gam e).1 ↔ ∀ v, x ∈ (sec (D.g v) (lab D v) e).1 := FiniteLengthSystem.mem_iInf_of_finite

def withRanges (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerLabel (D.z v) (R v)) : Data M k := { D with R := R, int := h }

theorem data_ext {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) : D' = D := by
  cases D
  cases D'
  congr

theorem exists_common_range {N : FiniteLengthSystem.{0} K} (D : Data M k) (D' : Data N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerLabel (D.z v) (R v)) ∧ ∀ v, IsIntegerLabel (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩

theorem Gam_raise {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hv : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.Gam (e + 1) = (D.Gam e).map (mulLin (D.g v 0 0) (D.g v 0 1) e) := by
  have node : sec (D'.g v) (lab D' v) (e + 1) =
      (sec (D.g v) (lab D v) e).map (mulLin (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine sec_succ ?_ (fun j => ?_) e
    · simpa [lab, hz, hv] using (D.int v).2.2
    · simp [lab, hz, hv]
  have other : ∀ w ≠ v, (sec (D'.g w) (lab D' w) (e + 1)).comap (mulLin (D.g v 0 0) (D.g v 0 1) e) =
      sec (D.g w) (lab D w) e := fun w h => by
    have : lab D' w = lab D w := funext fun j => by rw [lab, lab, hz, hw w h]
    rw [hg, this, comap_sec (D.det w) (D.apart h) (label_mono D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (mem_Gam.1 hx v)
    refine ⟨y, mem_Gam.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (mem_Gam.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine mem_Gam.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, mem_Gam.1 hy w, rfl⟩, (other w h).ge (mem_Gam.1 hy w)]

variable [Infinite K]

theorem labelWordSubbundle_le_iff {D : Data M k} {e : ℕ} {𝔟 : Subbundle₂ M} : D.labelWordSubbundle e ≤ 𝔟 ↔ D.Gam e ≤ 𝔟.b e :=
  ⟨fun h => (D.Gam_le_hFam le_rfl).trans (h e), D.labelWordSubbundle_le⟩

theorem labelWordSubbundle_congr {D : Data M k} {D' : Data M k'} {e : ℕ} (h : D'.Gam e = D.Gam e) : D'.labelWordSubbundle e = D.labelWordSubbundle e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [labelWordSubbundle_le_iff, labelWordSubbundle_le_iff, h]

private theorem hnCurve_step_raise_range {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hv : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.RR = D.RR + 1) (a : ℝ) :
    D'.hn.step a = D.hn.step a := by
  have row : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.labelWordSubbundle (D'.idx a) = D.labelWordSubbundle (D.idx a)
  obtain h | ⟨h, h'⟩ : D'.idx a = D.idx a + 1 ∨ D'.idx a = 0 ∧ D.idx a = 0 := by
    simp only [Data.idx, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, labelWordSubbundle_le_iff, labelWordSubbundle_le_iff, Gam_raise hg hz hv hw, map_le_iff, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact labelWordSubbundle_congr (Sub.eq_of_isEmpty _ _)

private theorem hnCurve_step_range_of_le {D' : Data M k} (a : ℝ) (n : ℕ) : ∀ D : Data M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.RR = D.RR + n → D'.hn.step a = D.hn.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq : D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [data_ext hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up : D.R ≤ D.R + Pi.single v 1 := le_self_add
    let D₁ := withRanges D _ fun w => (D.int w).mono (up w)
    have sum : D₁.RR = D.RR + 1 := by simp [D₁, withRanges, Data.RR, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (hnCurve_step_raise_range (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, withRanges]) (fun w h => by simp [D₁, withRanges, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, withRanges] using hv
    · simpa [D₁, withRanges, h] using le w

theorem hnCurve_step_setRange (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerLabel (D.z v) (R v)) (a : ℝ) :
    (withRanges D R h).hn.step a = D.hn.step a := by
  have up : ∀ {D D' : Data M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.hn.step a = D.hn.step a :=
    fun hg hz le => hnCurve_step_range_of_le a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int : ∀ v, IsIntegerLabel (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := withRanges D _ int) (D := withRanges D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)

theorem fiber_withRanges (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerLabel (D.z v) (R v)) (p : K × K) :
    (withRanges D R h).hn.fib p = D.hn.fib p :=
  Fil.ext (funext fun a => congrArg (Subbundle₂.fib · p) (hnCurve_step_setRange D R h a))

end RangeChange
end HarderNarasimhan
end AbcFoundations
