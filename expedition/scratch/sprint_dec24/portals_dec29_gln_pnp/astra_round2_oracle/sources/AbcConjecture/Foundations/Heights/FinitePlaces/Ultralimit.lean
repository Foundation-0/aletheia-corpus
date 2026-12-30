module

public import AbcConjecture.Foundations.Heights.Transfer.LimitCone
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FinitePlaces
open TameOperations

structure Stage (A : Arith) : Type 1 where
  P : Type
  [mP : MetricSpace P]
  [hadamardInstance : Hadamard P]
  [aP : MulAction GG P]
  [iP : IsIsometricSMul GG P]
  o : P
  smul_o : ∀ g : GG, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] Stage.mP Stage.hadamardInstance Stage.aP Stage.iP

structure Stage.Laws {A : Arith} (T : Stage A) : Prop where
  ν_g : ∀ (g : GG) y, T.ν (g • y) = g • T.ν y
  ν_lip : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  ν_nrm : ∀ y, dist (T.ν y) T.o = HCone.nrm y.ctr
  b_concave : ∀ y, Hadamard.GConcave (T.b y)
  b_base : ∀ y, T.b y T.o = 0
  b_smul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  b_g : ∀ (g : GG) y p, T.b (g • y) (g • p) = T.b y p
  b_lip : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  inner_le_busemann : ∀ y z, HCone.ip y.ctr z.ctr ≤ T.b y (T.ν z)
  dist_ν_sq : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + HCone.nrm y ^ 2 - 2 * T.b y p

namespace Stage.Laws
variable {A : Arith} {T : Stage A} (h : T.Laws)
include h

theorem ν_zero : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.ν_nrm, Fil.centering_zero, HCone.nrm_zero])

theorem b_zero (p : T.P) : T.b 0 p = 0 := by simpa using h.b_smul 0 0 p

theorem abs_b_sub_le (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.b_lip y y' p T.o
  have h₂ := h.b_lip y' y p T.o
  have h₃ := h.b_lip y' 0 p q
  have h₄ := h.b_lip y' 0 q p
  simp only [h.b_base, h.b_zero] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_b_le (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.b_zero] using h.abs_b_sub_le y 0 p p
end Stage.Laws

variable {R : Regime} (S : Setup R) (T : ℕ → Stage S.A)

abbrev BoundedFiltrationFamily := PreULim R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev Pre := PreULim R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev Lim := MetricUltralimit₂ R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}
theorem Pre.mv_bdd (g : GroupSeq) (p : Pre S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).smul_o (g i), dist_smul]
def Pre.mv (g : GroupSeq) (p : Pre S T) : Pre S T := ⟨fun i => g i • p.val i, p.mv_bdd g⟩
def Pre.base : Pre S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem exists_mv (g : GroupSeq) : ∃ F : Lim S T → Lim S T, ∀ p : Pre S T, F (MetricUltralimit₂.mk p) = MetricUltralimit₂.mk (p.mv g) :=
  (MetricUltralimit₂.exists_map (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (Pre.base.mv_bdd g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def mvL (g : GroupSeq) : Lim S T → Lim S T := (exists_mv g).choose
theorem limitAction_mk (g : GroupSeq) (p : Pre S T) : mvL g (MetricUltralimit₂.mk p) = MetricUltralimit₂.mk (p.mv g) := (exists_mv g).choose_spec p
theorem limitAction_one (p : Lim S T) : mvL 1 p = p := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  exact (limitAction_mk 1 p).trans (MetricUltralimit₂.mk_congr (.of_forall fun i => one_smul _ (p.val i)))
theorem limitAction_mul (g h : GroupSeq) (p : Lim S T) : mvL (g * h) p = mvL g (mvL h p) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  rw [limitAction_mk, limitAction_mk, limitAction_mk]
  exact MetricUltralimit₂.mk_congr (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem isometry_limitAction (g : GroupSeq) : Isometry (mvL g : Lim S T → Lim S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective q
  rw [limitAction_mk, limitAction_mk, MetricUltralimit₂.dist_mk, MetricUltralimit₂.dist_mk]
  simp only [Pre.mv, dist_smul]
instance : MulAction GroupSeq (Lim S T) where
  smul := mvL
  one_smul := limitAction_one
  mul_smul := limitAction_mul
instance : IsIsometricSMul GroupSeq (Lim S T) := ⟨isometry_limitAction⟩
theorem smul_mk (g : GroupSeq) (p : Pre S T) : g • MetricUltralimit₂.mk p = MetricUltralimit₂.mk (p.mv g) := limitAction_mk g p

def busemannLimit (x : S.SetupConeUltralimit) (p : Lim S T) : ℝ := ulim R.U fun i =>
  (T i).b ((MetricUltralimit₂.mk_surjective x).choose.val i) ((MetricUltralimit₂.mk_surjective p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem div_sq_le {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [abs_one_div_mul, abs_one_div_mul, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).Laws)
include H

theorem exists_nu : ∃ F : S.SetupConeUltralimit → Lim S T, LipschitzWith 1 F ∧
    (∀ y : BoundedFiltrationFamily S, ∃ p : Pre S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : BoundedFiltrationFamily S) (p : Pre S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (MetricUltralimit₂.mk y) = MetricUltralimit₂.mk p :=
  MetricUltralimit₂.exists_map' (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.ν_lip a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.ν_zero, dist_self, mul_zero]⟩
def nuL : S.SetupConeUltralimit → Lim S T := (exists_nu H).choose
theorem nu_bdd (y : BoundedFiltrationFamily S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (exists_nu H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def preNu (y : BoundedFiltrationFamily S) : Pre S T := ⟨fun i => (T i).ν (y.val i), nu_bdd H y⟩
theorem nuLimit_mk (y : BoundedFiltrationFamily S) : nuL H (MetricUltralimit₂.mk y) = MetricUltralimit₂.mk (preNu H y) :=
  (exists_nu H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem nuLimit_zero : nuL H 0 = MetricUltralimit₂.mk Pre.base :=
  (exists_nu H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.ν_zero.symm)

theorem tendsto_busemannLimit (y : BoundedFiltrationFamily S) (q : Pre S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (busemannLimit (MetricUltralimit₂.mk y) (MetricUltralimit₂.mk q))) := by
  set y' := (MetricUltralimit₂.mk_surjective (MetricUltralimit₂.mk y)).choose
  set q' := (MetricUltralimit₂.mk_surjective (MetricUltralimit₂.mk q)).choose
  have ey : MetricUltralimit₂.mk y' = MetricUltralimit₂.mk y := (MetricUltralimit₂.mk_surjective (MetricUltralimit₂.mk y)).choose_spec
  have eq : MetricUltralimit₂.mk q' = MetricUltralimit₂.mk q := (MetricUltralimit₂.mk_surjective (MetricUltralimit₂.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (busemannLimit (MetricUltralimit₂.mk y) (MetricUltralimit₂.mk q))) := by
    refine tendsto_ultralimit_of_bounded R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (div_sq_le i (hi.abs_b_le _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((MetricUltralimit₂.mk_eq_mk.1 ey).mul (MetricUltralimit₂.tendsto_dist q' Pre.base)).add
    ((MetricUltralimit₂.tendsto_nrm y).mul (MetricUltralimit₂.mk_eq_mk.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.abs_b_sub_le _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_sq_le i le_rfl) (div_sq_le i le_rfl)

def limPlace : S.LimPlace := { B := Lim S T, ν := fun x => nuL H x.1, auxiliaryFunction₃ := fun x => busemannLimit x.1 }

end AbcFoundations.Heights.FinitePlaces
