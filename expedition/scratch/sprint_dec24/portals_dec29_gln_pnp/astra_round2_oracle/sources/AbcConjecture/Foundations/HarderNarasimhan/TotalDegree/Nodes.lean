module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactOfCurves
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace TotalDegree
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem det_ne_zero (v : OnePoint K) : (nodeMat v).det ≠ 0 := by
  rw [det_nodeMat]
  exact one_ne_zero

theorem apart_of_ne {v w : OnePoint K} (h : v ≠ w) :
    nodeMat v 0 0 * nodeMat w 0 1 ≠ nodeMat v 0 1 * nodeMat w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [nodeMat]
  · simp [nodeMat]
  · simpa [nodeMat] using fun e => h (congrArg _ e.symm)

structure Enum (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem enum_equivFin (N : Finset (OnePoint K)) : Enum N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem Enum.sum_eq {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : Enum N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v hv => by simpa using (h.mem v).1 hv) fun _ _ => rfl).symm

def nodeData {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerLabel (z v) (R v)) : Data M k where
  g v := nodeMat (nd v)
  det _ := det_ne_zero _
  apart _ _ h := apart_of_ne (inj.ne h)
  z := z
  R := R
  int := int

def degB (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : Subbundle₂ M) : ℝ :=
  ∑ v, 𝔟.con (nodeMat (nd v)) (z v) - 𝔟.dg

theorem subbundleDegree_nodeData {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerLabel (z v) (R v)) (𝔟 : Subbundle₂ M) : (nodeData inj z R int).degB 𝔟 = degB nd z 𝔟 := by
  simp only [degB, 𝔟.con_eq_conInt (det_ne_zero _) (int _)]
  rfl

def floorAt (θ : ℝ) (z : M.F) : M.F := (z.addConst θ).round 1 0 one_pos

theorem floorAt_step (θ : ℝ) (z : M.F) (a : ℝ) : (floorAt θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [floorAt]

theorem intLab_floorAt {z : M.F} {R : ℝ} (h : z.Within R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerLabel (floorAt θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [floorAt_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [floorAt_step]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem intervalIntegrable_con (𝔟 : Subbundle₂ M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.con (nodeMat v) (floorAt θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.con_mono (det_ne_zero v) fun a => ?_
  rw [floorAt_step, floorAt_step]
  exact z.anti (sub_le_sub_left h _)

theorem intervalIntegrable_sum_con (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : Subbundle₂ M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.con (nodeMat (nd v)) (floorAt θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => intervalIntegrable_con 𝔟 (nd v) (z v)

theorem intervalIntegrable_subbundleDegree (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : Subbundle₂ M) :
    IntervalIntegrable (fun θ => degB nd (fun v => floorAt θ (z v)) 𝔟) volume 0 1 :=
  (intervalIntegrable_sum_con nd z 𝔟).sub intervalIntegrable_const

theorem subbundleDegree_eq_integral (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : Subbundle₂ M) :
    degB nd z 𝔟 = ∫ θ in (0 : ℝ)..1, degB nd (fun v => floorAt θ (z v)) 𝔟 := by
  simp only [degB]
  rw [intervalIntegral.integral_sub (intervalIntegrable_sum_con nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrable_con 𝔟 (nd v) (z v)]
  simp only [𝔟.con_eq_integral (det_ne_zero _) (z _), floorAt, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 𝔟' : Subbundle₂ M}

theorem subbundleDegree_supermodular₂ (inj : Function.Injective nd) (hz : ∀ v, (z v).Within R) (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    degB nd z 𝔟 + degB nd z 𝔟' ≤ degB nd z (𝔟.join 𝔟') + degB nd z (𝔟.inf 𝔟') := by
  simp only [subbundleDegree_eq_integral nd z,
    ← intervalIntegral.integral_add (intervalIntegrable_subbundleDegree nd z _) (intervalIntegrable_subbundleDegree nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_subbundleDegree nd z _).add (intervalIntegrable_subbundleDegree nd z _))
    ((intervalIntegrable_subbundleDegree nd z _).add (intervalIntegrable_subbundleDegree nd z _)) fun θ hθ => ?_
  simpa only [subbundleDegree_nodeData] using
    (nodeData inj _ _ fun v => intLab_floorAt (hz v) hθ).subbundleDegree_supermodular h h'

theorem subbundleDegree_le_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).Within R)
    (hz' : ∀ v, (d.fil (z v)).Within R) (h : 𝔟.FinDeg) :
    degB nd z 𝔟 ≤ degB nd (fun v => d.fil (z v)) (𝔟.degen d) := by
  rw [subbundleDegree_eq_integral, subbundleDegree_eq_integral nd fun v => d.fil (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_subbundleDegree nd z _)
    (intervalIntegrable_subbundleDegree nd _ _) fun θ hθ => ?_
  simpa only [subbundleDegree_nodeData] using (nodeData inj _ _ fun v => intLab_floorAt (hz v) hθ).subbundleDegree_le_degeneration d
    (nodeData inj _ _ fun v => intLab_floorAt (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : Lev K)

omit [Infinite K] in
theorem Q_zero : Λ.Q 0 = 1 := by simp [Lev.Q]
omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Lev.Q, pow_succ']
omit [Infinite K] in
theorem root_injective (f : ℕ) : Function.Injective (Λ.root f) := Function.LeftInverse.injective (Λ.up_root f)

def degL (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : Subbundle₂ M) : ℝ :=
  ∑ v ∈ N, 𝔟.conAt Λ f v (z v) - 𝔟.dg / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem Enum.levelDegree_eq_subbundleDegree_div (hN : Enum N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : Subbundle₂ M) :
    degL Λ N z f 𝔟 = degB (Λ.root f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [degL, degB, hN.sum_eq, sub_div, Finset.sum_div]
  rfl

theorem levelDegree_supermodular (hz : ∀ v, (z v).Within R) (f : ℕ) (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    degL Λ N z f 𝔟 + degL Λ N z f 𝔟' ≤ degL Λ N z f (𝔟.join 𝔟') + degL Λ N z f (𝔟.inf 𝔟') := by
  simp only [(enum_equivFin N).levelDegree_eq_subbundleDegree_div, ← add_div]
  exact div_le_div_of_nonneg_right (subbundleDegree_supermodular₂ ((root_injective Λ f).comp (enum_equivFin N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem within_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') {y : M.F} (h : y.Within R) : (d.fil y).Within R where
  low a ha := (congrArg (d.gr Unit) (h.low a ha)).trans (d.gr_top Unit)
  high a ha := (congrArg (d.gr Unit) (h.high a ha)).trans (Fil.map_bot_of_val _ (d.lengthGr Unit))

theorem levelDegree_le_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (hz : ∀ v, (z v).Within R) (f : ℕ) (h : 𝔟.FinDeg) :
    degL Λ N z f 𝔟 ≤ degL Λ N (fun v => d.fil (z v)) f (𝔟.degen d) := by
  simp only [(enum_equivFin N).levelDegree_eq_subbundleDegree_div, FiniteLengthSystem.Degen.fil, ← Fil.mapVal_smul]
  exact div_le_div_of_nonneg_right (subbundleDegree_le_degen d ((root_injective Λ f).comp (enum_equivFin N).inj)
    (fun _ => (hz _).smul _) (fun _ => within_degen d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end TotalDegree
end HarderNarasimhan
end AbcFoundations
