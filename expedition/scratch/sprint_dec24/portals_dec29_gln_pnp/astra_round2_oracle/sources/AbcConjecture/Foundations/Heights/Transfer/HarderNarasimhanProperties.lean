module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone
import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.NormalTail.Tail
import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.Preliminaries.Filtrations.Flat

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (hM : M.mass = 1)
set_option linter.unusedSectionVars false

private theorem apart_nodeMat {a b : OnePoint K} (h : a ≠ b) :
    HarderNarasimhan.nodeMat a 0 0 * HarderNarasimhan.nodeMat b 0 1 ≠ HarderNarasimhan.nodeMat a 0 1 * HarderNarasimhan.nodeMat b 0 0 := by
  cases a <;> cases b <;> simp_all [HarderNarasimhan.nodeMat, eq_comm]
private def nodeData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) : HarderNarasimhan.Data M k where
  g v := HarderNarasimhan.nodeMat (N v)
  det v := by rw [HarderNarasimhan.det_nodeMat]; exact one_ne_zero
  apart _ _ h := apart_nodeMat (hN.ne h)
  z := z
  R := ρ
  int := hz
private theorem injective_nodes (D : HarderNarasimhan.Data M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • HarderNarasimhan.nodeMat (N v) 0) : Function.Injective N := fun v w e => by
  by_contra hvw
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨c', hc'⟩ := hg w
  refine D.apart hvw ?_
  simp only [hc, hc', e, Pi.smul_apply, smul_eq_mul]
  ring

set_option linter.unusedVariables false in
theorem hI_eq (D : HarderNarasimhan.Data M k) (N : Fin k → OnePoint K) (hg : ∀ v, ∃ c : K, D.g v 0 = c • HarderNarasimhan.nodeMat (N v) 0)
    {s : K × K} (hs : s ≠ 0) : hI hM N D.z s = (D.h hM).fib s := by
  have ex : ∃ D' : HarderNarasimhan.Data M k, (∀ v, D'.g v = HarderNarasimhan.nodeMat (N v)) ∧ D'.z = D.z :=
    ⟨nodeData (injective_nodes D hg) D.int, fun _ => rfl, rfl⟩
  have same := HarderNarasimhan.hnCurve_fiber_congr ex.choose D (.refl _) 0 (fun v => (ex.choose_spec.1 v).symm ▸ hg v)
    (fun v => by simp [ex.choose_spec.2, Fil.addConst_zero]) (by simp) s 1 one_ne_zero
  rw [hI, dite_eq_left ex]
  simpa [Fil.addConst_zero] using same.symm
theorem exists_data {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) : ∃ D : HarderNarasimhan.Data M k, (∀ v, D.g v = HarderNarasimhan.nodeMat (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨nodeData hN hz, fun _ => rfl, rfl, rfl⟩
private theorem hI_nodeData {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : hI hM N z s = (nodeData hN hz).hn.fib s :=
  hI_eq hM (nodeData hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
private theorem fib_zero (D : HarderNarasimhan.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.hn.fib s = 0 := by
  let D₀ : HarderNarasimhan.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := HarderNarasimhan.hnCurve_fiber_congr D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [HarderNarasimhan.hnCurve_fiber_zero_nodes D₀ s hs, Fil.addConst_zero] using drop
theorem hI_lip {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, HarderNarasimhan.IsIntegerLabel (z v) ρ) (hz' : ∀ v, ∃ ρ, HarderNarasimhan.IsIntegerLabel (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (hI hM N z s) (hI hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ HCone.nrm (hI hM N z s) ≤ ∑ v, HCone.nrm (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [hI_nodeData hM hN hz hs, hI_nodeData hM hN hz' hs]
  refine ⟨HarderNarasimhan.dist_harderNarasimhan_fiber_le (nodeData hN hz) (nodeData hN hz') rfl s hs, ?_⟩
  have := HarderNarasimhan.dist_harderNarasimhan_fiber_le (nodeData hN hz) (nodeData hN fun _ => HarderNarasimhan.IsIntegerLabel.zero) rfl s hs
  rwa [fib_zero (nodeData hN fun _ => HarderNarasimhan.IsIntegerLabel.zero) (fun _ => rfl) hs] at this
theorem hI_nrm {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, HarderNarasimhan.IsIntegerLabel (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    HCone.nrm (hI hM N z s) = HCone.nrm (hI hM N z s') := by
  choose ρ hz using hz
  rw [hI_nodeData hM hN hz hs, hI_nodeData hM hN hz hs', ← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _),
    Fil.nrm_sq_eq, Fil.nrm_sq_eq, HarderNarasimhan.Curve.law_fib _ hs hs']
theorem N3_injective : Function.Injective (N3 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [N3]
theorem intLab_rc (ρ : ℕ) (x : M.F) : HarderNarasimhan.IsIntegerLabel (rc ρ x) ρ := by
  refine .of_within (fun a => ?_) (Fil.within_clip_self _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [rc, Fil.step_clip_eq_ite, NNReal.coe_natCast, low, high, Fil.round_step, sub_zero, div_one, Int.ceil_intCast]

open Classical in
private theorem image_three (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
open Classical in
private theorem sum_nodes {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) := Finset.sum_image hN.injOn

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem hS_eq_hI {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, HarderNarasimhan.IsIntegerLabel (z v) ρ) (s : OnePoint K) : hS p N z s = hI hM N z (HarderNarasimhan.pt s) := by
  choose ρ hz using hz
  rw [hI_nodeData hM hN hz (HarderNarasimhan.pt_ne_zero s)]
  refine JetTheory.hInf_eq_fib p _ _ s _ N (by simp) (fun v => ?_) fun v => (hN.extend_apply z 0 v).symm
  change HarderNarasimhan.nodeMat (N v) 0 0 * (HarderNarasimhan.pt (N v)).1 + HarderNarasimhan.nodeMat (N v) 0 1 * (HarderNarasimhan.pt (N v)).2 = 0
  cases N v <;> simp [HarderNarasimhan.nodeMat, HarderNarasimhan.pt]
theorem hS_lip {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F) (s : OnePoint K) :
    dist (hS p N z s) (hS p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ HCone.nrm (hS p N z s) ≤ ∑ v, HCone.nrm (z v) :=
  ⟨(JetTheory.hInf_lip p _ _ _ s).trans_eq (by simp only [sum_nodes hN, hN.extend_apply]),
    (JetTheory.nrm_hInf_le p _ _ s).trans_eq (by simp only [sum_nodes hN, hN.extend_apply])⟩
set_option linter.unusedVariables false in
theorem hS_nrm {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    HCone.nrm (hS p N z s) = HCone.nrm (hS p N z s') := JetTheory.hInf_nrm p _ _ s s'
theorem hS_three (x y z : M.F) : let h := hS p (N3 K) ![x, y, z] (0 : K)
    HCone.nrm h ^ 2 ≤ HCone.ip x h + HCone.ip (y ⊞₂ z) h := by
  have inj := N3_injective (K := K)
  have main := three_nodes p hM (N3 K 0) (N3 K 1) (N3 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (N3 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [hS, image_three]
  exact main
omit hM in
theorem hS_smul (W : LeveledPartitionPartyModel K) (g : GG) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • hS p N z s = hS p N (fun v => g • z v) s := by
  classical
  refine (JetTheory.hInf_hom p _ _ s (W.act.hom g) (W.act_length g Unit)).symm.trans (JetTheory.hInf_congr p _ _ _ s fun v hv => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
  rw [hN.extend_apply, hN.extend_apply]
  rfl

omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : LeveledPartitionPartyModel K) {Γ Δ : Type}
theorem norm_sq_label_eq_entropy (l : ℝ≥0) {Z : NameSampleSpace → Γ} (h : Loc Z) : HCone.nrm (lab W l Z) ^ 2 = l ^ 2 * JetTheory.H Z := by
  rw [← JetTheory.norm_sq_varFiltration (W := W) h, ← mul_pow, ← nrm_smul]
  rfl
theorem inner_label_eq_entropy (l l' : ℝ≥0) {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : JetTheory.FunOf Z' Z) :
    HCone.ip (lab W l Z) (lab W l' Z') = l * l' * JetTheory.H Z' := by
  rw [← JetTheory.inner_FZ_eq_entropy_of_funOf (W := W) h h', ← coneInner_smul_smul]
  rfl
theorem dist_label_le_entropy (l : ℝ≥0) {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(JetTheory.H (JetTheory.pair Z Z') - JetTheory.H Z') + √(JetTheory.H (JetTheory.pair Z Z') - JetTheory.H Z)) :=
  (HCone.dist_smul l _ _).trans_le (mul_le_mul_of_nonneg_left (JetTheory.dist_varFiltration_le h h') l.coe_nonneg)
theorem group_smul_label (g : GG) (l : ℝ≥0) {Z : NameSampleSpace → Γ} (h : Loc Z) : g • lab W l Z = lab W l (variableMap₂ g Z) :=
  (W.mv_smul g l _).trans (congrArg (l • ·) (JetTheory.smul_varFiltration g h))
private theorem law_label_eq_gaussian (l : ℝ≥0) {Z : NameSampleSpace → Γ} (h : Loc Z) :
    (lab W l Z).law = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(JetTheory.H Z) * z := by
  have law : (W.F (LeveledPartitionParty.F (Setoid.ker Z))).law = _ := JetTheory.law_varFiltration h
  rw [lab, Fil.law_smul, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (JetTheory.H_nonneg Z), JetTheory.H_nonneg Z]
theorem dist_label_roundedClipped_le (l : ℝ≥0) {Z : NameSampleSpace → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (rc ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * JetTheory.H Z) / ρ := by
  have tail := NormalTail.dist_clip_le (law_label_eq_gaussian W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := Fil.dist_round (θ := 0) one_pos (lab W l Z)
  have clip := (Fil.lipschitzWith_one_clip (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).round 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (JetTheory.H_nonneg Z), NNReal.coe_natCast] at tail
  rw [show AbcFoundations.mass (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).clip ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))

end AbcFoundations.Heights
