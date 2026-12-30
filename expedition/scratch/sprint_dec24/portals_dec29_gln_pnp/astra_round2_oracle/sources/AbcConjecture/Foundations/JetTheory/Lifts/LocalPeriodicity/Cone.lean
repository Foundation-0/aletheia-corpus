module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.UniformShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
open HCone

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ : Type}

theorem dist_box_left (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box x y x y'
theorem dist_box_right (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_box x y x' y
theorem nrm_box_le (x y : W.M.F) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_box x y 0 0
theorem cconv_fix (Z : NameSampleSpace → Γ) : Hadamard.IsClosedConvexNonempty {y : W.M.F | Fix Z y} := (cone_fix Z).1.cconv (cone_fix Z).2
theorem lipschitz_dist_fixedProj_fixedProj_le (Z : NameSampleSpace → Γ) (u u' : W.M.F) : dist (prZ Z u) (prZ Z u') ≤ dist u u' := by
  simpa [prZ] using (Hadamard.proj_lip (cconv_fix Z)).dist_le_mul u u'
theorem fixedProj_fix (Z : NameSampleSpace → Γ) (u : W.M.F) : Fix Z (prZ Z u) := Hadamard.proj_mem (cconv_fix Z) u
theorem fixedProj_eq_self {Z : NameSampleSpace → Γ} {u : W.M.F} (h : Fix Z u) : prZ Z u = u := Hadamard.proj_eq_self (cconv_fix Z) h
theorem dist_fixedProj_le_norm (Z : NameSampleSpace → Γ) (u : W.M.F) : dist u (prZ Z u) ≤ nrm u :=
  Hadamard.dist_proj_le (cconv_fix Z) u (cone_fix Z).1.zero
theorem norm_invariantProj_le_add_dist (u u' : W.M.F) : nrm (pr0 u) ≤ nrm (pr0 u') + dist u u' := by
  have lip : dist (pr0 u) (pr0 u') ≤ dist u u' := by
    simpa [pr0] using (Hadamard.proj_lip (isCone_isRenamingInvariant.1.cconv isCone_isRenamingInvariant.2)).dist_le_mul u u'
  have := dist_triangle (pr0 u) (pr0 u') 0
  unfold nrm
  linarith
theorem fix_box {Z : NameSampleSpace → Γ} {x y : W.M.F} (hx : Fix Z x) (hy : Fix Z y) : Fix Z (x ⊞₂ y) :=
  (cone_fix Z).1.box x hx y hy
theorem fix_smul {Z : NameSampleSpace → Γ} {x : W.M.F} (hx : Fix Z x) (c : ℝ≥0) : Fix Z (c • x) := (cone_fix Z).1.smul c x hx
theorem fix_of_eqv [Fintype Γ] {x : (NameSampleSpace → Γ) → W.M.F} (h : Eqv x) {E : NameSampleSpace → Γ} (hE : Unif E) {Z : NameSampleSpace → Δ}
    (hZ : FunOf E Z) (c : ℝ≥0) : Fix Z (c • x E) := fix_smul ((h.fix hE).mono hZ) c
theorem eqv_smul [Fintype Γ] {x : (NameSampleSpace → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem leUpToDist_zero_of_le [Fintype Γ] [AddCommGroup Γ] {x : (NameSampleSpace → Γ) → W.M.F} (h : ShiftLe x (FZ W)) :
    LeUpToDist 0 x fun E => (1 : ℝ≥0) • FZ W E := by simpa only [one_smul] using le_iff.1 h

theorem proj_eq_proj_of_funOf_of_fix_pair {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h : Indep B A) (hE : FunOf E A) {u : W.M.F}
    (hu : Fix (pair B E) u) : prZ A u = prZ E u := proj_eq_of_condIndep (condIndep_pair h hE) hE hu

def kap (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem kap_nonneg (s : Sc) : 0 ≤ kap s := Real.sqrt_nonneg _
theorem share_le_half {s : Sc} (hJ : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem dist_varFiltration_le_of_prob_ne_le {s : Sc} (hJ : 2 ≤ s.J) {Z Z' : NameSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : pr (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (FZ W Z) (FZ W Z') ≤ 2 * kap s := by
  have half := share_le_half hJ
  have fano : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ kap s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (pair Z Z') ≤ H (pair Z' Z) := H_mono (h'.pair h) (funOf_pair (funOf_snd _ _) (funOf_fst _ _))
  have e₁ := (Real.sqrt_le_sqrt (condEntropy_le_fano h h' hN)).trans (fano _ (prob_nonneg₃ _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (condEntropy_le_fano h' h hN'))).trans
    (fano _ (prob_nonneg₃ _) (prob_ne_comm Z Z' ▸ hpr))
  linarith [dist_varFiltration_le (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (hJ : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : LeUpToDist δ x fun E => ϱ • FZ W E)
include hJ hl hx h
theorem near {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E') (hpr : pr (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * kap s := by
  refine (mod_near hx h hE hE' hpr (share_le_half hJ)).trans ?_
  have : 0 < s.J := by linarith
  unfold kap
  gcongr
theorem dist_self_proj_le_of_mostly_funOf {E f : NameSampleSpace → Γ} {V : NameSampleSpace → Δ} (hE : Unif E) (hV : Loc V) (hf : FunOf f V) {τ : ℝ}
    (hpr : pr (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (prZ V (x E)) ≤ 2 * δ + 4 * ϱ * kap s := by
  refine dist_fixedProj_le_bruhatTits V (x E) fun g hg => ?_
  have moved : pr (fun ω => variableMap₂ g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.pair (hV.funOf hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((prob_renameVar g loc).trans_le hpr)
    exact prob_congr₄ fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine near hJ hl hx h (hE.variableMap₃ g) hE ((prob_le_add moved hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem box_swap {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : InInvariantPolarCone a) (ha : Fix Z a)
    (hy : Fix Z' y) (hb : Fix Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [box_comm y b, (N_cancel_var h hN ha hb hy).2, box_comm]
theorem dist_proj_pair_box_le_sqrt {Γ' : Type} {Z₁ : NameSampleSpace → Γ'} {Z₂ : NameSampleSpace → Θ} (h : Indep Z₁ Z₂) {Z : NameSampleSpace → Γ} {E : NameSampleSpace → Δ} (hZ : FunOf Z Z₁)
    (hE : FunOf E Z₂) {x y : W.M.F} (hx : Fix Z₁ x) (hy : Fix Z₂ y) (hN : InInvariantPolarCone x) (hN₀ : InInvariantPolarCone (prZ Z x)) {D ν : ℝ}
    (hD : nrm x ≤ D) (hν : nrm (pr0 (prZ E y)) ≤ ν) :
    dist (prZ (pair Z E) (x ⊞₂ y)) (prZ Z x ⊞₂ prZ E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((dist_proj_pair_box_sq_le_of_variables h hZ hE hx hy hN hN₀).trans ?_)
  have := (dist_fixedProj_le_norm Z x).trans hD
  have := (nrm_nonneg x).trans hD
  have := nrm_nonneg (pr0 (prZ E y))
  gcongr

end AbcFoundations.JetTheory.LocalPeriod
