module

public import AbcConjecture.Foundations.JetTheory.CutAndMeetMaps
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.UniformShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard LocalPeriod

variable {Γ Δ Θ Λ : Type}
theorem dist_fixedProj_le_bruhatTits {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (Z : NameSampleSpace → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : Ren, variableMap₂ g Z = Z → dist (g • x) x ≤ δ) :
    dist x (prZ Z x) ≤ δ := by
  have : IsIsometricSMul (stab (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := exists_fixed (G := stab (Setoid.ker Z)) x δ fun g => h g.1 (varMove_eq_iff_mem_stabilizer.2 g.2)
  have fix : Fix Z y := fun g hg => hy ⟨g, varMove_eq_iff_mem_stabilizer.1 hg⟩
  exact (dist_proj_le ((cone_fix Z).1.cconv (cone_fix Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace LocalCut
theorem renameVar_eq_of_funOf {g : Ren} {Z : NameSampleSpace → Γ} {V : NameSampleSpace → Δ} (h : variableMap₂ g Z = Z) (hV : FunOf V Z) : variableMap₂ g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem renameVar_renameVar_inv (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g (variableMap₂ g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem renameVar_inv_renameVar (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g⁻¹ (variableMap₂ g Z) = Z := renameVar_renameVar_inv g⁻¹ Z
theorem exists_add [Fintype Γ] [AddCommGroup Γ] {E f : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z)
    (hf : FunOf f Z) : ∃ g : Ren, variableMap₂ g E = (fun ω => E ω + f ω) ∧ variableMap₂ g Z = Z := by
  obtain ⟨κ, hκ⟩ := exists_comp hf
  simpa only [Equiv.coe_addRight, ← hκ] using exists_shear hE h fun z => Equiv.addRight (κ z)
theorem exists_add₂ [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif (pair E₁ E₂))
    (h : Indep (pair E₁ E₂) Z) (h₁ : FunOf f₁ Z) (h₂ : FunOf f₂ Z) : ∃ g : Ren,
      variableMap₂ g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ variableMap₂ g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ variableMap₂ g Z = Z := by
  obtain ⟨g, hg, hZ⟩ := exists_add hE h (funOf_pair h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), hZ⟩
theorem exists_conj [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : ∃ g : Ren, variableMap₂ g E = E' :=
  conj' h.1 h'.1 (sameLaw_of_unif h h')
theorem unif_add [Fintype Γ] [AddCommGroup Γ] {E E' : NameSampleSpace → Γ} (h : Unif (pair E E')) :
    Unif fun ω => E ω + E' ω :=
  (shift (unif_pair_iff.1 h).1 (unif_pair_iff.1 h).2.2 (funOf_refl _)).1
theorem indep_rest {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {Z : NameSampleSpace → Θ} (hAB : Indep A B) (h : Indep (pair A B) Z) :
    Indep A (pair B Z) :=
  indep_right (h.symm.assoc hAB).2 (funOf_pair (funOf_snd _ _) (funOf_fst _ _))

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem eqv_smul [Fintype Γ] {x : (NameSampleSpace → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem fix_box {Z : NameSampleSpace → Γ} {x y : W.M.F} (hx : Fix Z x) (hy : Fix Z y) : Fix Z (x ⊞₂ y) :=
  (cone_fix Z).1.box _ hx _ hy
theorem fix_smul {Z : NameSampleSpace → Γ} {x : W.M.F} (hx : Fix Z x) (c : ℝ≥0) : Fix Z (c • x) := (cone_fix Z).1.smul c _ hx
theorem fix_fixedProj_apply (Z : NameSampleSpace → Γ) (u : W.M.F) : Fix Z (prZ Z u) := proj_mem ((cone_fix Z).1.cconv (cone_fix Z).2) u
theorem fixedProj_lipschitz (Z : NameSampleSpace → Γ) (u u' : W.M.F) : dist (prZ Z u) (prZ Z u') ≤ dist u u' := by
  simpa [prZ] using (proj_lip ((cone_fix Z).1.cconv (cone_fix Z).2)).dist_le_mul u u'
theorem norm_invariantProj_le (u u' : W.M.F) : nrm (pr0 u) ≤ nrm (pr0 u') + dist u u' := by
  have lip : dist (pr0 u) (pr0 u') ≤ dist u u' := by
    simpa [pr0] using (proj_lip (isCone_isRenamingInvariant.1.cconv isCone_isRenamingInvariant.2)).dist_le_mul u u'
  rw [nrm, nrm]
  linarith [dist_triangle (pr0 u) (pr0 u') 0]
theorem dist_box_left (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_box x y x' y
theorem dist_box_right (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box x y x y'
theorem nrm_box_le (x y : W.M.F) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_box x y 0 0
theorem dist_smul_fixedProj_le {g : Ren} {Z : NameSampleSpace → Γ} (h : FunOf (variableMap₂ g Z) Z) (h' : FunOf Z (variableMap₂ g Z)) (u : W.M.F) :
    dist (g • prZ Z u) (prZ Z u) ≤ dist (g • u) u := by
  rw [renaming_smul_proj, proj_congr_of_funOf h h']
  exact fixedProj_lipschitz Z _ _
theorem fixedProj_eq_of_fix_pair {Z : NameSampleSpace → Γ} {V : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h : Indep V Z) (hE : FunOf E Z) {u : W.M.F}
    (hu : Fix (pair V E) u) : prZ Z u = prZ E u := proj_eq_of_condIndep (condIndep_pair h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eqv {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := exists_conj hE hE'
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem leUpToDist_of_one_pair {δ : ℝ} {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : NameSampleSpace → Γ}
    (hE : Unif (pair E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : LeUpToDist δ x y := by
  intro E₁ E₁' hE₁
  obtain ⟨g, hg⟩ := exists_conj hE hE₁
  obtain rfl : variableMap₂ g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : variableMap₂ g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => variableMap₂ g E ω + variableMap₂ g E' ω := hx g _ (unif_add hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← g_box, ← g_box, _root_.dist_smul]
theorem leShift_renameVar {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : NameSampleSpace → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : LeShift δ x Z f y) (g : Ren) : LeShift δ x (variableMap₂ g Z) f (g • y) := by
  intro E hE hi
  have hE' := hE.variableMap₃ g⁻¹
  have hi' : Indep (variableMap₂ g⁻¹ E) Z := renameVar_inv_renameVar g Z ▸ hi.variableMap₄ g⁻¹
  have sum : g • x (fun ω => variableMap₂ g⁻¹ E ω + f (Z ω)) = x fun ω => variableMap₂ g (variableMap₂ g⁻¹ E) ω + f (variableMap₂ g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hE' hi' fun _ _ e => congrArg f e).1
  have := h _ hE' hi'
  rwa [← _root_.dist_smul g, g_box, g_box, sum, hx g _ hE', renameVar_renameVar_inv] at this

variable [W.IsDense]
theorem mod_fano {δ τ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : LeUpToDist δ x fun E => ϱ • FZ W E) {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E')
    (hτ : pr (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.pair hE'.1).funOf (by fun_of)
  have fano := H_le_fano loc 0
  simp only [sub_ne_zero] at fano
  have h0 := prob_nonneg₃ fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (pr fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (Mod hx h hE hE').trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine fano.trans ?_
  gcongr
theorem nrm_le_of_le {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (h : ShiftLe x (FZ W)) {E : NameSampleSpace → Γ} (hE : Unif E) :
    nrm (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := norm_le_of_leUpToDist hx.eqv isNormalPoint_FZ (le_iff.1 h) hE
  rw [(inInvariantPolarCone_iff _).1 (hx.inN E hE), nrm_zero, add_zero, add_zero] at this
  rwa [← hE.H, ← norm_sq_varFiltration (W := W) hE.1, Real.sqrt_sq (nrm_nonneg _)]
end Order

def Fano (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem Fano.near [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : Fano Γ τ κ) {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : LeUpToDist δ x fun E => ϱ • FZ W E) {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E')
    (hτ : pr (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (mod_fano hx h hE hE' hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem Fano.near₀ [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : Fano Γ τ κ) {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : ShiftLe x fun E => ϱ • FZ W E) {E E' : NameSampleSpace → Γ} (hE : Unif E) (hE' : Unif E')
    (hτ : pr (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.near hx (le_iff.1 h) hE hE' hτ

theorem box_swap {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {Z : NameSampleSpace → Θ} (hAB : Indep A B) (h : Indep (pair A B) Z)
    {a b c d : W.M.F} (na : InInvariantPolarCone a) (fa : Fix A a) (nb : InInvariantPolarCone b) (fb : Fix B b) (fc : Fix Z c) (fd : Fix Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iB : Indep B (pair A Z) := indep_rest hAB.symm (indep_left h (funOf_pair (funOf_snd _ _) (funOf_fst _ _)))
  have fA : Fix (pair A Z) a := fa.mono (funOf_fst _ _)
  have up : ∀ {u : W.M.F}, Fix Z u → Fix (pair A Z) u := fun hu => hu.mono (funOf_snd _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [box_comm a b, (N_cancel_var iB nb fb fA (up (fix_box fc fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(N_cancel_var (indep_left h (funOf_fst _ _)) na fa fc fd).2, box_comm _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (N_cancel_var iB nb fb (up fd) (fix_box fA (up fc))).2
theorem fixedProj_pair_box_box {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {Z : NameSampleSpace → Θ} {C : NameSampleSpace → Λ} (hAB : Indep A B) (h : Indep (pair A B) Z)
    (hC : FunOf C Z) {a b u : W.M.F} (na : InInvariantPolarCone a) (fa : Fix A a) (nb : InInvariantPolarCone b) (fb : Fix B b) (hu : Fix Z u) :
    prZ (pair A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ prZ C u := by
  have iA := indep_rest hAB h
  rw [← (N_cancel_var iA na fa (fb.mono (funOf_fst _ _)) (hu.mono (funOf_snd _ _))).2]
  exact proj_pair_box_box iA (indep_left h (funOf_snd _ _)) hC na fa nb fb hu

end LocalCut
end AbcFoundations.JetTheory
