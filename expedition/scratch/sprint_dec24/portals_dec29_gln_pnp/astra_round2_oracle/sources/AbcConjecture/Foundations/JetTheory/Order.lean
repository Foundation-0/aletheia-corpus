module

public import AbcConjecture.Foundations.JetTheory.IndependenceClass
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Averages

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard ShiftOrder
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ Θ Γ' Δ' : Type}

def LeShift [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (NameSampleSpace → Γ) → W.M.F) (Z : NameSampleSpace → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, Unif E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def LeUpToDist [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (NameSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', Unif (pair E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def ShiftLe [Fintype Γ] [AddCommGroup Γ] (x y : (NameSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', Unif (pair E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure IsNormalPoint [Fintype Γ] (x : (NameSampleSpace → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  inN : ∀ E, Unif E → InInvariantPolarCone (x E)

variable [W.IsDense]
private theorem inner_box_eq_of_indep₃ {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x)
    (hy : Fix Z' y) (hu : Fix Z' u) : ip (x ⊞₂ y) u = ip y u := by
  have zero : InInvariantPolarCone (0 : W.M.F) := fun p _ => (coneInner_zero_left p).le
  simpa using (N_prod_var h hN zero ((box_zero x).symm ▸ hN) hx (cone_fix Z).1.zero hy hu).2.1

private theorem dist_fix_ge {I I' : Finset Name} (hd : Disjoint I I') {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ}
    (hZ : DependsOn Z (I : Set Name)) (hZ' : DependsOn Z' (I' : Set Name)) {x y u : W.M.F} (hx : LivesOn I x)
    (hy : LivesOn I' y) (hN : InInvariantPolarCone x) (hu : Fix (pair Z Z') u) :
    dist x (prZ Z x) - nrm (pr0 y) ≤ dist (x ⊞₂ y) u := by
  have cc := (cone_fix (X := W.M.F) Z).1.cconv (cone_fix Z).2
  have lip := (proj_lip ((cone_livesOn (X := W.M.F) I).1.cconv (cone_livesOn I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (projLivesOn I _) (projLivesOn I _) ≤ _ at lip
  rw [projLivesOn_box hd hN hx hy, projLivesOn_eq_proj hd hZ hZ' hu, NNReal.coe_one, one_mul] at lip
  have near : dist x (prZ Z x) ≤ dist x (prZ Z u) := dist_proj_le cc x (proj_mem cc u)
  have tri := dist_triangle x (x ⊞₂ pr0 y) (prZ Z u)
  rw [dist_box_self] at tri
  linarith

theorem dist_proj_pair_box_sq_le {I I' : Finset Name} (hd : Disjoint I I') {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (hZ : DependsOn Z (I : Set Name))
    (hZ' : DependsOn Z' (I' : Set Name)) {x y : W.M.F} (hx : LivesOn I x) (hy : LivesOn I' y) (hN : InInvariantPolarCone x)
    (hN₀ : InInvariantPolarCone (prZ Z x)) : dist (prZ (pair Z Z') (x ⊞₂ y)) (prZ Z x ⊞₂ prZ Z' y) ^ 2 ≤
      2 * dist x (prZ Z x) * nrm (pr0 (prZ Z' y)) := by
  obtain ⟨cone, closed⟩ := cone_fix (X := W.M.F) (pair Z Z')
  obtain ⟨fx, sx, -⟩ := proj_cone (cone_fix Z).1 (cone_fix Z).2 x
  obtain ⟨fy, sy, -⟩ := proj_cone (cone_fix Z').1 (cone_fix Z').2 y
  have px := nrm_sq_proj (cone_fix Z).1 (cone_fix Z).2 x
  change Fix Z (prZ Z x) at fx
  change Fix Z' (prZ Z' y) at fy
  change ip x (prZ Z x) = nrm (prZ Z x) ^ 2 at sx
  change ip y (prZ Z' y) = nrm (prZ Z' y) ^ 2 at sy
  change _ = nrm (prZ Z x) ^ 2 + dist x (prZ Z x) ^ 2 at px
  generalize hx₀ : prZ Z x = x₀ at *
  generalize hy₀ : prZ Z' y = y₀ at *
  have on_x := fx.livesOn hZ
  have on_y := fy.livesOn hZ'
  have step₁ : nrm (prZ (pair Z Z') (x ⊞₂ y)) ≤ nrm (prZ (pair Z Z') (x ⊞₂ y₀)) :=
    nrm_proj_le cone closed fun u hu => hy₀ ▸ inner_box_le_inner_box_prZ hd hZ' hN hx hy fun g J hg r hJ =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.varMove_eq_of_disjoint r hJ hZ) ω) (congrFun hg ω))
  have far := dist_fix_ge hd hZ hZ' hx on_y hN (proj_mem (cone.cconv closed) (x ⊞₂ y₀))
  have py := nrm_sq_proj cone closed (x ⊞₂ y₀)
  rw [hx₀] at far
  rw [nrm_box_sq, inner_eq_zero_of_inN_of_livesOn hd hN hx on_y] at py
  have step₂ : nrm (prZ (pair Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      nrm x₀ ^ 2 + nrm y₀ ^ 2 + 2 * dist x x₀ * nrm (pr0 y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := nrm_nonneg (pr0 y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | Fix (pair Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [prZ]
    rcases le_total (dist x x₀) (nrm (pr0 y₀)) with h | h <;> nlinarith
  have step₃ : nrm x₀ ^ 2 + nrm y₀ ^ 2 ≤ ip (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := coneInner_box_superadditive (x ⊞₂ y) x₀ y₀
    have h₂ := coneInner_box_superadditive x₀ x y
    have h₃ := coneInner_box_superadditive y₀ x y
    rw [inner_eq_zero_of_inN_of_livesOn hd hN₀ on_x hy, coneInner_comm x₀, coneInner_comm x₀] at h₂
    rw [coneInner_comm y₀, coneInner_comm y₀, coneInner_comm y₀, inner_eq_zero_of_inN_of_livesOn hd hN hx on_y] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | Fix (pair Z Z') v} :=
    cone.box _ (fx.mono (funOf_fst Z Z')) _ (fy.mono (funOf_snd Z Z'))
  have near := (proj_cone cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [nrm_box_sq, inner_eq_zero_of_inN_of_livesOn hd hN₀ on_x on_y, dist_comm] at near
  have sq := pow_le_pow_left₀ (nrm_nonneg _) step₁ 2
  rw [prZ] at sq ⊢
  linarith
theorem dist_proj_pair_box_sq_le_of_variables {Z₁ : NameSampleSpace → Γ'} {Z₂ : NameSampleSpace → Δ'} (h : Indep Z₁ Z₂) {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (hZ : FunOf Z Z₁)
    (hZ' : FunOf Z' Z₂) {x y : W.M.F} (hx : Fix Z₁ x) (hy : Fix Z₂ y) (hN : InInvariantPolarCone x) (hN₀ : InInvariantPolarCone (prZ Z x)) :
    dist (prZ (pair Z Z') (x ⊞₂ y)) (prZ Z x ⊞₂ prZ Z' y) ^ 2 ≤
      2 * dist x (prZ Z x) * nrm (pr0 (prZ Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := exists_conj_dependsOn_disjoint_pair h
  have := dist_proj_pair_box_sq_le hd (dependsOn_of_funOf h₁ (funOf_vmv_of_funOf hZ g)) (dependsOn_of_funOf h₂ (funOf_vmv_of_funOf hZ' g))
    ((hx.smul g).livesOn h₁) ((hy.smul g).livesOn h₂) (hN.g g) (renaming_smul_proj g Z x ▸ hN₀.g g)
  rwa [← g_box, ← renaming_smul_proj, ← renaming_smul_proj, ← g_box, (projInvariant_smul g _).1, _root_.dist_smul g,
    show pair (variableMap₂ g Z) (variableMap₂ g Z') = variableMap₂ g (pair Z Z') from rfl, ← renaming_smul_proj, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem proj_self_of_fix {Z : NameSampleSpace → Γ} {x : W.M.F} (h : Fix Z x) : prZ Z x = x :=
  proj_eq_self ((cone_fix Z).1.cconv (cone_fix Z).2) h
theorem proj_pair_box_left {Z₁ : NameSampleSpace → Γ} {Z₃ : NameSampleSpace → Θ} {Z : NameSampleSpace → Γ'} (h : Indep Z₁ Z₃) (hZ : FunOf Z Z₃) {x₁ u : W.M.F}
    (n₁ : InInvariantPolarCone x₁) (f₁ : Fix Z₁ x₁) (hu : Fix Z₃ u) : prZ (pair Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ prZ Z u := by
  have := dist_proj_pair_box_sq_le_of_variables h (funOf_refl Z₁) hZ f₁ hu n₁ ((proj_self_of_fix f₁).symm ▸ n₁)
  rw [proj_self_of_fix f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem proj_box_eq_of_indep {Z₂ : NameSampleSpace → Δ} {Z₃ : NameSampleSpace → Θ} {Z : NameSampleSpace → Γ'} (h : Indep Z₂ Z₃) (hZ : FunOf Z Z₃) {x₂ u : W.M.F}
    (n₂ : InInvariantPolarCone x₂) (f₂ : Fix Z₂ x₂) (hu : Fix Z₃ u) : prZ Z (x₂ ⊞₂ u) = prZ Z u :=
  proj_congr (cone_fix Z).1 (cone_fix Z).2 fun _ hv => inner_box_eq_of_indep₃ h n₂ f₂ hu (Fix.mono hv hZ)
theorem proj_pair_box_box {Z₁ : NameSampleSpace → Γ} {Z₂ : NameSampleSpace → Δ} {Z₃ : NameSampleSpace → Θ} {Z : NameSampleSpace → Γ'} (h₁ : Indep Z₁ (pair Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (hZ : FunOf Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : InInvariantPolarCone x₁) (f₁ : Fix Z₁ x₁) (n₂ : InInvariantPolarCone x₂) (f₂ : Fix Z₂ x₂)
    (hu : Fix Z₃ u) : prZ (pair Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ prZ Z u := by
  rw [proj_pair_box_left h₁ (fun _ _ e => hZ _ _ (congrArg Prod.snd e)) n₁ f₁
    ((cone_fix _).1.box _ (f₂.mono (funOf_fst Z₂ Z₃)) _ (hu.mono (funOf_snd Z₂ Z₃))), proj_box_eq_of_indep h₂ hZ n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem le_iff {x y : (NameSampleSpace → Γ) → W.M.F} : ShiftLe x y ↔ LeUpToDist 0 x y := by simp only [ShiftLe, LeUpToDist, dist_le_zero]
omit [W.IsDense] in
theorem leUpToDist_iff_leShift {δ : ℝ} {x y : (NameSampleSpace → Γ) → W.M.F} : LeUpToDist δ x y ↔ ∀ E', Unif E' → LeShift δ x E' id (y E') :=
  ⟨fun h E' hE' E hE hi => h E E' (unif_pair_iff.2 ⟨hE, hE', hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := unif_pair_iff.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem leShift_of_one {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : NameSampleSpace → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : Fix Z y) {E : NameSampleSpace → Γ} (hE : Unif E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : LeShift δ x Z f y := by
  intro E' hE' hi'
  obtain ⟨g, rfl, keep⟩ := ShiftOrder.exists_conj hE hE' hi hi'
  rw [← _root_.dist_smul g, g_box, g_box, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have moved : variableMap₂ g (fun ω => E ω + f (Z ω)) = fun ω => variableMap₂ g E ω + f (variableMap₂ g Z ω) := rfl
  rwa [moved, keep] at h
omit [W.IsDense] in
theorem ShiftLe.smul {x y : (NameSampleSpace → Γ) → W.M.F} (h : ShiftLe x y) (c : ℝ≥0) : ShiftLe (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← smul_box, ← smul_box, h E E' hE]
omit [W.IsDense] in
theorem varFiltration_le_self : ShiftLe (FZ W : (NameSampleSpace → Γ) → W.M.F) (FZ W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := unif_pair_iff.1 hE
  rw [← (varFiltration_pair ind).1, ← (varFiltration_pair (shift u ind fun c => c).2).1]
  exact varFiltration_congr (funOf_comp (fun p : Γ × Γ => (p.1 + p.2, p.2)) (pair E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem isNormalPoint_FZ : IsNormalPoint (FZ W : (NameSampleSpace → Γ) → W.M.F) := ⟨equivariant_varFiltration, fun _ hE => inInvariantPolarCone_variableFiltration hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem ShiftLe.nsmul {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : ShiftLe x y) (m : ℕ) {E E' : NameSampleSpace → Γ}
    (hE : Unif (pair E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := unif_pair_iff.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, ind'⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (unif_pair_iff.2 ⟨v, u', ind'⟩)).trans ih
theorem LeShift.box {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) {Z : NameSampleSpace → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : Fix Z y) (hy' : Fix Z y') (h : LeShift δ x Z f y) : LeShift δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(N_cancel_var hi (hx.inN E hE) (hx.eqv.fix hE) hy hy').2,
    (N_cancel_var ind (hx.inN _ v) (hx.eqv.fix v) hy hy').2]
  exact (dist_box _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem ShiftLe.mono_F {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ ϱ' : ℝ≥0} (h : ShiftLe x fun E => ϱ • FZ W E) (hϱ : ϱ ≤ ϱ') :
    ShiftLe x fun E => ϱ' • FZ W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le hϱ
  rw [← box_smul_smul, ← box_smul_smul, h E E' hE]
theorem inner_nonneg_of_le_self {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (hf : ShiftLe x x) {E : NameSampleSpace → Γ} (hE : Unif E) {u : W.M.F}
    (hu : InPlus u) : 0 ≤ ip (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := exists_indep Γ (hE.1.pair (uniform_coordinateRestriction I).1)
  obtain ⟨v, ind'⟩ := shift hD ind Prod.fst
  have fu := hI.mono (funOf_snd E (CoordinateRestriction₂ I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (unif_pair_iff.2 ⟨hE, hD, (indep_fst ind).symm⟩)
  have low := coneInner_box_superadditive u (x fun ω => D ω + E ω) (x D)
  rw [coneInner_comm u, coneInner_comm u, coneInner_comm u, N_var ind' (hx.inN _ v) (hx.eqv.fix v) fu,
    N_var ind (hx.inN _ hD) (hx.eqv.fix hD) fu, sum, flat, box_comm,
    inner_box_eq_of_indep₃ ind (hx.inN _ hD) (hx.eqv.fix hD) ((hx.eqv.fix hE).mono (funOf_fst E _)) fu] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem fix_smul_varFiltration {Z : NameSampleSpace → Δ} (hZ : Loc Z) (ϱ : ℝ≥0) : Fix Z (ϱ • FZ W Z) :=
  (cone_fix Z).1.smul ϱ _ (fix_varFiltration hZ)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem box_varFiltration_pair {D : NameSampleSpace → Γ} {T : NameSampleSpace → Θ} {Z : NameSampleSpace → Δ} (h : Indep D T) (hZ : FunOf Z T) {a : W.M.F}
    (ha : Fix T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • FZ W (pair D Z) = (a ⊞₂ ϱ • FZ W D) ⊞₂ ϱ • FZ W Z ∧
      a ⊞₂ ϱ • FZ W (pair D Z) = ϱ • FZ W D ⊞₂ (a ⊞₂ ϱ • FZ W Z) := by
  have n := (inInvariantPolarCone_variableFiltration (W := W) h.1).smul ϱ
  have fz := (fix_smul_varFiltration (W := W) (h.2.1.funOf hZ) ϱ).mono hZ
  have e₁ := (N_cancel_var h n (fix_smul_varFiltration h.1 ϱ) ha fz).2
  have e₂ := (N_cancel_var h n (fix_smul_varFiltration h.1 ϱ) fz ha).2
  rw [← smul_box, ← (varFiltration_pair (h.mono (funOf_refl D) hZ)).1, box_comm _ a, box_comm _ a] at e₂
  exact ⟨by rw [← e₂, e₁, box_comm _ a], e₂.symm⟩
private theorem dist_shift_pair {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : LeUpToDist δ x fun E => ϱ • FZ W E) {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (t : Free A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • FZ W (pair D Z)) (x A ⊞₂ ϱ • FZ W (pair D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(box_varFiltration_pair t.indep_pair_shear (funOf_snd _ Z) ((hx.fix t.unifA).mono (funOf_fst _ Z)) ϱ).1,
    (box_varFiltration_pair t'.indep_pair_shear (funOf_snd _ Z) ((hx.fix t'.unifA).mono (funOf_fst _ Z)) ϱ).1]
  exact (dist_box _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.unif)
theorem leShift_of_leUpToDist {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : LeUpToDist δ x fun E => ϱ • FZ W E)
    {Z : NameSampleSpace → Δ} (hZ : Loc Z) (κ : Δ → Γ) : LeShift (2 * δ) x Z κ (ϱ • FZ W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := exists_free hE hi
  have move₁ := dist_shift_pair hx h t
  have move₂ := dist_shift_pair hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have same : FZ W (pair (fun ω => D ω + -κ (Z ω)) Z) = FZ W (pair D Z) :=
    varFiltration_congr (funOf_comp (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (pair D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [same, sum] at move₂
  have f₁ : Fix (pair E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.fix (shift hE hi κ).1).mono (funOf_comp (fun p : Γ × Δ => p.1 + κ p.2) (pair E Z))
  have f₂ : Fix (pair E Z) (x E) := (hx.fix hE).mono (funOf_fst E Z)
  have fz := (fix_smul_varFiltration (W := W) hZ ϱ).mono (funOf_snd E Z)
  rw [← (N_cancel_var t.indep_pair_shear ((inInvariantPolarCone_variableFiltration t.unifD.1).smul ϱ) (fix_smul_varFiltration t.unifD.1 ϱ)
      ((cone_fix _).1.box _ f₁ _ fz) ((cone_fix _).1.box _ f₂ _ fz)).1,
    ← (box_varFiltration_pair t.indep_pair_shear (funOf_snd E Z) f₁ ϱ).2, ← (box_varFiltration_pair t.indep_pair_shear (funOf_snd E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem shift_box_eq {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : ShiftLe x fun E => ϱ • FZ W E) {E : NameSampleSpace → Γ}
    {Z : NameSampleSpace → Δ} (hE : Unif E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • FZ W Z = x E ⊞₂ ϱ • FZ W Z :=
  dist_le_zero.1 ((leShift_of_leUpToDist hx (le_iff.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem boxplus_assoc_of_free {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ}
    {z : W.M.F} (hz : Fix Z z) (t : Free A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.fix t.unifA).mono (funOf_fst A Z)
  have fz := hz.mono (funOf_snd A Z)
  have n := hy.inN D t.unifD
  have fy := hy.eqv.fix t.unifD
  exact ⟨by rw [(N_cancel_var t.indep_pair_shear n fy fx fz).2, box_comm (y D)],
    by rw [box_comm (x A), (N_cancel_var t.indep_pair_shear n fy fz fx).2]⟩
set_option linter.unusedVariables false in
theorem Tr {x y : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) (h : ShiftLe x y) {Z : NameSampleSpace → Δ} (hZ : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : Fix Z z) (h' : LeShift 0 y Z f z) : LeShift 0 x Z f z := by
  have move₁ : ∀ {A D : NameSampleSpace → Γ}, Free A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(boxplus_assoc_of_free hx hy hz t).1, (boxplus_assoc_of_free hx hy hz (t.left Prod.fst)).1, h _ _ t.unif]
  have move₂ : ∀ {A D : NameSampleSpace → Γ}, Free A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(boxplus_assoc_of_free hx hy hz t).2, (boxplus_assoc_of_free hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.unifD t.indD)]
  intro E hE hi
  obtain ⟨D, t⟩ := exists_free hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← move₁ (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      move₁ (t.right f), move₂ t]
  have f₁ : Fix (pair E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.fix (shift hE hi f).1).mono (funOf_comp (fun p : Γ × Δ => p.1 + f p.2) (pair E Z))
  have fz := hz.mono (funOf_snd E Z)
  rw [← (N_cancel_var t.indep_pair_shear (hy.inN D t.unifD) (hy.eqv.fix t.unifD) ((cone_fix _).1.box _ f₁ _ fz)
    ((cone_fix _).1.box _ ((hx.fix hE).mono (funOf_fst E Z)) _ fz)).1, comm, dist_self]
theorem ShiftLe.trans {x y z : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y) (hz : Eqv z) (h : ShiftLe x y) (h' : ShiftLe y z) :
    ShiftLe x z := le_iff.2 (leUpToDist_iff_leShift.2 fun E hE => Tr hx hy h hE.1 (hz.fix hE) (leUpToDist_iff_leShift.1 (le_iff.1 h') E hE))

omit [W.IsDense] in
private theorem dist_varFiltration_add_le {D V : NameSampleSpace → Γ} (hD : Unif D) (hV : Loc V) (hD' : Unif fun ω => D ω + V ω) :
    dist (FZ W fun ω => D ω + V ω) (FZ W D) ≤ 2 * √(H V) := by
  have joint : H (pair (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (H_mono (hD.1.pair hV) (funOf_comp (fun p : Γ × Γ => (p.1 + p.2, p.1)) (pair D V))).trans (H_pair_le hD.1 hV)
  have same : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (pair (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_varFiltration_le (W := W) hD'.1 hD.1
  rw [same] at this
  linarith
theorem Mod {δ : ℝ} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : LeUpToDist δ x fun E => ϱ • FZ W E)
    {E₁ E₂ : NameSampleSpace → Γ} (h₁ : Unif E₁) (h₂ : Unif E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := exists_indep Γ (h₁.1.pair h₂.1)
  obtain ⟨hD', ind'⟩ := shift hD ind fun p => p.1 - p.2
  have near := dist_varFiltration_add_le (W := W) hD ((h₁.1.pair h₂.1).comp fun p => p.1 - p.2) hD'
  have move₁ := h E₁ D (unif_pair_iff.2 ⟨h₁, hD, (indep_fst ind).symm⟩)
  have move₂ := h E₂ _ (unif_pair_iff.2 ⟨h₂, hD', (indep_snd ind').symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • FZ W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • FZ W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (dist_box _ _ _ _).trans (by
      rw [dist_self, zero_add, HCone.dist_smul]
      exact mul_le_mul_of_nonneg_left near ϱ.2)
  have cancel := (N_cancel_var ind ((inInvariantPolarCone_variableFiltration (W := W) hD.1).smul ϱ) (fix_smul_varFiltration hD.1 ϱ)
    ((hx.fix h₁).mono (funOf_fst E₁ E₂)) ((hx.fix h₂).mono (funOf_snd E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, box_comm _ (x E₁), box_comm _ (x E₂)]
  have tri₁ := dist_triangle_left (x E₁ ⊞₂ ϱ • FZ W D) (x E₂ ⊞₂ ϱ • FZ W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • FZ W D)
  have tri₂ := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • FZ W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • FZ W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • FZ W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • FZ W D)
  have swap₁ := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem norm_sq_sub_le_inner {δ : ℝ} {q : (NameSampleSpace → Γ) → W.M.F} (hq : IsNormalPoint q) {ϱ : ℝ≥0} (h : ShiftLe q fun E => ϱ • FZ W E) {Z : NameSampleSpace → Δ}
    (hZ : Loc Z) {f : Δ → Γ} (hf : Unif (f ∘ Z)) {y : W.M.F} (hy : Fix Z y) (h' : LeShift δ q Z f y) :
    nrm (q (f ∘ Z)) ^ 2 - δ * nrm (q (f ∘ Z)) ≤ ip (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := exists_indep Γ hZ
  obtain ⟨hS, ind'⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.exists_blk ind
  have fq : Fix Z (q (f ∘ Z)) := (hq.eqv.fix hf).mono (funOf_comp f Z)
  have flat := h (f ∘ Z) E (unif_pair_iff.2 ⟨hf, hE, (ind.mono (funOf_refl E) (funOf_comp f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : nrm s = nrm (q (f ∘ Z)) := hs ▸ nrm_eqv hq.eqv hS hf
  have low := coneInner_box_superadditive s s y
  have orth : ip s y = 0 := hs ▸ N_var ind' (hq.inN _ hS) (hq.eqv.fix hS) hy
  have lip := (product_sub_product_le s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (nrm_nonneg s))
  rw [coneInner_self, orth, norm] at low
  rw [norm] at lip
  have up := coneInner_box_superadditive (q E ⊞₂ y) s (ϱ • FZ W E)
  have off : ∀ v : W.M.F, Fix Z v → Par (B.top W) (B.neg W) v := fun v hv =>
    (B.opp.keeps_iff v).1 (Blk.keeps_off (hv.off hB'))
  have kept : Par (B.top W) (B.neg W) (q E ⊞₂ y) :=
    Par.box B.opp ((B.opp.keeps_iff _).1 (Blk.keeps_on ((hq.eqv.fix hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, Par.inner_box_of_parallel (opp_smul B.opp ϱ) ((off _ fq).smul_left ϱ) (kept.smul_left ϱ),
    inner_box_eq_of_indep₃ ind (hq.inN E hE) (hq.eqv.fix hE) hy fq, coneInner_comm _ s, coneInner_comm y] at up
  linarith
theorem norm_le_of_leUpToDist {δ : ℝ} {y q : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (hq : IsNormalPoint q) (h : LeUpToDist δ y q) {E : NameSampleSpace → Γ} (hE : Unif E) :
    nrm (y E) ≤ nrm (q E) + nrm (pr0 (y E)) + δ := by
  obtain ⟨E', hE', ind⟩ := exists_indep Γ hE.1
  obtain ⟨hS, indS⟩ := shift hE ind.symm fun c => c
  have indS' : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift hE' ind fun c => c).2.symm
  have n := hq.inN E' hE'
  have fq := hq.eqv.fix hE'
  have com : ∀ v : W.M.F, Fix (fun ω => E ω + E' ω) v → IsRenamingInvariant (prZ E v) := fun v hv => by
    rw [proj_eq_projInvariant_of_indep indS' hv]
    exact fun g => (projInvariant_smul g v).2
  have key := two isCone_isRenamingInvariant.1 isCone_isRenamingInvariant.2 (cone_fix E).1 (cone_fix E).2 (cone_fix fun ω => E ω + E' ω).1
    (cone_fix _).2 com (q E' ⊞₂ y E)
  change nrm (prZ E _) ^ 2 + nrm (prZ _ _) ^ 2 ≤ _ + nrm (pr0 _) ^ 2 at key
  rw [proj_box_eq_of_indep ind (funOf_refl E) n fq (hy.fix hE), proj_self_of_fix (hy.fix hE), (N_box_var ind n fq (hy.fix hE)).1,
    nrm_box_sq, N_var ind n fq (hy.fix hE), nrm_eqv hq.eqv hE' hE] at key
  have lip := (proj_lip ((cone_fix (X := W.M.F) fun ω => E ω + E' ω).1.cconv (cone_fix _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (prZ _ _) (prZ _ _) ≤ _ at lip
  have near := h E E' (unif_pair_iff.2 ⟨hE, hE', ind.symm⟩)
  rw [box_comm _ (q E'), box_comm _ (q E')] at near
  rw [proj_box_eq_of_indep indS.symm (funOf_refl _) n fq (hy.fix hS), proj_self_of_fix (hy.fix hS), NNReal.coe_one, one_mul] at lip
  have tri := dist_triangle (y fun ω => E ω + E' ω) (prZ (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have same := nrm_eqv hy hS hE
  have short : nrm (prZ (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ nrm (q E) + nrm (pr0 (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (nrm_nonneg (q E)) (nrm_nonneg (pr0 (y E)))])
      (add_nonneg (nrm_nonneg _) (nrm_nonneg _)) |>.2
  change nrm _ ≤ _ + nrm _ at tri
  linarith

end AbcFoundations.JetTheory
