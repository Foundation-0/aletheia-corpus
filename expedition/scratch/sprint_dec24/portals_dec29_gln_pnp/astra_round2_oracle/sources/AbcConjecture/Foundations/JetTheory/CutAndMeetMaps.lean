module

public import AbcConjecture.Foundations.JetTheory.Order
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables
import AbcConjecture.Foundations.JetTheory.CutMap.IndexSets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] (W : LeveledPartitionPartyModel K) {Γ Δ Θ : Type}

open Classical in
def cut (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : InPlus u then prZ (CoordinateRestriction₂ h.choose) (u ⊞₂ θ • negCoordinateFiltration W h.choose) else u
open Classical in
def meet [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (NameSampleSpace → Γ) → W.M.F) (E : NameSampleSpace → Γ) : W.M.F :=
  if h : ∃ E' : NameSampleSpace → Γ, Unif (pair E E') then prZ E (y h.choose ⊞₂ l • FZ W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem cut_on {I : Finset Name} {u : W.M.F} (hu : InPlus u) (hI : LivesOn I u) (θ : ℝ≥0) :
    cut W θ u = prZ (CoordinateRestriction₂ I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  rw [cut, dite_eq_left hu]
  exact CutMap.cut_eq_of_livesOn (hu.choose_spec.livesOn (CutMap.dependsOn_coordinateRestriction₂ _)) hI θ
omit [W.IsDense] in
private theorem InPlus.g {u : W.M.F} (hu : InPlus u) (g : Ren) : InPlus (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).inPlus ((uniform_coordinateRestriction I).1.variableMap₅ g)
omit [W.IsDense] in
private theorem funOf_of_ker {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    FunOf Z Z' ∧ FunOf Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem g_cut (g : Ren) {u : W.M.F} (hu : InPlus u) (θ : ℝ≥0) : g • cut W θ u = cut W θ (g • u) := by
  obtain ⟨J, hJ⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := hJ.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.livesOn (CutMap.dependsOn_coordinateRestriction₂ I)).mono (Finset.subset_union_left (s₂ := J))
  have same := funOf_of_ker ((ker_varMove g (CoordinateRestriction₂ (I ∪ J))).trans (hg.move_fine.1.trans (ker_coordinateRestriction _).symm))
  rw [cut_on hu on, cut_on (hu.g g) (on.renaming hg), renaming_smul_proj, g_box, smul_comm, CutMap.smul_negRestriction hg,
    proj_congr_of_funOf same.1 same.2]
theorem cut_eq {B : Blk} {T : NameSampleSpace → Γ} (hB : B.GeneratesBlock T) {u : W.M.F} (hu : Fix T u) (θ : ℝ≥0) :
    cut W θ u = prZ T (u ⊞₂ θ • B.neg W) := by
  have plus := (hu.inPlus hB.loc).g B.g⁻¹
  have same := funOf_of_ker ((ker_varMove B.g (CoordinateRestriction₂ B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (cut W θ u), g_cut _ (hu.inPlus hB.loc), cut_on plus (hu.on hB.ge), renaming_smul_proj, g_box,
    smul_inv_smul, smul_comm, proj_congr_of_funOf same.1 same.2, Blk.neg]
theorem cut_lip {u u' : W.M.F} (hu : InPlus u) (hu' : InPlus u') (θ : ℝ≥0) :
    dist (cut W θ u) (cut W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, hJ⟩ := id hu'
  rw [cut_on hu ((hI.livesOn (CutMap.dependsOn_coordinateRestriction₂ I)).mono (Finset.subset_union_left (s₂ := J))),
    cut_on hu' ((hJ.livesOn (CutMap.dependsOn_coordinateRestriction₂ J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((proj_lip ((cone_fix _).1.cconv (cone_fix _).2)).dist_le_mul _ _).trans ?_
  simpa using dist_box u (θ • negCoordinateFiltration W (I ∪ J)) u' (θ • negCoordinateFiltration W (I ∪ J))
theorem cut_fix {Z : NameSampleSpace → Γ} (hZ : Loc Z) {u : W.M.F} (hu : Fix Z u) (θ : ℝ≥0) : Fix Z (cut W θ u) :=
  fun g hg => by rw [g_cut g (hu.inPlus hZ), hu g hg]

private theorem cut_box_blk {B : Blk} {T₁ : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hB : B.GeneratesBlock T₁) (hZ : B.VarOff Z) {u₁ u₂ : W.M.F}
    (h₁ : Fix T₁ u₁) (h₂ : Fix Z u₂) (θ : ℝ≥0) (n₁ : InInvariantPolarCone u₁) (n₁' : InInvariantPolarCone (cut W θ u₁)) :
    dist (cut W θ (u₁ ⊞₂ u₂)) (cut W θ u₁ ⊞₂ cut W θ u₂) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.neg W) (cut W θ u₁) * nrm (pr0 (cut W θ u₂)) := by
  obtain ⟨A, hA⟩ := (hZ.1.variableMap₅ B.g⁻¹).exists_on
  have cov : off B.I ≤ Setoid.ker (variableMap₂ B.g⁻¹ Z) := by
    rw [← Var.move_le_move B.g.1, ker_varMove, ← Var.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact hZ.2
  have on₁ : LivesOn B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have on₂ : LivesOn (A \ B.I) (B.g⁻¹ • u₂) :=
    (h₂.smul B.g⁻¹).livesOn (dependsOn_iff_on.2 ((fine_sdiff A B.I).le.trans (sup_le hA cov)))
  have p₁ := h₁.inPlus hB.loc
  have p₂ := h₂.inPlus hZ.1
  have p : InPlus (u₁ ⊞₂ u₂) := Fix.inPlus ((cone_fix _).1.box _ (h₁.mono (ShiftOrder.funOf_fst T₁ Z)) _
    (h₂.mono (ShiftOrder.funOf_snd T₁ Z))) (hB.loc.pair hZ.1)
  have on : LivesOn (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • u₂) := (cone_livesOn _).1.box
    _ (on₁.mono Finset.subset_union_left) _ (on₂.mono Finset.subset_union_right)
  have key := CutMap.cut_box_near_of_disjoint Finset.disjoint_sdiff on₁ on₂ θ (n₁.g _)
    (by rw [← cut_on (p₁.g _) on₁, ← g_cut _ p₁]; exact n₁'.g _)
  have neg : θ • negCoordinateFiltration W B.I = B.g⁻¹ • θ • B.neg W := by rw [smul_comm, Blk.neg, inv_smul_smul]
  rwa [← cut_on (g_box B.g⁻¹ u₁ u₂ ▸ p.g B.g⁻¹) on, ← cut_on (p₁.g _) on₁, ← cut_on (p₂.g _) on₂, ← g_box,
    ← g_cut _ p, ← g_cut _ p₁, ← g_cut _ p₂, neg, ← g_box, ← g_box, _root_.dist_smul, _root_.dist_smul,
    (projInvariant_smul _ _).1] at key
theorem cut_box [Fintype Γ] {T₁ : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hT : Unif T₁) (h : Indep T₁ Z) {u₁ u₂ : W.M.F}
    (h₁ : Fix T₁ u₁) (h₂ : Fix Z u₂) (θ : ℝ≥0) (n₁ : InInvariantPolarCone u₁) (n₁' : InInvariantPolarCone (cut W θ u₁)) :
    dist (cut W θ (u₁ ⊞₂ u₂)) (cut W θ u₁ ⊞₂ cut W θ u₂) ^ 2 ≤
      2 * (nrm u₁ + θ * √(H T₁)) * nrm (pr0 (cut W θ u₂)) := by
  obtain ⟨B, hB, hZ⟩ := hT.exists_blk h
  refine (cut_box_blk hB hZ h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (nrm_nonneg _))
  have neg : nrm (B.neg W) = √(H T₁) := by
    rw [(opp_nrm B.opp).1, hB.top, ← norm_sq_varFiltration (W := W) hT.1, Real.sqrt_sq (nrm_nonneg _)]
  have tri := dist_triangle_left (u₁ ⊞₂ θ • B.neg W) 0 u₁
  rw [dist_box_self, nrm_smul, neg, add_comm] at tri
  rw [cut_eq hB h₁]
  exact (dist_proj_le ((cone_fix T₁).1.cconv (cone_fix T₁).2) _ (cone_fix T₁).1.zero).trans tri
theorem cut_F [Fintype Γ] {T₁ : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hT : Unif T₁) (h : Indep T₁ Z) {u₂ : W.M.F} (h₂ : Fix Z u₂)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : cut W θ (ϱ • FZ W T₁ ⊞₂ u₂) = (ϱ - θ) • FZ W T₁ ⊞₂ cut W θ u₂ := by
  obtain ⟨B, hB, hZ⟩ := hT.exists_blk h
  have fix : ∀ c : ℝ≥0, Fix T₁ (c • FZ W T₁) := fun c => (cone_fix T₁).1.smul c _ (fix_varFiltration hT.1)
  have level : ϱ • FZ W T₁ ⊞₂ θ • B.neg W = (ϱ - θ) • FZ W T₁ := by
    have := ((par_zero _ _).box_smul (B.opp (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, zero_box, zero_box, hB.top] at this
  have cutF : cut W θ (ϱ • FZ W T₁) = (ϱ - θ) • FZ W T₁ := by
    rw [cut_eq hB (fix ϱ), level]
    exact proj_eq_self ((cone_fix T₁).1.cconv (cone_fix T₁).2) (fix _)
  have key := cut_box_blk hB hZ (fix ϱ) h₂ θ ((inInvariantPolarCone_variableFiltration hT.1).smul ϱ) (cutF ▸ (inInvariantPolarCone_variableFiltration hT.1).smul _)
  rw [level, cutF, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem g_meet {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : NameSampleSpace → Γ} (h : Unif (pair E E'))
    (g : Ren) : g • prZ E (y E' ⊞₂ l • FZ W fun ω => E ω + E' ω) =
      prZ (variableMap₂ g E) (y (variableMap₂ g E') ⊞₂ l • FZ W fun ω => variableMap₂ g E ω + variableMap₂ g E' ω) := by
  rw [renaming_smul_proj, g_box, hy g E' (unif_pair_iff.1 h).2.1, smul_comm,
    smul_varFiltration g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem meet_eq {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : NameSampleSpace → Γ} (h : Unif (pair E E')) :
    meet W l y E = prZ E (y E' ⊞₂ l • FZ W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : NameSampleSpace → Γ, Unif (pair E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := unif_pair_iff.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := unif_pair_iff.1 h
  obtain ⟨g, move, keep⟩ := ShiftOrder.exists_conj u₀ u i₀.symm i.symm
  have := g_meet hy l ex.choose_spec g
  rw [move, keep] at this
  rw [meet, dite_eq_left ex, ← this]
  exact ((proj_cone (cone_fix E).1 (cone_fix E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem meet_eqv {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (meet W l y) := fun g E hE => by
  obtain ⟨E', hE', ind⟩ := exists_indep Γ hE.1
  have h := unif_pair_iff.2 ⟨hE, hE', ind.symm⟩
  rw [meet_eq hy l h, g_meet hy l h, meet_eq hy l (E := variableMap₂ g E) (E' := variableMap₂ g E') (h.variableMap₃ g)]

private theorem box_meet {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : NameSampleSpace → Γ} (t : ShiftOrder.Free A D E')
    (hE' : Unif E') : l • FZ W D ⊞₂ meet W l y A =
      prZ (pair D A) (y E' ⊞₂ l • FZ W (pair D fun ω => A ω + E' ω)) := by
  have sum : FunOf (fun ω => A ω + E' ω) (pair A E') := ShiftOrder.funOf_comp (fun p : Γ × Γ => p.1 + p.2) (pair A E')
  have n := (inInvariantPolarCone_variableFiltration (W := W) t.unifD.1).smul l
  have fD : Fix D (l • FZ W D) := (cone_fix D).1.smul l _ (fix_varFiltration t.unifD.1)
  have fy : Fix (pair A E') (y E') := (hy.fix hE').mono (ShiftOrder.funOf_snd A E')
  have fF : Fix (pair A E') (l • FZ W fun ω => A ω + E' ω) :=
    (cone_fix _).1.smul l _ ((fix_varFiltration (t.indep_pair_shear.2.1.funOf sum)).mono sum)
  rw [meet_eq hy l (unif_pair_iff.2 ⟨t.unifA, hE', t.indep_fst_third⟩),
    ← proj_pair_box_left t.indep_pair_shear (ShiftOrder.funOf_fst A E') n fD ((cone_fix _).1.box _ fy _ fF), box_comm (y E'),
    (N_cancel_var t.indep_pair_shear n fD fF fy).2, ← smul_box, ← (varFiltration_pair (t.indep_pair_shear.mono (ShiftOrder.funOf_refl D) sum)).1, box_comm]
theorem meet_le {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : ShiftLe (meet W l y) fun E => l • FZ W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := unif_pair_iff.1 h
  obtain ⟨E', hE', ind'⟩ := exists_indep Γ h.1
  have t : ShiftOrder.Free E D E' := ⟨hE, hD, (ind'.assoc ind).2.mono (ShiftOrder.funOf_refl E)
    (ShiftOrder.funOf_comp Prod.swap (pair E' D)), (ShiftOrder.indep_snd ind').symm⟩
  have shear : ∀ A : NameSampleSpace → Γ, FunOf (pair D fun ω => A ω + D ω) (pair D A) ∧
      FunOf (pair D A) (pair D fun ω => A ω + D ω) := fun A =>
    ⟨ShiftOrder.funOf_comp (fun p : Γ × Γ => (p.1, p.2 + p.1)) (pair D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [box_comm, box_comm (meet W l y E), box_meet hy l t hE', box_meet hy l (t.left Prod.fst) hE', sum,
    proj_congr_of_funOf (shear E).1 (shear E).2, varFiltration_congr (shear fun ω => E ω + E' ω).1 (shear _).2]

end AbcFoundations.JetTheory
