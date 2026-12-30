module

public import AbcConjecture.Foundations.JetTheory.Variables
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Mean
import AbcConjecture.Foundations.JetTheory.IndependentCopies.ExchangeArgument
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]
structure IsCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def boxSum (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => boxSum u i ⊞₂ u i
def sN (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • boxSum u N
def finsetBoxSum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def bar (u : ℕ → X) (N : ℕ) : X := bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def lev (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem boxSum_eq (u : ℕ → X) (N : ℕ) : boxSum u N = HCone.boxSum u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [boxSum, HCone.boxSum, ih]
private theorem sN_succ_eq_indMean (u : ℕ → X) (n : ℕ) : sN u (n + 1) = indMean u n := by
  rw [sN, boxSum_eq, indMean_eq, Nat.cast_succ]

theorem IsCone.cconv {𝒦 : Set X} (h : IsCone 𝒦) (hc : IsClosed 𝒦) : IsClosedConvexNonempty 𝒦 :=
  ⟨hc, geodesicConvex_of_box h.smul h.box, 0, h.zero⟩
theorem IsCone.closure {𝒦 : Set X} (h : IsCone 𝒦) : IsCone (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (HCone.continuous_smul.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuous_box hx hy h.box⟩
theorem isCone_inner_nonneg (u : X) : IsCone {x | 0 ≤ ip u x} ∧ IsClosed {x | 0 ≤ ip u x} :=
  ⟨⟨(coneInner_zero_right u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (coneInner_smul_right c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (coneInner_box_superadditive u x y)⟩,
    isClosed_le continuous_const (continuous_coneInner.comp (.prodMk_right u))⟩
theorem proj_cone {𝒦 : Set X} (h : IsCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ ip z (proj 𝒦 z) = nrm (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, ip z u ≤ ip (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, ip z u - nrm u ^ 2 / 2 ≤ nrm (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ nrm (proj 𝒦 z) ^ 2 - (2 * ip z u - nrm u ^ 2) := by
  obtain ⟨self, le⟩ := ip_proj_variance₂ (h.cconv hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ nrm (proj 𝒦 z) ^ 2 - (2 * ip z u - nrm u ^ 2) := fun u hu => by
    rw [dist_sq_eq, coneInner_comm u]
    linarith [le u hu]
  exact ⟨proj_mem (h.cconv hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem proj_congr {𝒦 : Set X} (h : IsCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, ip z u = ip z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, near⟩ := proj_cone h hc z
  obtain ⟨mem', self', -, -, near'⟩ := proj_cone h hc z'
  have h₁ := near _ mem'
  have h₂ := near' _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem bar_spec (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), ip (u i) z) / (N + 1) ≤ ip (bar u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (bar u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), nrm (u i) ^ 2) / (N + 1) - nrm (bar u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (bar u N) (bar u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsClosedConvexNonempty 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → bar u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := ip_barycenter_variance₂ _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ dist_bary_bary _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => bary_mem _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (bar u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * nrm (bar u N) ^ 2 +
      1 / (N + 1 : ℝ) * nrm (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * ip (u i) (bar u N)) := fun i => by
    rw [dist_sq_eq, coneInner_comm]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = nrm (bar u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * ip (u i) (bary _ _ u)) = _
  rw [self]; ring
theorem sum_inner_le_inner_boxSum (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, ip z (u i) ≤ ip z (boxSum u N) :=
  boxSum_eq u N ▸ HCone.sum_ip_le_ip_boxSum₂ z u N
theorem inner_finsetBoxSum {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, ip z (u i) ≤ ip z (finsetBoxSum s u) := by
  rw [← Finset.sum_map_toList, finsetBoxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (coneInner_box_superadditive z _ _)
theorem lipschitz_dist_sN_le_of_dist_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (sN u N) (sN u' N) ≤ δ := by
  cases N with
  | zero => simpa [sN, boxSum] using h0
  | succ n =>
    rw [sN_succ_eq_indMean, sN_succ_eq_indMean]
    exact dist_indMean_le n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem IsCone.finsetBoxSum₂ {𝒦 : Set X} (h : IsCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    finsetBoxSum s u ∈ 𝒦 := FreshCopies.foldr_mem h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem lipschitz_dist_finsetBoxSum_le {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (finsetBoxSum s u) (finsetBoxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, finsetBoxSum, finsetBoxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (dist_box _ _ _ _).trans (add_le_add_right ih _)
theorem finsetBoxSum_insert {𝒦 : Set X} (h : FlatCone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : finsetBoxSum (insert a s) u = u a ⊞₂ finsetBoxSum s u :=
  FreshCopies.foldr_perm h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem two {𝒦₀ 𝒦₁ 𝒦₂ : Set X} (h₀ : IsCone 𝒦₀) (c₀ : IsClosed 𝒦₀) (h₁ : IsCone 𝒦₁) (c₁ : IsClosed 𝒦₁)
    (h₂ : IsCone 𝒦₂) (c₂ : IsClosed 𝒦₂) (h : ∀ y ∈ 𝒦₂, proj 𝒦₁ y ∈ 𝒦₀) (u : X) :
    nrm (proj 𝒦₁ u) ^ 2 + nrm (proj 𝒦₂ u) ^ 2 ≤ nrm u ^ 2 + nrm (proj 𝒦₀ u) ^ 2 := by
  have four := dist_proj_sq_le (h₁.cconv c₁) u (proj 𝒦₂ u)
  have near := pow_le_pow_left₀ dist_nonneg (dist_proj_le (h₀.cconv c₀) u (h _ (proj_mem (h₂.cconv c₂) u))) 2
  rw [FreshCopies.dist_proj_sq (h₁.cconv c₁) h₁.smul, FreshCopies.dist_proj_sq (h₂.cconv c₂) h₂.smul] at four
  rw [FreshCopies.dist_proj_sq (h₀.cconv c₀) h₀.smul] at near
  linarith
end Cone

section G
variable {X : Type} [MulAction Ren X] {Γ Δ Θ : Type}
def Fix (Z : NameSampleSpace → Γ) (y : X) : Prop := ∀ g : Ren, variableMap₂ g Z = Z → g • y = y
def IsRenamingInvariant (y : X) : Prop := ∀ g : Ren, g • y = y
def LivesOn (I : Finset Name) (y : X) : Prop :=
  ∀ (g : Ren) (I' : Finset Name), Renaming g.1 I' → Disjoint I I' → g • y = y
def Blk.LivesOnBlock (B : Blk) (y : X) : Prop := LivesOn B.I (B.g⁻¹ • y)
def OnFin (y : X) : Prop := ∃ I, LivesOn I y
def InPlus (y : X) : Prop := ∃ I, Fix (CoordinateRestriction₂ I) y
def Eqv [Fintype Γ] (x : (NameSampleSpace → Γ) → X) : Prop := ∀ (g : Ren) (E : NameSampleSpace → Γ), Unif E → g • x E = x (variableMap₂ g E)
open Classical in
def readOn (E₀ : NameSampleSpace → Γ) (y : X) (E : NameSampleSpace → Γ) : X := if h : ∃ g : Ren, variableMap₂ g E₀ = E then h.choose • y else y

private theorem on_iff (B : Blk) (y : X) : B.LivesOnBlock y ↔ ∀ g : Ren, FreshCopies.ActsOff B.var B.cov g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := FreshCopies.actsOff_iff.1 ((FreshCopies.actsOff_move B.g g).1 hg)
    simpa using FreshCopies.smul_eq_of_conj (h _ I' hI' hd)
  · intro h g I' hg hd
    refine FreshCopies.smul_eq_of_conj (h _ ((FreshCopies.actsOff_move B.g _).2 (FreshCopies.actsOff_iff.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem Fix.mono {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {y : X} (h : Fix Z y) (hZ : FunOf Z Z') : Fix Z' y :=
  fun g hg => h g (FreshCopies.varMove_eq_of_funOf hZ hg)
theorem Fix.smul {Z : NameSampleSpace → Γ} {y : X} (h : Fix Z y) (g : Ren) : Fix (variableMap₂ g Z) (g • y) :=
  fun k hk => FreshCopies.smul_eq_of_conj (h _ (by rw [FreshCopies.varMove_mul_eq_comp, FreshCopies.varMove_mul_eq_comp, hk, FreshCopies.varMove_inv_varMove]))
theorem IsRenamingInvariant.fix {y : X} (h : IsRenamingInvariant y) (Z : NameSampleSpace → Γ) : Fix Z y := fun g _ => h g
theorem Fix.inPlus {Z : NameSampleSpace → Γ} {y : X} (h : Fix Z y) (hZ : Loc Z) : InPlus y :=
  hZ.imp fun _ hI => h.mono (FreshCopies.funOf_coordinateRestriction₂ hI)
theorem Fix.livesOn {Z : NameSampleSpace → Γ} {y : X} (h : Fix Z y) {I : Finset Name} (hZ : DependsOn Z (I : Set Name)) :
    LivesOn I y := fun g _ hg hd => h g (Renaming.varMove_eq_of_disjoint hg hd.symm hZ)
theorem Fix.on {Z : NameSampleSpace → Γ} {y : X} (h : Fix Z y) {B : Blk} (hZ : B.VarOn Z) : B.LivesOnBlock y :=
  (on_iff B y).2 fun g hg => h g (varMove_eq_iff_mem_stabilizer.2 fun ω => hZ (hg.1 ω))
theorem LivesOn.mono {I J : Finset Name} {y : X} (h : LivesOn I y) (hJ : I ⊆ J) : LivesOn J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left hJ)
theorem LivesOn.exch {I I₁ I₂ : Finset Name} {y : X} (h : LivesOn (I ∪ I₁) y) {g : Ren} (hg : ExchangesNames g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : LivesOn (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := FreshCopies.exchange_conj_renaming hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact FreshCopies.smul_eq_of_conj (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem LivesOn.renaming {I : Finset Name} {y : X} (h : LivesOn I y) {g : Ren} (hg : Renaming g.1 I) :
    LivesOn I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← FreshCopies.commute_of_disjoint hg hk hd, mul_smul, h k I' hk hd]
theorem Blk.LivesOnBlock.onFin {B : Blk} {y : X} (h : B.LivesOnBlock y) : OnFin y := by
  obtain ⟨J, hJ⟩ := B.g.2
  have := (LivesOn.mono h (Finset.subset_union_left (s₂ := J))).renaming (hJ.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem Fix.onFin {Z : NameSampleSpace → Γ} {y : X} (h : Fix Z y) (hZ : Loc Z) : OnFin y := hZ.imp fun _ hI => h.livesOn hI
theorem Blk.on_congr {B B' : Blk} (h : B.var = B'.var) (h' : B.cov = B'.cov) (y : X) : B.LivesOnBlock y ↔ B'.LivesOnBlock y := by
  rw [on_iff, on_iff, h, h']
theorem Eqv.fix [Fintype Γ] {x : (NameSampleSpace → Γ) → X} (h : Eqv x) {E : NameSampleSpace → Γ} (hE : Unif E) : Fix E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (NameSampleSpace → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : Balanced f) :
    Eqv fun E : NameSampleSpace → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem readOn_spec {E₀ : NameSampleSpace → Γ} {y : X} (h : Fix E₀ y) (g : Ren) : readOn E₀ y (variableMap₂ g E₀) = g • y := by
  have ex : ∃ k : Ren, variableMap₂ k E₀ = variableMap₂ g E₀ := ⟨g, rfl⟩
  have keep : variableMap₂ (g⁻¹ * ex.choose) E₀ = E₀ := by rw [FreshCopies.varMove_mul_eq_comp, ex.choose_spec, FreshCopies.varMove_inv_varMove]
  rw [readOn, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem readOn_eqv [Fintype Γ] {E₀ : NameSampleSpace → Γ} {y : X} (h₀ : Unif E₀) (h : Fix E₀ y) :
    Eqv (readOn E₀ y) ∧ readOn E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (readOn_spec h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← FreshCopies.varMove_mul_eq_comp, readOn_spec h, readOn_spec h, mul_smul]

variable [MetricSpace X] [HCone X] [Hadamard X]
def prZ (Z : NameSampleSpace → Γ) (u : X) : X := proj {y | Fix Z y} u
def pr0 (u : X) : X := proj {y | IsRenamingInvariant y} u
def projLivesOn (I : Finset Name) (u : X) : X := proj {y | LivesOn I y} u
def InInvariantPolarCone (x : X) : Prop := ∀ p : X, IsRenamingInvariant p → ip x p ≤ 0

variable [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem g_zero (g : Ren) : g • (0 : X) = 0 := by
  rw [← HCone.zero_smul (0 : X), smul_comm, HCone.zero_smul, HCone.zero_smul]
theorem g_box (g : Ren) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  map_box (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem inner_smul_invariant (g : Ren) (x y : X) : ip (g • x) (g • y) = ip x y :=
  map_coneInner (isometry_smul X g) (g_zero g) x y
theorem renaming_smul_finsetBoxSum (g : Ren) {σ : Type} (s : Finset σ) (u : σ → X) : g • finsetBoxSum s u = finsetBoxSum s fun i => g • u i := by
  rw [finsetBoxSum, finsetBoxSum]
  induction s.toList with
  | nil => exact g_zero g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, g_box, ih]
theorem g_proj (g : Ren) {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  map_proj (isometry_smul X g) h u
theorem cone_fixed (S : Set Ren) : IsCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => g_zero g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [g_box, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem cone_fix (Z : NameSampleSpace → Γ) : IsCone {y : X | Fix Z y} ∧ IsClosed {y : X | Fix Z y} := cone_fixed {g | variableMap₂ g Z = Z}
theorem isCone_isRenamingInvariant : IsCone {y : X | IsRenamingInvariant y} ∧ IsClosed {y : X | IsRenamingInvariant y} := by
  simpa [IsRenamingInvariant] using cone_fixed (X := X) Set.univ
theorem cone_livesOn (I : Finset Name) : IsCone {y : X | LivesOn I y} ∧ IsClosed {y : X | LivesOn I y} := by
  have e : {y : X | LivesOn I y} = {y | ∀ g ∈ {g : Ren | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ cone_fixed _
theorem cone_on (B : Blk) : IsCone {y : X | B.LivesOnBlock y} ∧ IsClosed {y : X | B.LivesOnBlock y} := by
  simp only [on_iff]
  exact cone_fixed {g | FreshCopies.ActsOff B.var B.cov g}
private theorem cconv_fix (Z : NameSampleSpace → Γ) : IsClosedConvexNonempty {y : X | Fix Z y} := (cone_fix Z).1.cconv (cone_fix Z).2
private theorem cconv_livesOn (I : Finset Name) : IsClosedConvexNonempty {y : X | LivesOn I y} :=
  (cone_livesOn I).1.cconv (cone_livesOn I).2
private theorem nrm_g (g : Ren) (x : X) : nrm (g • x) = nrm x := by rw [nrm, nrm, ← dist_smul g x 0, g_zero]
private theorem smul_proj_of_keeps {g : Ren} {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (g_proj g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem proj_smul_of_fixes {g : Ren} {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← smul_proj_of_keeps h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (proj_mem h u)]
theorem renaming_smul_proj (g : Ren) (Z : NameSampleSpace → Γ) (u : X) : g • prZ Z u = prZ (variableMap₂ g Z) (g • u) := by
  refine (g_proj g (cconv_fix Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact Fix.smul hx g
  · exact ⟨g⁻¹ • y, FreshCopies.varMove_inv_varMove g Z ▸ Fix.smul hy g⁻¹, smul_inv_smul g y⟩
theorem projInvariant_smul (g : Ren) (u : X) : pr0 (g • u) = pr0 u ∧ g • pr0 u = pr0 u :=
  have cc := (isCone_isRenamingInvariant (X := X)).1.cconv isCone_isRenamingInvariant.2
  ⟨proj_smul_of_fixes cc (fun _ hy => hy g) u, proj_mem cc u g⟩
theorem proj_congr_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : FunOf Z Z') (h' : FunOf Z' Z) (u : X) : prZ Z u = prZ Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => Fix.mono hy h, fun hy => Fix.mono hy h'⟩)
theorem proj_const_eq_projInvariant (c : Γ) (u : X) : prZ (fun _ => c) u = pr0 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => IsRenamingInvariant.fix hy _⟩)
theorem inInvariantPolarCone_iff (x : X) : InInvariantPolarCone x ↔ pr0 x = 0 := by
  obtain ⟨mem, self, le, -⟩ := proj_cone (isCone_isRenamingInvariant (X := X)).1 isCone_isRenamingInvariant.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | IsRenamingInvariant y} x = 0 from h] using le p hp⟩
  exact nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem InInvariantPolarCone.g {x : X} (h : InInvariantPolarCone x) (g : Ren) : InInvariantPolarCone (g • x) :=
  fun p hp => by rw [← hp g, inner_smul_invariant]; exact h p hp
theorem InInvariantPolarCone.smul {x : X} (h : InInvariantPolarCone x) (c : ℝ≥0) : InInvariantPolarCone (c • x) :=
  fun p hp => (coneInner_smul_left c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem isClosed_inInvariantPolarCone : IsClosed {x : X | InInvariantPolarCone x} := by
  simp only [InInvariantPolarCone, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuous_coneInner.comp (.prodMk_left p)) continuous_const

structure CopiesOf (I I₁ : Finset Name) (σ : ℕ → Ren) (J : ℕ → Finset Name) : Prop where
  disj₀ : Disjoint I I₁
  exch : ∀ i, ExchangesNames (σ i) I₁ (J i)
  fresh : ∀ i, Disjoint (J i) (I ∪ I₁)
  disj : Pairwise fun i i' => Disjoint (J i) (J i')
theorem exists_copies {I I₁ : Finset Name} (h : Disjoint I I₁) (I₀ : Finset Name) :
    ∃ σ J, CopiesOf I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, exch, fresh, disj⟩ := FreshCopies.exists_exchange_seq_pairwise_disjoint I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at fresh
  exact ⟨σ, J, ⟨h, exch, fun i => Finset.disjoint_union_right.2 ⟨(fresh i).2.1, (fresh i).1⟩, disj⟩,
    fun i => (fresh i).2.2⟩
private theorem smul_projLivesOn {g : Ren} {I : Finset Name} (hg : Renaming g.1 I) (u : X) :
    g • projLivesOn I u = projLivesOn I (g • u) :=
  smul_proj_of_keeps (cconv_livesOn I) (fun _ hy => LivesOn.renaming hy hg)
    (fun _ hy => LivesOn.renaming (g := g⁻¹) hy hg.inv) u
private theorem projLivesOn_smul_off {g : Ren} {I I' : Finset Name} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    projLivesOn I (g • u) = projLivesOn I u := proj_smul_of_fixes (cconv_livesOn I) (fun _ hy => hy g I' hg hd) u
private theorem projLivesOn_union_aux {I I₁ I₂ : Finset Name} {u : X} (hu : LivesOn (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : projLivesOn (I ∪ I₂) u = projLivesOn I u := by
  have stable : FreshCopies.ConjStable (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | LivesOn (I ∪ J) y} = FreshCopies.FixOff X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [projLivesOn, projLivesOn, set, this, FreshCopies.proj_fixOff g_zero stable hu off]
private theorem CopiesOf.apart {I I₁ σ J} (h : CopiesOf I I₁ σ J) {u : X} (hu : LivesOn (I ∪ I₁) u) :
    FreshCopies.Apart (fun i => σ i • u) (projLivesOn I u) := fun N i => by
  have fresh := fun j => Finset.disjoint_union_right.1 (h.fresh j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disj₀, (fresh j).1.symm⟩
  have lives : ∀ j, LivesOn (I ∪ J j) (σ j • u) := fun j => hu.exch (h.exch j) (off j)
  let rest := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, cconv_livesOn (I ∪ rest), (cone_livesOn _).1.smul, fun j hj hji => (lives j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (projLivesOn_union_aux (lives i) (Finset.disjoint_union_right.2 ⟨(fresh i).1, ?_⟩)).trans
    (projLivesOn_smul_off (h.exch i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.disj (Finset.ne_of_mem_erase hj).symm
private theorem dist_boxMean_sq_le_of_apart {x : ℕ → X} {p : X} {r : ℝ} (h : FreshCopies.Apart x p) (hr : ∀ i, nrm (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (sN x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [sN_succ_eq_indMean, Nat.cast_succ]
  exact h.mean hr n
theorem projLivesOn_eq_proj {I I₁ : Finset Name} (hd : Disjoint I I₁) {Z : NameSampleSpace → Γ} {Z₁ : NameSampleSpace → Δ}
    (hZ : DependsOn Z (I : Set Name)) (hZ₁ : DependsOn Z₁ (I₁ : Set Name)) {u : X} (hu : Fix (pair Z Z₁) u) :
    projLivesOn I u = prZ Z u := by
  refine (proj_eq_of_subset (cconv_fix Z) (cconv_livesOn I) (fun _ hy => Fix.livesOn hy hZ) fun g hg => ?_).symm
  obtain ⟨J, hJ⟩ := g.2
  obtain ⟨σ, I₁', fresh, hσ⟩ := exists_exchange_disjoint I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at fresh
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, fresh.2.1.symm⟩
  have moved : DependsOn (variableMap₂ σ Z₁) (I₁' : Set Name) := by
    simpa using hσ.dependsOn (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using hZ₁)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [FreshCopies.renameVar_pair σ Z, FreshCopies.renameVar_pair g (variableMap₂ σ Z), Renaming.varMove_eq_of_disjoint hσ.renaming.1 off.symm hZ, hg,
      Renaming.varMove_eq_of_disjoint hJ fresh.2.2.symm moved])
  have lives : LivesOn (I ∪ I₁') (σ • u) := (hu.livesOn (FreshCopies.dependsOn_pair hZ hZ₁)).exch hσ off
  have e : projLivesOn I u = projLivesOn (I ∪ J) (σ • u) := by
    rw [projLivesOn_union_aux lives (Finset.disjoint_union_right.2 fresh.2), projLivesOn_smul_off hσ.renaming.1 off]
  change g • projLivesOn I u = projLivesOn I u
  rw [e, smul_projLivesOn (hJ.mono Finset.subset_union_right), fixed]
theorem projLivesOn_empty {I₁ : Finset Name} {u : X} (hu : LivesOn I₁ u) : projLivesOn ∅ u = pr0 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem proj_eq_of_condIndep {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {E : NameSampleSpace → Θ} (h : CondIndep Z Z' E) (hE : FunOf E Z) {u : X}
    (hu : Fix Z' u) : prZ Z u = prZ E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.exists_conj hE hI
  have onE : Fix (pair E (CoordinateRestriction₂ I₁)) (g • u) := (hu.smul g).mono fn
  have onZ : Fix (pair Z (CoordinateRestriction₂ I₁)) (g • u) :=
    onE.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [renaming_smul_proj, renaming_smul_proj, keep, FreshCopies.varMove_eq_of_funOf hE keep, ← projLivesOn_eq_proj hd hI (FreshCopies.coordinateRestriction_dependsOn I₁) onZ,
    projLivesOn_eq_proj hd (FreshCopies.dependsOn_of_funOf hE hI) (FreshCopies.coordinateRestriction_dependsOn I₁) onE]
theorem proj_eq_projInvariant_of_indep {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') {u : X} (hu : Fix Z' u) : prZ Z u = pr0 u :=
  (proj_eq_of_condIndep (FreshCopies.condIndep_unit h) (fun _ _ _ => rfl) hu).trans (proj_const_eq_projInvariant () u)
theorem sub_off {I I₀ : Finset Name} (hd : Disjoint I I₀) {Z : NameSampleSpace → Γ} (hZ : DependsOn Z (I : Set Name)) {u : X}
    (hu : LivesOn I u) :
    proj {y : X | ∀ (g : Ren) (I' : Finset Name), variableMap₂ g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      prZ Z u := by
  have stable : FreshCopies.ConjStable (fun g _ => variableMap₂ g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.varMove_eq_of_disjoint hσ hS.symm hZ
    change variableMap₂ σ⁻¹ (variableMap₂ g (variableMap₂ σ Z)) = Z
    rw [keep, show variableMap₂ g Z = variableMap₂ σ Z from hg.trans keep.symm, FreshCopies.varMove_inv_varMove]
  refine (FreshCopies.proj_fixOff g_zero stable hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem livesOn_proj {I : Finset Name} {Z : NameSampleSpace → Γ} (hZ : DependsOn Z (I : Set Name)) (u : X) :
    LivesOn I (prZ Z u) := (proj_cone (cone_fix Z).1 (cone_fix Z).2 u).1.livesOn hZ
theorem mean_blk {I I₁ σ J} (h : CopiesOf I I₁ σ J) {u : X} (hu : LivesOn (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (sN (fun i => σ i • u) N) (projLivesOn I u) ^ 2 ≤ nrm u ^ 2 / N :=
  dist_boxMean_sq_le_of_apart (h.apart hu) (fun i => (nrm_g (σ i) u).le) hN
structure IsIidOver (Z : NameSampleSpace → Γ) (Wv : ℕ → NameSampleSpace → Δ) (g : ℕ → Ren) : Prop where
  keep : ∀ i, variableMap₂ (g i) Z = Z
  move : ∀ i, variableMap₂ (g i) (Wv 0) = Wv i
  ind : ∀ i, Indep (Wv i) (pair Z fun ω (l : Fin i) => Wv l ω)
theorem mean_var {Z : NameSampleSpace → Γ} {Wv : ℕ → NameSampleSpace → Δ} {g} (h : IsIidOver Z Wv g) {u : X} (hu : Fix (pair Z (Wv 0)) u) :
    (∀ N : ℕ, 0 < N → dist (sN (fun i => g i • u) N) (prZ Z u) ^ 2 ≤ nrm u ^ 2 / N) ∧
    Tendsto (bar fun i => g i • u) atTop (𝓝 (prZ Z u)) := by
  have apart : FreshCopies.Apart (fun i => g i • u) (prZ Z u) := fun N i => by
    have fix : ∀ j, Fix (pair Z (Wv j)) (g j • u) := fun j => by
      simpa only [FreshCopies.renameVar_pair, h.keep, h.move] using hu.smul (g j)
    have fn : FunOf Z (FreshCopies.others Z Wv i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, cconv_fix (FreshCopies.others Z Wv i (N + 1)), (cone_fix _).1.smul,
      fun j hj hji => (fix j).mono (FreshCopies.funOf_others (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (proj_eq_of_condIndep (FreshCopies.condIndep_of_indep (FreshCopies.indep_others h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact proj_smul_of_fixes (cconv_fix Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => dist_boxMean_sq_le_of_apart apart (fun i => (nrm_g (g i) u).le) hN,
    apart.tendsto_bary fun i => (nrm_g (g i) u).le⟩
theorem mean_group (S : Subgroup Ren) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (sN (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ nrm u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := cone_fixed (X := X) (S : Set Ren)
  have near := dist_proj_le (cone.1.cconv cone.2) u cone.1.zero
  simp only [sN_succ_eq_indMean, e]
  refine (sturm (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact near
theorem exists_finite_stab {Z : NameSampleSpace → Γ} (hZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset Name) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : Ren, variableMap₂ g Z = Z → Renaming g.1 I' → g • y = y} u) (prZ Z u) ≤ ε := by
  have cc : ∀ I : Finset Name, IsClosedConvexNonempty {y : X | ∀ g : Ren, variableMap₂ g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := cone_fixed (X := X) {g | variableMap₂ g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.cconv cone.2
  have e : ⋂ I : Finset Name, {y : X | ∀ g : Ren, variableMap₂ g Z = Z → Renaming g.1 I → g • y = y} = {y | Fix Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_proj_iInter cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (cconv_fix Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end AbcFoundations.JetTheory
