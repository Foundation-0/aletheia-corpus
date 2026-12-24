/- Reading edition
Defines IsBoxCone, stabilizerProj, supportProj, and fixedProj, reduces stabilizerProj
via condIndep, and bounds squared boxAverage error by norm2 u ^ 2 / N.
-/

module

public import P.AdditionalResults.S.SevenModuleAggregateImport
import P.PrimeCoordinates.D.DisjointSupportBarycenterConvergence
import P.PrimeCoordinates.P.ProjectionsOntoRenamingFixedSets
import P.PrimeCoordinates.D.DisjointSwapsAndConditionalIndependence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
structure IsBoxCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
def boxSum (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => boxSum u i ⊞₂ u i
def boxAverage (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • boxSum u N
def coneSum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0
def prefixBarycenter (u : ℕ → X) (N : ℕ) : X := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
def level2 (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

private theorem box_sum_eq_cone_box_sum (u : ℕ → X) (N : ℕ) : boxSum u N = MetricCone.boxSum u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [boxSum, MetricCone.boxSum, ih]
private theorem box_average_succ_eq_inductive_mean (u : ℕ → X) (n : ℕ) : boxAverage u (n + 1) = runningMean u n := by
  rw [boxAverage, box_sum_eq_cone_box_sum, inductiveMean_eq_inv_smul_sum, Nat.cast_succ]

theorem IsBoxCone.closed_convex_nonempty {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) : NonemptyClosedConvexSet 𝒦 :=
  ⟨hc, convex_of_smul_box_mem h.smul h.box, 0, h.zero⟩
theorem IsBoxCone.closure2 {𝒦 : Set X} (h : IsBoxCone 𝒦) : IsBoxCone (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (MetricCone.continuous_smul2.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuous_box hx hy h.box⟩
theorem inner_nonneg_closed_subcone (u : X) : IsBoxCone {x | 0 ≤ pairing2 u x} ∧ IsClosed {x | 0 ≤ pairing2 u x} :=
  ⟨⟨(inner_zero_right2 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (inner_smul_right2 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (inner_add_le_inner_box u x y)⟩,
    isClosed_le continuous_const (continuous_inner2.comp (.prodMk_right u))⟩
theorem subcone_projection_estimates {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ pairing2 z (proj 𝒦 z) = norm2 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, pairing2 z u ≤ pairing2 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, pairing2 z u - norm2 u ^ 2 / 2 ≤ norm2 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm2 (proj 𝒦 z) ^ 2 - (2 * pairing2 z u - norm2 u ^ 2) := by
  obtain ⟨self, le⟩ := inner_proj_cone (h.closed_convex_nonempty hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm2 (proj 𝒦 z) ^ 2 - (2 * pairing2 z u - norm2 u ^ 2) := fun u hu => by
    rw [dist_sq_eq_norm_sq_sub_inner, inner_comm u]
    linarith [le u hu]
  exact ⟨proj_mem (h.closed_convex_nonempty hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem proj_eq_of_inner_eq_on_subcone {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, pairing2 z u = pairing2 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, hDistSq⟩ := subcone_projection_estimates h hc z
  obtain ⟨mem', self', -, -, hProp⟩ := subcone_projection_estimates h hc z'
  have h₁ := hDistSq _ mem'
  have h₂ := hProp _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem uniform_barycenter_properties (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), pairing2 (u i) z) / (N + 1) ≤ pairing2 (prefixBarycenter u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (prefixBarycenter u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), norm2 (u i) ^ 2) / (N + 1) - norm2 (prefixBarycenter u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (prefixBarycenter u N) (prefixBarycenter u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, NonemptyClosedConvexSet 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → prefixBarycenter u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := inner_barycenter_bounds _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ dist_barycenter_le _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => barycenter_mem _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (prefixBarycenter u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * norm2 (prefixBarycenter u N) ^ 2 +
      1 / (N + 1 : ℝ) * norm2 (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * pairing2 (u i) (prefixBarycenter u N)) := fun i => by
    rw [dist_sq_eq_norm_sq_sub_inner, inner_comm]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = norm2 (prefixBarycenter u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * pairing2 (u i) (weightedBarycenter _ _ u)) = _
  rw [self]; ring
theorem sum_inner_le_inner_sum (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, pairing2 z (u i) ≤ pairing2 z (boxSum u N) :=
  box_sum_eq_cone_box_sum u N ▸ MetricCone.sum_inner_le_inner_sum z u N
theorem sum_inner_le_inner_finset_box_sum {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, pairing2 z (u i) ≤ pairing2 z (coneSum s u) := by
  rw [← Finset.sum_map_toList, coneSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (inner_add_le_inner_box z _ _)
theorem dist_box_average_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (boxAverage u N) (boxAverage u' N) ≤ δ := by
  cases N with
  | zero => simpa [boxAverage, boxSum] using h0
  | succ n =>
    rw [box_average_succ_eq_inductive_mean, box_average_succ_eq_inductive_mean]
    exact dist_iterMean_le n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem IsBoxCone.coneSum {𝒦 : Set X} (h : IsBoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 := RenamingInvariance.foldr_box_mem h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem dist_finset_box_sum_le_sum_dist {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (coneSum s u) (coneSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, coneSum, coneSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (dist_box_le_add_dist _ _ _ _).trans (add_le_add_right ih _)
theorem finset_box_sum_insert_of_flat {𝒦 : Set X} (h : FlatSubcone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : coneSum (insert a s) u = u a ⊞₂ coneSum s u :=
  RenamingInvariance.foldr_box_eq_of_perm h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem norm_proj_sq_add_le {baseSet3 leftSet rightSet : Set X} (h₀ : IsBoxCone baseSet3) (c₀ : IsClosed baseSet3) (h₁ : IsBoxCone leftSet) (c₁ : IsClosed leftSet)
    (h₂ : IsBoxCone rightSet) (c₂ : IsClosed rightSet) (h : ∀ y ∈ rightSet, proj leftSet y ∈ baseSet3) (u : X) :
    norm2 (proj leftSet u) ^ 2 + norm2 (proj rightSet u) ^ 2 ≤ norm2 u ^ 2 + norm2 (proj baseSet3 u) ^ 2 := by
  have four := dist_proj_sq_le (h₁.closed_convex_nonempty c₁) u (proj rightSet u)
  have hBaseDistSq := pow_le_pow_left₀ dist_nonneg (dist_proj_le (h₀.closed_convex_nonempty c₀) u (h _ (proj_mem (h₂.closed_convex_nonempty c₂) u))) 2
  rw [RenamingInvariance.dist_proj_sq_eq_norm_sq_sub (h₁.closed_convex_nonempty c₁) h₁.smul, RenamingInvariance.dist_proj_sq_eq_norm_sq_sub (h₂.closed_convex_nonempty c₂) h₂.smul] at four
  rw [RenamingInvariance.dist_proj_sq_eq_norm_sq_sub (h₀.closed_convex_nonempty c₀) h₀.smul] at hBaseDistSq
  linarith
end Cone

section G
variable {X : Type} [MulAction RenamingGroup X] {Γ Δ Θ : Type}
def Invariant2 (Z : SampleDomain → Γ) (y : X) : Prop := ∀ g : RenamingGroup, rename2 g Z = Z → g • y = y
def GloballyFixed (y : X) : Prop := ∀ g : RenamingGroup, g • y = y
def SupportedOn (I : Finset CoordSlot) (y : X) : Prop :=
  ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Renaming g.1 I' → Disjoint I I' → g • y = y
def CoordBlock.On2 (B : CoordBlock) (y : X) : Prop := SupportedOn B.I (B.g⁻¹ • y)
def FinitelySupported (y : X) : Prop := ∃ I, SupportedOn I y
def FixedByFiniteCoordStabilizer (y : X) : Prop := ∃ I, Invariant2 (restrictTo I) y
def Eqv [Fintype Γ] (x : (SampleDomain → Γ) → X) : Prop := ∀ (g : RenamingGroup) (E : SampleDomain → Γ), Uniform2 E → g • x E = x (rename2 g E)
open Classical in
def orbitExtension (E₀ : SampleDomain → Γ) (y : X) (E : SampleDomain → Γ) : X := if h : ∃ g : RenamingGroup, rename2 g E₀ = E then h.choose • y else y

private theorem on_iff_fixed_by_preserving_maps (B : CoordBlock) (y : X) : B.On2 y ↔ ∀ g : RenamingGroup, RenamingInvariance.FixesAndPreserves B.agreeOnRel B.agreeOffRel g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := RenamingInvariance.fixesAndPreserves_iff_disjoint.1 ((RenamingInvariance.fixesAndPreserves_move_iff_conj B.g g).1 hg)
    simpa using RenamingInvariance.smul_fixed_of_conj_fixed (h _ I' hI' hd)
  · intro h g I' hg hd
    refine RenamingInvariance.smul_fixed_of_conj_fixed (h _ ((RenamingInvariance.fixesAndPreserves_move_iff_conj B.g _).2 (RenamingInvariance.fixesAndPreserves_iff_disjoint.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem Invariant2.mono {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {y : X} (h : Invariant2 Z y) (hDataZ : determinedBy Z Z') : Invariant2 Z' y :=
  fun g hg => h g (RenamingInvariance.rename_eq_of_determinedBy hDataZ hg)
theorem Invariant2.smul {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (g : RenamingGroup) : Invariant2 (rename2 g Z) (g • y) :=
  fun k hk => RenamingInvariance.smul_fixed_of_conj_fixed (h _ (by rw [RenamingInvariance.rename_mul, RenamingInvariance.rename_mul, hk, RenamingInvariance.rename_inv_rename]))
theorem GloballyFixed.invariant_of_fixed {y : X} (h : GloballyFixed y) (Z : SampleDomain → Γ) : Invariant2 Z y := fun g _ => h g
theorem Invariant2.fixed_by_finite_coord_stabilizer {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (hDataZ : Loc Z) : FixedByFiniteCoordStabilizer y :=
  hDataZ.imp fun _ hI => h.mono (RenamingInvariance.determinedBy_restrictTo_of_dependsOn hI)
theorem Invariant2.supported_on_of_depends_on {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) {I : Finset CoordSlot} (hDataZ : DependsOn Z (I : Set CoordSlot)) :
    SupportedOn I y := fun g _ hg hd => h g (Renaming.rename_eq_of_disjoint hg hd.symm hDataZ)
theorem Invariant2.on {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) {B : CoordBlock} (hDataZ : B.refinesBlock Z) : B.On2 y :=
  (on_iff_fixed_by_preserving_maps B y).2 fun g hg => h g (rename_eq_self_iff.2 fun ω => hDataZ (hg.1 ω))
theorem SupportedOn.mono {I J : Finset CoordSlot} {y : X} (h : SupportedOn I y) (hIndexJ : I ⊆ J) : SupportedOn J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left hIndexJ)
theorem SupportedOn.swapSupport {I I₁ I₂ : Finset CoordSlot} {y : X} (h : SupportedOn (I ∪ I₁) y) {g : RenamingGroup} (hg : isInvolutiveSwap g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : SupportedOn (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := RenamingInvariance.exists_conj_support_of_swap hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact RenamingInvariance.smul_fixed_of_conj_fixed (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem SupportedOn.renaming {I : Finset CoordSlot} {y : X} (h : SupportedOn I y) {g : RenamingGroup} (hg : Renaming g.1 I) :
    SupportedOn I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← RenamingInvariance.disjoint_renamings_commute hg hk hd, mul_smul, h k I' hk hd]
theorem CoordBlock.On2.finitely_supported {B : CoordBlock} {y : X} (h : B.On2 y) : FinitelySupported y := by
  obtain ⟨J, hIndexJ⟩ := B.g.2
  have := (SupportedOn.mono h (Finset.subset_union_left (s₂ := J))).renaming (hIndexJ.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem Invariant2.finitely_supported {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (hDataZ : Loc Z) : FinitelySupported y := hDataZ.imp fun _ hI => h.supported_on_of_depends_on hI
theorem CoordBlock.on_iff_of_relations_eq {B B' : CoordBlock} (h : B.agreeOnRel = B'.agreeOnRel) (h' : B.agreeOffRel = B'.agreeOffRel) (y : X) : B.On2 y ↔ B'.On2 y := by
  rw [on_iff_fixed_by_preserving_maps, on_iff_fixed_by_preserving_maps, h, h']
theorem Eqv.invariant_of_uniform [Fintype Γ] {x : (SampleDomain → Γ) → X} (h : Eqv x) {E : SampleDomain → Γ} (hE : Uniform2 E) : Invariant2 E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (SampleDomain → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : isBalancedMap f) :
    Eqv fun E : SampleDomain → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem orbit_extension_apply_smul {E₀ : SampleDomain → Γ} {y : X} (h : Invariant2 E₀ y) (g : RenamingGroup) : orbitExtension E₀ y (rename2 g E₀) = g • y := by
  have ex : ∃ k : RenamingGroup, rename2 k E₀ = rename2 g E₀ := ⟨g, rfl⟩
  have keep : rename2 (g⁻¹ * ex.choose) E₀ = E₀ := by rw [RenamingInvariance.rename_mul, ex.choose_spec, RenamingInvariance.rename_inv_rename]
  rw [orbitExtension, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem orbit_extension_eqv_and_base [Fintype Γ] {E₀ : SampleDomain → Γ} {y : X} (h₀ : Uniform2 E₀) (h : Invariant2 E₀ y) :
    Eqv (orbitExtension E₀ y) ∧ orbitExtension E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (orbit_extension_apply_smul h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← RenamingInvariance.rename_mul, orbit_extension_apply_smul h, orbit_extension_apply_smul h, mul_smul]

variable [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]
def stabilizerProj (Z : SampleDomain → Γ) (u : X) : X := proj {y | Invariant2 Z y} u
def fixedProj (u : X) : X := proj {y | GloballyFixed y} u
def supportProj (I : Finset CoordSlot) (u : X) : X := proj {y | SupportedOn I y} u
def InFixedPolar (x : X) : Prop := ∀ p : X, GloballyFixed p → pairing2 x p ≤ 0

variable [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
theorem action_zero (g : RenamingGroup) : g • (0 : X) = 0 := by
  rw [← MetricCone.zero_smul2 (0 : X), smul_comm, MetricCone.zero_smul2, MetricCone.zero_smul2]
theorem smul_box2 (g : RenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  map_box_of_dist_eq (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem inner_smul_smul2 (g : RenamingGroup) (x y : X) : pairing2 (g • x) (g • y) = pairing2 x y :=
  inner_isometry_of_map_zero (isometry_smul X g) (action_zero g) x y
theorem smul_finset_box_sum (g : RenamingGroup) {σ : Type} (s : Finset σ) (u : σ → X) : g • coneSum s u = coneSum s fun i => g • u i := by
  rw [coneSum, coneSum]
  induction s.toList with
  | nil => exact action_zero g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box2, ih]
theorem smul_proj_eq_proj_image (g : RenamingGroup) {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  isometry_proj (isometry_smul X g) h u
theorem fixed_set_closed_subcone (S : Set RenamingGroup) : IsBoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => action_zero g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [smul_box2, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem stabilizer_fixed_closed_subcone (Z : SampleDomain → Γ) : IsBoxCone {y : X | Invariant2 Z y} ∧ IsClosed {y : X | Invariant2 Z y} := fixed_set_closed_subcone {g | rename2 g Z = Z}
theorem globally_fixed_closed_subcone : IsBoxCone {y : X | GloballyFixed y} ∧ IsClosed {y : X | GloballyFixed y} := by
  simpa [GloballyFixed] using fixed_set_closed_subcone (X := X) Set.univ
theorem supported_on_closed_subcone (I : Finset CoordSlot) : IsBoxCone {y : X | SupportedOn I y} ∧ IsClosed {y : X | SupportedOn I y} := by
  have e : {y : X | SupportedOn I y} = {y | ∀ g ∈ {g : RenamingGroup | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ fixed_set_closed_subcone _
theorem on_closed_subcone (B : CoordBlock) : IsBoxCone {y : X | B.On2 y} ∧ IsClosed {y : X | B.On2 y} := by
  simp only [on_iff_fixed_by_preserving_maps]
  exact fixed_set_closed_subcone {g | RenamingInvariance.FixesAndPreserves B.agreeOnRel B.agreeOffRel g}
private theorem isClosed_fixed (Z : SampleDomain → Γ) : NonemptyClosedConvexSet {y : X | Invariant2 Z y} := (stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
private theorem supported_on_closed_convex (I : Finset CoordSlot) : NonemptyClosedConvexSet {y : X | SupportedOn I y} :=
  (supported_on_closed_subcone I).1.closed_convex_nonempty (supported_on_closed_subcone I).2
private theorem norm_smul_group (g : RenamingGroup) (x : X) : norm2 (g • x) = norm2 x := by rw [norm2, norm2, ← dist_smul g x 0, action_zero]
private theorem smul_proj_of_invariant {g : RenamingGroup} {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (smul_proj_eq_proj_image g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem proj_smul_of_pointwise_fixed {g : RenamingGroup} {𝒦 : Set X} (h : NonemptyClosedConvexSet 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← smul_proj_of_invariant h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (proj_mem h u)]
theorem smul_stabilizer_proj (g : RenamingGroup) (Z : SampleDomain → Γ) (u : X) : g • stabilizerProj Z u = stabilizerProj (rename2 g Z) (g • u) := by
  refine (smul_proj_eq_proj_image g (isClosed_fixed Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact Invariant2.smul hx g
  · exact ⟨g⁻¹ • y, RenamingInvariance.rename_inv_rename g Z ▸ Invariant2.smul hy g⁻¹, smul_inv_smul g y⟩
theorem fixed_proj_invariant_and_fixed (g : RenamingGroup) (u : X) : fixedProj (g • u) = fixedProj u ∧ g • fixedProj u = fixedProj u :=
  have cc := (globally_fixed_closed_subcone (X := X)).1.closed_convex_nonempty globally_fixed_closed_subcone.2
  ⟨proj_smul_of_pointwise_fixed cc (fun _ hy => hy g) u, proj_mem cc u g⟩
theorem stabilizer_proj_eq_of_mutual_dep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z Z') (h' : determinedBy Z' Z) (u : X) : stabilizerProj Z u = stabilizerProj Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => Invariant2.mono hy h, fun hy => Invariant2.mono hy h'⟩)
theorem stabilizer_proj_const (c : Γ) (u : X) : stabilizerProj (fun _ => c) u = fixedProj u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => GloballyFixed.invariant_of_fixed hy _⟩)
theorem fixed_polar_iff_fixed_proj_eq_zero (x : X) : InFixedPolar x ↔ fixedProj x = 0 := by
  obtain ⟨mem, self, le, -⟩ := subcone_projection_estimates (globally_fixed_closed_subcone (X := X)).1 globally_fixed_closed_subcone.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | GloballyFixed y} x = 0 from h] using le p hp⟩
  exact normOf_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem InFixedPolar.g {x : X} (h : InFixedPolar x) (g : RenamingGroup) : InFixedPolar (g • x) :=
  fun p hp => by rw [← hp g, inner_smul_smul2]; exact h p hp
theorem InFixedPolar.smul {x : X} (h : InFixedPolar x) (c : ℝ≥0) : InFixedPolar (c • x) :=
  fun p hp => (inner_smul_left2 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem is_closed_fixed_polar : IsClosed {x : X | InFixedPolar x} := by
  simp only [InFixedPolar, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuous_inner2.comp (.prodMk_left p)) continuous_const

structure DisjointSupportSwaps (I I₁ : Finset CoordSlot) (σ : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot) : Prop where
  disjointBase : Disjoint I I₁
  swapSupport : ∀ i, isInvolutiveSwap (σ i) I₁ (J i)
  disjointFromBase : ∀ i, Disjoint (J i) (I ∪ I₁)
  hDisjoint7 : Pairwise fun i i' => Disjoint (J i) (J i')
theorem exists_disjoint_support_swaps {I I₁ : Finset CoordSlot} (h : Disjoint I I₁) (I₀ : Finset CoordSlot) :
    ∃ σ J, DisjointSupportSwaps I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, swapSupport, hSwapDisjoint, hDisjoint7⟩ := RenamingInvariance.exists_pairwise_disjoint_swaps I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at hSwapDisjoint
  exact ⟨σ, J, ⟨h, swapSupport, fun i => Finset.disjoint_union_right.2 ⟨(hSwapDisjoint i).2.1, (hSwapDisjoint i).1⟩, hDisjoint7⟩,
    fun i => (hSwapDisjoint i).2.2⟩
private theorem smul_support_proj_of_renaming {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) (u : X) :
    g • supportProj I u = supportProj I (g • u) :=
  smul_proj_of_invariant (supported_on_closed_convex I) (fun _ hy => SupportedOn.renaming hy hg)
    (fun _ hy => SupportedOn.renaming (g := g⁻¹) hy hg.inv2) u
private theorem support_proj_smul_of_disjoint {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    supportProj I (g • u) = supportProj I u := proj_smul_of_pointwise_fixed (supported_on_closed_convex I) (fun _ hy => hy g I' hg hd) u
private theorem support_proj_union_eq_of_disjoint {I I₁ I₂ : Finset CoordSlot} {u : X} (hu : SupportedOn (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : supportProj (I ∪ I₂) u = supportProj I u := by
  have hConjStable : RenamingInvariance.ConjugationStableOff (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | SupportedOn (I ∪ J) y} = RenamingInvariance.fixedOutside X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [supportProj, supportProj, set, this, RenamingInvariance.proj_fixedOutside_eq_proj_empty action_zero hConjStable hu off]
private theorem DisjointSupportSwaps.commonProjection_smul {I I₁ σ J} (h : DisjointSupportSwaps I I₁ σ J) {u : X} (hu : SupportedOn (I ∪ I₁) u) :
    RenamingInvariance.HasCommonConeProjection (fun i => σ i • u) (supportProj I u) := fun N i => by
  have hDisjointParts := fun j => Finset.disjoint_union_right.1 (h.disjointFromBase j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.disjointBase, (hDisjointParts j).1.symm⟩
  have hSmulSupported : ∀ j, SupportedOn (I ∪ J j) (σ j • u) := fun j => hu.swapSupport (h.swapSupport j) (off j)
  let jUnion := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, supported_on_closed_convex (I ∪ jUnion), (supported_on_closed_subcone _).1.smul, fun j hj hji => (hSmulSupported j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (support_proj_union_eq_of_disjoint (hSmulSupported i) (Finset.disjoint_union_right.2 ⟨(hDisjointParts i).1, ?_⟩)).trans
    (support_proj_smul_of_disjoint (h.swapSupport i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.hDisjoint7 (Finset.ne_of_mem_erase hj).symm
private theorem dist_box_average_sq_le_of_disjoint {x : ℕ → X} {p : X} {r : ℝ} (h : RenamingInvariance.HasCommonConeProjection x p) (hr : ∀ i, norm2 (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (boxAverage x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [box_average_succ_eq_inductive_mean, Nat.cast_succ]
  exact h.dist_runningMean_sq_le hr n
theorem support_proj_eq_stabilizer_proj {I I₁ : Finset CoordSlot} (hd : Disjoint I I₁) {Z : SampleDomain → Γ} {Z₁ : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) (hDependsRight : DependsOn Z₁ (I₁ : Set CoordSlot)) {u : X} (hu : Invariant2 (pair2 Z Z₁) u) :
    supportProj I u = stabilizerProj Z u := by
  refine (proj_eq_of_subset_of_proj_mem (isClosed_fixed Z) (supported_on_closed_convex I) (fun _ hy => Invariant2.supported_on_of_depends_on hy hDataZ) fun g hg => ?_).symm
  obtain ⟨J, hIndexJ⟩ := g.2
  obtain ⟨σ, I₁', hSwapDisjoint, hσ⟩ := exists_involutive_swap_disjoint I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at hSwapDisjoint
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, hSwapDisjoint.2.1.symm⟩
  have hDependsOn : DependsOn (rename2 σ Z₁) (I₁' : Set CoordSlot) := by
    simpa using hσ.depends_on_rename (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using hDependsRight)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [RenamingInvariance.rename_pair σ Z, RenamingInvariance.rename_pair g (rename2 σ Z), Renaming.rename_eq_of_disjoint hσ.renaming.1 off.symm hDataZ, hg,
      Renaming.rename_eq_of_disjoint hIndexJ hSwapDisjoint.2.2.symm hDependsOn])
  have hSmulSupported : SupportedOn (I ∪ I₁') (σ • u) := (hu.supported_on_of_depends_on (RenamingInvariance.pair_dependsOn_support hDataZ hDependsRight)).swapSupport hσ off
  have e : supportProj I u = supportProj (I ∪ J) (σ • u) := by
    rw [support_proj_union_eq_of_disjoint hSmulSupported (Finset.disjoint_union_right.2 hSwapDisjoint.2), support_proj_smul_of_disjoint hσ.renaming.1 off]
  change g • supportProj I u = supportProj I u
  rw [e, smul_support_proj_of_renaming (hIndexJ.mono Finset.subset_union_right), fixed]
theorem support_proj_empty_eq_fixed_proj {I₁ : Finset CoordSlot} {u : X} (hu : SupportedOn I₁ u) : supportProj ∅ u = fixedProj u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem stabilizer_proj_eq_of_cond_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {E : SampleDomain → Θ} (h : condIndep Z Z' E) (hE : determinedBy E Z) {u : X}
    (hu : Invariant2 Z' u) : stabilizerProj Z u = stabilizerProj E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.exists_renaming_fresh_coords hE hI
  have hFixedE : Invariant2 (pair2 E (restrictTo I₁)) (g • u) := (hu.smul g).mono fn
  have hFixedZ : Invariant2 (pair2 Z (restrictTo I₁)) (g • u) :=
    hFixedE.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [smul_stabilizer_proj, smul_stabilizer_proj, keep, RenamingInvariance.rename_eq_of_determinedBy hE keep, ← support_proj_eq_stabilizer_proj hd hI (RenamingInvariance.restrict_dependsOn I₁) hFixedZ,
    support_proj_eq_stabilizer_proj hd (RenamingInvariance.dependsOn_of_determinedBy hE hI) (RenamingInvariance.restrict_dependsOn I₁) hFixedE]
theorem stabilizer_proj_eq_fixed_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {u : X} (hu : Invariant2 Z' u) : stabilizerProj Z u = fixedProj u :=
  (stabilizer_proj_eq_of_cond_indep (RenamingInvariance.condIndep_unit_of_indep h) (fun _ _ _ => rfl) hu).trans (stabilizer_proj_const () u)
theorem restricted_stabilizer_proj_eq {I I₀ : Finset CoordSlot} (hd : Disjoint I I₀) {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (I : Set CoordSlot)) {u : X}
    (hu : SupportedOn I u) :
    proj {y : X | ∀ (g : RenamingGroup) (I' : Finset CoordSlot), rename2 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      stabilizerProj Z u := by
  have hConjStable : RenamingInvariance.ConjugationStableOff (fun g _ => rename2 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.rename_eq_of_disjoint hσ hS.symm hDataZ
    change rename2 σ⁻¹ (rename2 g (rename2 σ Z)) = Z
    rw [keep, show rename2 g Z = rename2 σ Z from hg.trans keep.symm, RenamingInvariance.rename_inv_rename]
  refine (RenamingInvariance.proj_fixedOutside_eq_proj_empty action_zero hConjStable hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem stabilizer_proj_supported_on {I : Finset CoordSlot} {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (I : Set CoordSlot)) (u : X) :
    SupportedOn I (stabilizerProj Z u) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 u).1.supported_on_of_depends_on hDataZ
theorem dist_swap_average_sq_le {I I₁ σ J} (h : DisjointSupportSwaps I I₁ σ J) {u : X} (hu : SupportedOn (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (boxAverage (fun i => σ i • u) N) (supportProj I u) ^ 2 ≤ norm2 u ^ 2 / N :=
  dist_box_average_sq_le_of_disjoint (h.commonProjection_smul hu) (fun i => (norm_smul_group (σ i) u).le) hN
structure IndependentCopiesOver (Z : SampleDomain → Γ) (copies : ℕ → SampleDomain → Δ) (g : ℕ → RenamingGroup) : Prop where
  keep : ∀ i, rename2 (g i) Z = Z
  move : ∀ i, rename2 (g i) (copies 0) = copies i
  ind : ∀ i, Indep (copies i) (pair2 Z fun ω (l : Fin i) => copies l ω)
theorem independent_copy_average_limits {Z : SampleDomain → Γ} {copies : ℕ → SampleDomain → Δ} {g} (h : IndependentCopiesOver Z copies g) {u : X} (hu : Invariant2 (pair2 Z (copies 0)) u) :
    (∀ N : ℕ, 0 < N → dist (boxAverage (fun i => g i • u) N) (stabilizerProj Z u) ^ 2 ≤ norm2 u ^ 2 / N) ∧
    Tendsto (prefixBarycenter fun i => g i • u) atTop (𝓝 (stabilizerProj Z u)) := by
  have hCommonProjection : RenamingInvariance.HasCommonConeProjection (fun i => g i • u) (stabilizerProj Z u) := fun N i => by
    have fix : ∀ j, Invariant2 (pair2 Z (copies j)) (g j • u) := fun j => by
      simpa only [RenamingInvariance.rename_pair, h.keep, h.move] using hu.smul (g j)
    have fn : determinedBy Z (RenamingInvariance.outsideOutputs Z copies i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, isClosed_fixed (RenamingInvariance.outsideOutputs Z copies i (N + 1)), (stabilizer_fixed_closed_subcone _).1.smul,
      fun j hj hji => (fix j).mono (RenamingInvariance.pair_determinedBy_outsideOutputs (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (stabilizer_proj_eq_of_cond_indep (RenamingInvariance.condIndep_pair_of_indep_determinedBy (RenamingInvariance.indep_outsideOutputs h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact proj_smul_of_pointwise_fixed (isClosed_fixed Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => dist_box_average_sq_le_of_disjoint hCommonProjection (fun i => (norm_smul_group (g i) u).le) hN,
    hCommonProjection.tendsto_uniform_barycenter fun i => (norm_smul_group (g i) u).le⟩
theorem mean_sq_subgroup_average_error_le (S : Subgroup RenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (boxAverage (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ norm2 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := fixed_set_closed_subcone (X := X) (S : Set RenamingGroup)
  have hDistZero := dist_proj_le (cone.1.closed_convex_nonempty cone.2) u cone.1.zero
  simp only [box_average_succ_eq_inductive_mean, e]
  refine (avg_dist_sq_runningMean_proj_le (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact hDistZero
theorem finite_stabilizer_proj_approx {Z : SampleDomain → Γ} (hDataZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset CoordSlot) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I' → g • y = y} u) (stabilizerProj Z u) ≤ ε := by
  have cc : ∀ I : Finset CoordSlot, NonemptyClosedConvexSet {y : X | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := fixed_set_closed_subcone (X := X) {g | rename2 g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.closed_convex_nonempty cone.2
  have e : ⋂ I : Finset CoordSlot, {y : X | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I → g • y = y} = {y | Invariant2 Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_proj_iInter cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (isClosed_fixed Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end AuxiliaryTheory.PrimeCoordinates
