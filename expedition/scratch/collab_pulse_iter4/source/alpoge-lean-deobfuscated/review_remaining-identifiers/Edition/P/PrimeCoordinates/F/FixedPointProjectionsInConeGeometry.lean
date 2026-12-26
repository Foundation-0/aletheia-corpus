/- Reading edition
The finite cone sum folds box addition over a list of indices. On a flat
subcone the permutation lemma lets us move a newly inserted index to the
front, so its value can be added to the old sum. The module also compares
projection norms for closed convex subcones and identifies fixed-point
projections of localized variables using stabilizers.
-/

module

public import P.Analytic.S.SevenModuleAggregateImport

import P.PrimeCoordinates.D.DisjointSupportBarycenterConvergencePart2

import P.PrimeCoordinates.R.RenamingFixedSetsAndProjections

import P.PrimeCoordinates.D.DisjointSwapsAndOutputIndependence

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

theorem IsBoxCone.closed_convex_nonempty {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) : ClosedConvexSet 𝒦 :=
  ⟨hc, MetricCone.convex_of_smul_box_mem h.smul h.box, ⟨0, h.zero⟩⟩

theorem IsBoxCone.closure2 {𝒦 : Set X} (h : IsBoxCone 𝒦) : IsBoxCone (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (MetricCone.continuous_smul2.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => MetricCone.box a b)
    (MetricCone.continuous_box.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem inner_nonneg_closed_subcone (u : X) : IsBoxCone {x | 0 ≤ pairing2 u x} ∧ IsClosed {x | 0 ≤ pairing2 u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (MetricCone.continuous_inner2.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, MetricCone.inner_smul_right2] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [MetricCone.inner_box_left_of_compatible u x y]

theorem subcone_projection_estimates {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ pairing2 z (proj 𝒦 z) = norm2 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, pairing2 z u ≤ pairing2 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, pairing2 z u - norm2 u ^ 2 / 2 ≤ norm2 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ norm2 (proj 𝒦 z) ^ 2 - (2 * pairing2 z u - norm2 u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := MetricCone.inner_proj_cone (IsBoxCone.closed_convex_nonempty h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (CompleteCATZeroSpace.proj 𝒦 z) ^ 2 ≤
      MetricCone.norm2 (CompleteCATZeroSpace.proj 𝒦 z) ^ 2 - (2 * MetricCone.pairing2 z u - MetricCone.norm2 u ^ 2) := fun u hu => by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.inner_comm]; linarith [h₂ u hu]
  exact ⟨CompleteCATZeroSpace.proj_mem (IsBoxCone.closed_convex_nonempty h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (CompleteCATZeroSpace.proj 𝒦 z))], hd⟩

private theorem dist_boxSum_le_mul (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (boxSum u N) (boxSum u' N) ≤ N * δ
  | 0, _ => by simp [show boxSum u 0 = 0 from rfl, show boxSum u' 0 = 0 from rfl]
  | N + 1, h => (MetricCone.dist_box_eq_of_compatible (boxSum u N) (u N) (boxSum u' N) (u' N)).trans <| by
      push_cast
      linarith [dist_boxSum_le_mul u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem dist_foldr_box_le_sum {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr MetricCone.box 0) ((l.map u').foldr MetricCone.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl (dist_foldr_box_le_sum u u' l))

private theorem EquivariantIndependence.proj_eq_of_gram_le {𝒦 : Set X} (hK : IsBoxCone 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, pairing2 z v ≤ pairing2 u v) (hn : norm2 u ^ 2 ≤ pairing2 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := subcone_projection_estimates hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]; linarith [hle _ hp, h₂ u hu, MetricCone.inner_comm (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem EquivariantIndependence.norm_sq_eq_proj_norm_sq_add_dist_sq {𝒦 : Set X} (hK : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm2 z ^ 2 = norm2 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]; linarith [(subcone_projection_estimates hK hc z).2.1]

theorem proj_eq_of_inner_eq_on_subcone {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, pairing2 z u = pairing2 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := subcone_projection_estimates h hc z'
  exact EquivariantIndependence.proj_eq_of_gram_le h hc hp (fun v hWitness => (e v hWitness).trans_le (h₂ v hWitness))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem uniform_barycenter_properties (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), pairing2 (u i) z) / (N + 1) ≤ pairing2 (prefixBarycenter u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (prefixBarycenter u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), norm2 (u i) ^ 2) / (N + 1) - norm2 (prefixBarycenter u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (prefixBarycenter u N) (prefixBarycenter u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, ClosedConvexSet 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → prefixBarycenter u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := inner_barycenter_bounds (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 hClosedConvex hu => CompleteCATZeroSpace.barycenter_mem _ _ u h0 h1 hClosedConvex
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, PrimeCoordinates.prefixBarycenter] using hip.1 z
  · unfold PrimeCoordinates.prefixBarycenter
    set b := CompleteCATZeroSpace.weightedBarycenter (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), pairing2 b (u i) = (N + 1) * norm2 b ^ 2 := by
      simp_rw [inner_comm b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [dist_sq_eq_norm_sq_sub_inner, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := CompleteCATZeroSpace.dist_barycenter_le _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, PrimeCoordinates.prefixBarycenter] using this

theorem sum_inner_le_inner_sum (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, pairing2 z (u i) ≤ pairing2 z
    (boxSum u N) := by
  convert MetricCone.sum_inner_le_inner_sum z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [PrimeCoordinates.boxSum, MetricCone.boxSum, ih]

theorem sum_inner_le_inner_finset_box_sum {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, pairing2 z (u i) ≤ pairing2 z
    (coneSum s u) := by
  suffices ∀ l : List X, (l.map (pairing2 z)).sum ≤ pairing2 z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [inner_zero_right2]
  | cons a l ih => simpa using by linarith [inner_box_left_of_compatible z a (l.foldr (· ⊞₂ ·) 0)]

theorem dist_box_average_le (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (boxAverage u N) (boxAverage u' N) ≤ δ := by
  rw [boxAverage, boxAverage, AuxiliaryTheory.MetricCone.dist_smul_smul2]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (dist_boxSum_le_mul u u' N h)

theorem IsBoxCone.coneSum {𝒦 : Set X} (h : IsBoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    coneSum s u ∈ 𝒦 :=
  RenamingInvariance.foldr_box_mem h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem dist_finset_box_sum_le_sum_dist {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (coneSum s u) (coneSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_le_sum u u' s.toList

theorem finset_box_sum_insert_of_flat {𝒦 : Set X} (h : FlatSubcone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : coneSum (insert a s) u = u a ⊞₂ coneSum s u :=
  RenamingInvariance.foldr_box_add_eq_of_perm h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem eq_zero_of_zsmul_eq_zero {comparisonCone outerSet innerSet : Set X} (h₀ : IsBoxCone comparisonCone) (c₀ : IsClosed comparisonCone) (h₁ : IsBoxCone outerSet)
    (c₁ : IsClosed outerSet)
    (h₂ : IsBoxCone innerSet) (c₂ : IsClosed innerSet) (h : ∀ y ∈ innerSet, proj outerSet y ∈ comparisonCone) (u : X) :
    norm2 (proj outerSet u) ^ 2 + norm2 (proj innerSet u) ^ 2 ≤ norm2 u ^ 2 + norm2 (proj comparisonCone u) ^ 2 := by
  have : dist u (proj comparisonCone u) ^ 2 ≤ dist u (proj outerSet (proj innerSet u)) ^ 2 := by
    gcongr; exact dist_proj_le (IsBoxCone.closed_convex_nonempty h₀ c₀) u (h _ (proj_mem (IsBoxCone.closed_convex_nonempty h₂ c₂) u))
  linarith [dist_proj_sq_le (IsBoxCone.closed_convex_nonempty h₁ c₁) u (proj innerSet u), EquivariantIndependence.norm_sq_eq_proj_norm_sq_add_dist_sq h₀ c₀ u,
    EquivariantIndependence.norm_sq_eq_proj_norm_sq_add_dist_sq h₁ c₁ u, EquivariantIndependence.norm_sq_eq_proj_norm_sq_add_dist_sq h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction RenamingGroup X] {Γ Δ Θ : Type}

def Invariant2 (Z : SampleDomain → Γ) (y : X) : Prop := ∀ g : RenamingGroup, rename2 g Z = Z → g • y = y

def GloballyFixed (y : X) : Prop := ∀ g : RenamingGroup, g • y = y

def SupportedOn (I : Finset CoordSlot) (y : X) : Prop :=
  ∀ (g : RenamingGroup) (I' : Finset CoordSlot), Renaming g.1 I' → Disjoint I I' → g • y = y

def SignedDigitExpansion.On2 (B : SignedDigitExpansion) (y : X) : Prop := SupportedOn B.I (B.g⁻¹ • y)

def FinitelySupported (y : X) : Prop := ∃ I, SupportedOn I y

def FixedByFiniteCoordStabilizer (y : X) : Prop := ∃ I, Invariant2 (restrictTo I) y

def Eqv [Fintype Γ] (x : (SampleDomain → Γ) → X) : Prop := ∀ (g : RenamingGroup)
    (E : SampleDomain → Γ), Uniform2 E → g • x E = x (rename2 g E)

open Classical in
def orbitExtension (E₀ : SampleDomain → Γ) (y : X) (E : SampleDomain → Γ) : X := if h : ∃ g : RenamingGroup, rename2 g E₀ = E then
    h.choose • y else y

theorem Invariant2.mono {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {y : X} (h : Invariant2 Z y) (hDataZ : determinedBy Z Z') : Invariant2 Z' y :=
  fun g hg => h g (funext fun ω => hDataZ _ _ (congrFun hg ω))

theorem Invariant2.smul {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (g : RenamingGroup) : Invariant2 (rename2 g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [rename2, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem GloballyFixed.perm_apply_eq_of_fixes_torsion {y : X} (h : GloballyFixed y) (Z : SampleDomain → Γ) : Invariant2 Z y :=
  fun g _ => h g

theorem Invariant2.fixed_by_finite_coord_stabilizer {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (hDataZ : Loc Z) : FixedByFiniteCoordStabilizer y :=
  hDataZ.imp fun _ hI => Invariant2.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem Invariant2.supported_on_of_depends_on {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) {I : Finset CoordSlot}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) :
    SupportedOn I y :=
  fun g _ hg hd => h g (Renaming.rename_eq_of_disjoint hg hd.symm hDataZ)

theorem Invariant2.on {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) {B : SignedDigitExpansion} (hDataZ : B.refinesBlock Z) : B.On2 y := by
  refine Invariant2.supported_on_of_depends_on (h.smul B.g⁻¹) ?_
  rw [dependsOn_iff_kerOn, ker_rename, AuxiliaryTheory.ConfigPartition.DependsOnlyOn, Setoid.le_def]
  exact fun hab => hDataZ (show AuxiliaryTheory.agreeOn B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem SupportedOn.mono {I J : Finset CoordSlot} {y : X} (h : SupportedOn I y) (hIndexJ : I ⊆ J) : SupportedOn J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left hIndexJ hd)

theorem SupportedOn.swap_action {I I₁ I₂ : Finset CoordSlot} {y : X} (h : SupportedOn (I ∪ I₁) y) {g : RenamingGroup}
    (hg : isInvolutiveSwap g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : SupportedOn (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', hIndexAux2, h₁, h₂⟩ := RenamingInvariance.exists_conj_support_of_swap hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' hIndexAux2
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem agree_off_iff {I : Finset CoordSlot} {a b : SampleDomain} : agreeOff I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold agreeOff; rw [Setoid.ker_def, funext_iff]; simp

private theorem agree_on_iff {I : Finset CoordSlot} {a b : SampleDomain} : agreeOn I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold agreeOn; rw [Setoid.ker_def, funext_iff]; simp

private theorem move_iff_apply {Y Y' : ConfigPartition CoordSlot} {q : Equiv.Perm SampleDomain}
    (h : Y.move q = Y') (a b : SampleDomain) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem agree_off_sdiff (A I : Finset CoordSlot) : agreeOff (A \ I) = agreeOn I ⊓ agreeOff A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, agree_on_iff, agree_off_iff, Finset.mem_sdiff]; grind

private theorem agree_on_of_renaming_image {g : Equiv.Perm SampleDomain} {I' : Finset CoordSlot} (hg : Renaming g I')
    {u v : SampleDomain} (h : agreeOn I' (g u) (g v)) : agreeOn I' u v := by
  let w : SampleDomain := fun n => if n ∈ I' then u n else v n
  have hw := agree_on_iff.1 (hg.2 u w (agree_on_iff.2 fun n hn => by simp [w, hn]))
  have := agree_on_iff.1 h; have := agree_off_iff.1 (hg.1 w); have := agree_off_iff.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact agree_on_iff.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem agree_off_iff_renaming {g : Equiv.Perm SampleDomain} {I I' : Finset CoordSlot}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : SampleDomain) : agreeOff I u v ↔ agreeOff I (g u) (g v) := by
  have := agree_off_iff.1 (hg.1 u); have := agree_off_iff.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [agree_off_iff]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := agree_on_iff.1 (hg.2 u v (agree_on_iff.2 fun n hn => h n (hd' hn))); grind
  · have := agree_on_iff.1 (agree_on_of_renaming_image hg (agree_on_iff.2 fun n hn => h n (hd' hn))); grind

private theorem move_agree_off_of_disjoint {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : ConfigPartition.move (↑g) (agreeOff I) = agreeOff I :=
  Setoid.ext fun ω ω' => (agree_off_iff_renaming hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem renaming_sdiff_of_fixes {k : Equiv.Perm SampleDomain} {J I : Finset CoordSlot} (hk : Renaming k J)
    (hfix : ∀ a, agreeOn I (k a) a) (hoff : ∀ a b, agreeOff I a b → agreeOff I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [agree_off_sdiff]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => agree_on_iff.2 fun n hn => ?_⟩
  let c : SampleDomain := fun m => if m ∈ I then b m else a m
  refine (agree_off_iff.1 (hoff a c (agree_off_iff.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (agree_on_iff.1 (hk.2 c b (agree_on_iff.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases hFactorNeZero6 : m ∈ I
  · simp [c, hFactorNeZero6]
  · simpa [c, hFactorNeZero6] using agree_on_iff.1 hab m (Finset.mem_sdiff.2 ⟨hm, hFactorNeZero6⟩)

private theorem supported_on_smul_of_move {I I' : Finset CoordSlot} {z : X} (hz : SupportedOn I z) {q : RenamingGroup}
    (hMoveAgreement : (agreeOn I).move (q : Equiv.Perm SampleDomain) = agreeOn I')
    (hoff : (agreeOff I).move (q : Equiv.Perm SampleDomain) = agreeOff I') : SupportedOn I' (q • z) := by
  intro h J hh hd
  set k : RenamingGroup := q⁻¹ * h * q
  have hPermCompEq : ∀ a, (q : Equiv.Perm SampleDomain) ((k : Equiv.Perm SampleDomain) a) =
      (h : Equiv.Perm SampleDomain) ((q : Equiv.Perm SampleDomain) a) := fun a => by simp [k]
  have hm := move_agree_off_of_disjoint hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : IsLocalRenaming (k : Equiv.Perm SampleDomain))
  have hk := renaming_sdiff_of_fixes (I := I) hJ₀ (fun a => (move_iff_apply hMoveAgreement _ _).2 (by
      rw [hPermCompEq, agree_on_iff]; exact fun m hm => agree_off_iff.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [move_iff_apply hoff, hPermCompEq, hPermCompEq, ← move_iff_apply hm]
      exact (move_iff_apply hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem SupportedOn.renaming {I : Finset CoordSlot} {y : X} (h : SupportedOn I y) {g : RenamingGroup}
    (hg : Renaming g.1 I) :
    SupportedOn I (g • y) :=
  supported_on_smul_of_move h hg.agreeOn_move.1 hg.agreeOn_move.2

theorem SignedDigitExpansion.On2.finitely_supported {B : SignedDigitExpansion} {y : X} (h : B.On2 y) : FinitelySupported y := by
  obtain ⟨J, hIndexJ⟩ := (B.g.2 : IsLocalRenaming (B.g : Equiv.Perm SampleDomain))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ SupportedOn.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (hIndexJ.mono Finset.subset_union_right)⟩

theorem Invariant2.finitely_supported {Z : SampleDomain → Γ} {y : X} (h : Invariant2 Z y) (hDataZ : Loc Z) : FinitelySupported y :=
  ⟨_, Invariant2.supported_on_of_depends_on h hDataZ.choose_spec⟩

private theorem on_of_data_eq {B B' : SignedDigitExpansion} (hWitness : B.coord3 = B'.coord3) (hc : B.offBlockPartition = B'.offBlockPartition) {y : X}
    (hy : B.On2 y) : B'.On2 y := by
  have e : ∀ Y Y' : ConfigPartition CoordSlot, Y.move (B.g : Equiv.Perm SampleDomain) = Y'.move (B'.g : Equiv.Perm SampleDomain) →
      Y.move ((B'.g⁻¹ * B.g : RenamingGroup) : Equiv.Perm SampleDomain) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, ConfigPartition.move_mul, h, ← ConfigPartition.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [SignedDigitExpansion.On2, mul_smul] using supported_on_smul_of_move hy (e _ _ hWitness) (e _ _ hc)

theorem SignedDigitExpansion.on_iff_of_relations_eq {B B' : SignedDigitExpansion} (h : B.coord3 = B'.coord3) (h' : B.offBlockPartition = B'.offBlockPartition)
    (y : X) : B.On2 y ↔ B'.On2 y :=
  ⟨on_of_data_eq h h', on_of_data_eq h.symm h'.symm⟩

theorem Eqv.perm_apply_eq_of_fixes_torsion [Fintype Γ] {x : (SampleDomain → Γ) → X} (h : Eqv x) {E : SampleDomain → Γ}
    (hE : Uniform2 E) : Invariant2 E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (SampleDomain → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : isBalancedMap f) :
    Eqv fun E : SampleDomain → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (Uniform2.comp hE hf)

theorem orbit_extension_apply_smul {E₀ : SampleDomain → Γ} {y : X} (h : Invariant2 E₀ y) (g : RenamingGroup) : orbitExtension E₀ y
    (rename2 g E₀) = g • y := by
  have hex : ∃ g', rename2 g' E₀ = rename2 g E₀ := ⟨g, rfl⟩
  simp only [orbitExtension, hex, dite_true]
  have hfix : rename2 (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (rename2 g⁻¹) hex.choose_spec).trans
    (show rename2 (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem orbit_extension_eqv_and_base [Fintype Γ] {E₀ : SampleDomain → Γ} {y : X} (h₀ : Uniform2 E₀) (h : Invariant2 E₀ y) :
    Eqv (orbitExtension E₀ y) ∧ orbitExtension E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (orbit_extension_apply_smul h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (Locality.same_law_of_nondegenerate h₀ hE)
  rw [orbit_extension_apply_smul h, show rename2 g (rename2 g' E₀) = rename2 (g * g') E₀ from rfl, orbit_extension_apply_smul h,
    mul_smul]

variable [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

def stabilizerProj (Z : SampleDomain → Γ) (u : X) : X := proj {y | Invariant2 Z y} u

def fixedProj (u : X) : X := proj {y | GloballyFixed y} u

def supportProj (I : Finset CoordSlot) (u : X) : X := proj {y | SupportedOn I y} u

def InFixedPolar (x : X) : Prop := ∀ p : X, GloballyFixed p → pairing2 x p ≤ 0

variable [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]

theorem action_zero (g : RenamingGroup) : g • (0 : X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : X), smul_comm, MetricCone.zero_smul', MetricCone.zero_smul']

theorem smul_box2 (g : RenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, smul_geodesic g x y ⟨by norm_num, by norm_num⟩]

theorem inner_smul_smul2 (g : RenamingGroup) (x y : X) : pairing2 (g • x) (g • y) = pairing2 x y := by
  simp only [pairing2, norm2]
  conv_lhs => rw [← action_zero (X := X) g]
  simp only [_root_.dist_smul]

theorem smul_finset_box_sum (g : RenamingGroup) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • coneSum s u = coneSum s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact action_zero g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box2, ih]

theorem smul_proj_eq_proj_image (g : RenamingGroup) {𝒦 : Set X} (h : ClosedConvexSet 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact CompleteCATZeroSpace.isometry_proj (isometry_smul X g) h u

private theorem smul_mid (g : RenamingGroup) (x y : X) : g • CompleteCATZeroSpace.mid x y = CompleteCATZeroSpace.mid
    (g • x) (g • y) := by
  have hm := CompleteCATZeroSpace.dist_mid_sq_le (g • x) (g • y) (g • CompleteCATZeroSpace.mid x y)
  have hx := CompleteCATZeroSpace.dist_mid_sq_le x y x
  have hy := CompleteCATZeroSpace.dist_mid_sq_le x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • CompleteCATZeroSpace.mid x y) (CompleteCATZeroSpace.mid (g • x) (g • y))])

private theorem smul_image_fixedBy (g : RenamingGroup) (Z : SampleDomain → Γ) :
    (g • · : X → X) '' {y | Invariant2 Z y} = {y | Invariant2 (rename2 g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact Invariant2.smul hx g
  · have h := Invariant2.smul hy g⁻¹
    rwa [show rename2 g⁻¹ (rename2 g Z) = Z from funext fun i => by simp [rename2, Equiv.Perm.inv_def]] at h

theorem fixed_set_closed_subcone (S : Set RenamingGroup) : IsBoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← MetricCone.zero_smul' (0 : X), smul_comm, MetricCone.zero_smul', MetricCone.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [MetricCone.box, smul_comm, smul_mid, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem stabilizer_fixed_closed_subcone (Z : SampleDomain → Γ) : IsBoxCone {y : X | Invariant2 Z y} ∧ IsClosed {y : X | Invariant2 Z y} :=
  fixed_set_closed_subcone fun g => rename2 g Z = Z

theorem globally_fixed_closed_subcone : IsBoxCone {y : X | GloballyFixed y} ∧ IsClosed {y : X | GloballyFixed y} := by
  simpa only [GloballyFixed, Set.mem_univ, forall_const] using fixed_set_closed_subcone (X := X) Set.univ

theorem supported_on_closed_subcone (I : Finset CoordSlot) : IsBoxCone {y : X | SupportedOn I y} ∧ IsClosed
    {y : X | SupportedOn I y} := by
  simpa only [SupportedOn, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    fixed_set_closed_subcone (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem on_closed_subcone (B : SignedDigitExpansion) : IsBoxCone {y : X | B.On2 y} ∧ IsClosed {y : X | B.On2 y} := by
  obtain ⟨hc, hClosed4⟩ := supported_on_closed_subcone (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, hClosed4.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (SupportedOn B.I) (action_zero B.g⁻¹)).mpr hc.zero
  · exact (congrArg (SupportedOn B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (SupportedOn B.I) (smul_box2 B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem smul_stabilizer_proj (g : RenamingGroup) (Z : SampleDomain → Γ) (u : X) : g • stabilizerProj Z u = stabilizerProj (rename2 g Z) (g • u) := by
  have hS : IsBoxCone {y : X | Invariant2 Z y} ∧ IsClosed {y : X | Invariant2 Z y} :=
    fixed_set_closed_subcone {h | rename2 h Z = Z}
  have h := CompleteCATZeroSpace.isometry_proj (isometry_smul X g) (IsBoxCone.closed_convex_nonempty hS.1 hS.2) u
  rwa [smul_image_fixedBy] at h

theorem fixed_proj_invariant_and_fixed (g : RenamingGroup) (u : X) : fixedProj (g • u) = fixedProj u ∧ g • fixedProj u = fixedProj u := by
  obtain ⟨hc, hClosed4⟩ := globally_fixed_closed_subcone (X := X)
  have hfix : g • fixedProj u = fixedProj u := (subcone_projection_estimates hc hClosed4 u).1 g
  have hFixedImageEq : (fun x : X => g • x) '' {y | GloballyFixed y} = {y | GloballyFixed y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show GloballyFixed (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := smul_proj_eq_proj_image g (IsBoxCone.closed_convex_nonempty hc hClosed4) u
  rw [hFixedImageEq] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem stabilizer_proj_eq_of_mutual_dep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : determinedBy Z Z') (h' : determinedBy Z' Z)
    (u : X) : stabilizerProj Z u = stabilizerProj Z' u := by
  unfold stabilizerProj
  congr 1
  exact Set.ext fun _ => ⟨fun hy => Invariant2.mono hy h, fun hy => Invariant2.mono hy h'⟩

theorem stabilizer_proj_const (c : Γ) (u : X) : stabilizerProj (fun _ => c) u = fixedProj u := by
  unfold stabilizerProj fixedProj
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem fixed_polar_iff_fixed_proj_eq_zero (x : X) : InFixedPolar x ↔ fixedProj x = 0 := by
  obtain ⟨hc, hClosed4⟩ := globally_fixed_closed_subcone (X := X)
  obtain ⟨hmem, hPointAux, hle, -⟩ := subcone_projection_estimates hc hClosed4 x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | GloballyFixed y} x = 0 from h0, gram_zero_left4])⟩
  have hsq : norm2 (fixedProj x) ^ 2 = 0 := le_antisymm (hPointAux ▸ hx _ hmem) (sq_nonneg _)
  exact normOf_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem InFixedPolar.g {x : X} (h : InFixedPolar x) (g : RenamingGroup) : InFixedPolar (g • x) := fun p hp =>
  (congrArg (pairing2 (g • x)) (hp g)).symm.trans (inner_smul_smul2 g x p) ▸ h p hp

theorem InFixedPolar.smul {x : X} (h : InFixedPolar x) (c : ℝ≥0) : InFixedPolar (c • x) := fun p hp => by
  rw [inner_smul_left2]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem is_closed_fixed_polar : IsClosed {x : X | InFixedPolar x} := by
  have hSetEqInterHalfspaces : {x : X | InFixedPolar x} = ⋂ p ∈ {p : X | GloballyFixed p}, {x | pairing2 x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [hSetEqInterHalfspaces]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold MetricCone.pairing2 MetricCone.norm2; fun_prop)
    continuous_const

structure DisjointSupportSwaps (I I₁ : Finset CoordSlot) (σ : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot) : Prop where
  disjoint2 : Disjoint I I₁
  swap_action : ∀ i, isInvolutiveSwap (σ i) I₁ (J i)
  remove_basic_tensor : ∀ i, Disjoint (J i) (I ∪ I₁)
  hDisjoint7 : Pairwise fun i i' => Disjoint (J i) (J i')

theorem exists_disjoint_support_swaps {I I₁ : Finset CoordSlot} (h : Disjoint I I₁) (I₀ : Finset CoordSlot) :
    ∃ σ J, DisjointSupportSwaps I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, hIndexJ, hJAux⟩ := RenamingInvariance.exists_pairwise_disjoint_swaps I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (hIndexJ i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), hJAux⟩,
    fun i => (hIndexJ i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def stabilizerAwayFrom (Z : SampleDomain → Γ) (I : Finset CoordSlot) : Subgroup RenamingGroup where
  carrier := {g | rename2 g Z = Z ∧ ∃ I', AuxiliaryTheory.Renaming (g : Equiv.Perm SampleDomain) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show rename2 _ (rename2 _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.one2 ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using RenamingInvariance.rename_inv_rename g Z, I', by simpa using hr.inv2, hd⟩

private theorem closed_convex_set_fixed_points (S : Set RenamingGroup) : ClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  IsBoxCone.closed_convex_nonempty (fixed_set_closed_subcone S).1 (fixed_set_closed_subcone S).2

private theorem proj_fixed_mem_of_orbit_mem (H : Subgroup RenamingGroup) {C : Set X} (hC : ClosedConvexSet C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : RenamingGroup)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have huMemCZero : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : ClosedConvexSet C₀ := by
    refine ClosedConvexSet.iInter2 (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : RenamingGroup) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, huMemCZero⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact smul_geodesic _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have hYFixedByH : ∀ g ∈ H, g • y = y := proj_mem (closed_convex_set_fixed_points H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine eq_proj_of_dist_le hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (proj_mem hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), hYFixedByH g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [proj_eq_self hC₀ huMemCZero] using (lipschitz_proj hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from eq_proj_of_dist_le (closed_convex_set_fixed_points H) hy' hle) ▸
      proj_mem hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem proj_fixed_eq_stabilizerProj (Z : SampleDomain → Γ) (H : Subgroup RenamingGroup) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, rename2 g Z = Z) {K : Finset CoordSlot → Set X}
    (hK : ∀ A, ClosedConvexSet (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : RenamingGroup, rename2 k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = stabilizerProj Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set RenamingGroup), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set RenamingGroup), g • y = y}
  obtain ⟨hClosed4, -⟩ := closedConvex_and_tendsto_proj_iUnion hK hmono u
  have hy : proj F u ∈ _ := proj_fixed_mem_of_orbit_mem H hClosed4 fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (proj_eq_of_subset_of_proj_mem (closed_convex_set_fixed_points {g | rename2 g Z = Z}) (closed_convex_set_fixed_points H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k hk2 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k hk2 A z hz (proj F u) (proj_mem (closed_convex_set_fixed_points H) u)]

private theorem pair_determinedBy_restrictTo (Z : SampleDomain → Γ) {W : SampleDomain → Δ} {I B : Finset CoordSlot}
    (hW : DependsOn W (I : Set CoordSlot)) (hIB : I ⊆ B) : determinedBy (pair2 Z W) (pair2 Z (restrictTo B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem support_proj_eq_stabilizer_proj {I I₁ : Finset CoordSlot} (hd : Disjoint I I₁) {Z : SampleDomain → Γ} {Z₁ : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) (hZOneCondition : DependsOn Z₁ (I₁ : Set CoordSlot)) {u : X}
             (hu : Invariant2 (pair2 Z Z₁) u) :
    supportProj I u = stabilizerProj Z u := by
  have hIndexSet := hd
  refine proj_fixed_eq_stabilizerProj Z (stabilizerAwayFrom Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.rename_eq_of_disjoint hr hd.symm hDataZ, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | Invariant2 (pair2 Z (restrictTo (A \ I))) z})
        (fun A => closed_convex_set_fixed_points {g | rename2 g (pair2 Z (restrictTo (A \ I))) = _})
    (fun A A' hA z hz => Invariant2.mono hz (pair_determinedBy_restrictTo Z
      (Locality.restrict_dependsOn _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨perm, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := Invariant2.smul hu h
    rw [RenamingInvariance.rename_pair, perm] at hfix
    show Invariant2 _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨hIndexSet.symm, hd⟩)]
    exact Invariant2.mono hfix (pair_determinedBy_restrictTo Z (Locality.dependsOn_rename
      (hr.mono Finset.subset_union_right) (hZOneCondition.mono (by simp))) le_rfl)
  obtain ⟨J, hIndexJ⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := exists_involutive_swap_disjoint (A \ I) (I ∪ J)
  have hRenaming := (isInvolutiveSwap.renaming hex).1
  have hUnionDisjointI : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have hRenameAux := Renaming.rename_eq_of_disjoint hRenaming hUnionDisjointI hDataZ
  have hRenameDependsOn : DependsOn (rename2 π (restrictTo (A \ I))) (A' : Set CoordSlot) := by
    simpa using isInvolutiveSwap.depends_on_rename hex (J := ∅) (by simp)
      (by simpa using Locality.restrict_dependsOn (A \ I))
  have hKFixesSmul : k • π • z = π • z := by
    have hfz := Invariant2.smul hz π
    rw [RenamingInvariance.rename_pair, hRenameAux] at hfz
    refine hfz k ?_
    rw [RenamingInvariance.rename_pair, hk, Renaming.rename_eq_of_disjoint hIndexJ
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm hRenameDependsOn]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨hRenameAux, _, hRenaming, hUnionDisjointI⟩, _root_.dist_smul, hKFixesSmul, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem support_proj_empty_eq_fixed_proj {I₁ : Finset CoordSlot} {u : X} (hu : SupportedOn I₁ u) : supportProj ∅ u = fixedProj u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem stabilizer_proj_eq_of_cond_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {E : SampleDomain → Θ} (h : condIndep Z Z' E) (hE : determinedBy E Z) {u : X}
    (hu : Invariant2 Z' u) : stabilizerProj Z u = stabilizerProj E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hIndexSet, hIndexAux, hDependsOnPair⟩ := condIndep.exists_renaming_of_fiberCount_eq h hE hI
  have hT := Locality.restrict_dependsOn I₁
  have hSmulFixedByStabilizer : Invariant2 (pair2 E (restrictTo I₁)) (g • u) := Invariant2.mono (Invariant2.smul hu g) hDependsOnPair
  refine MulAction.injective g ?_
  show g • stabilizerProj Z u = g • stabilizerProj E u
  rw [smul_stabilizer_proj, smul_stabilizer_proj, hIndexAux, RenamingInvariance.rename_eq_of_determinedBy hE hIndexAux,
    ← support_proj_eq_stabilizer_proj hIndexSet hI hT (Invariant2.mono hSmulFixedByStabilizer fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), support_proj_eq_stabilizer_proj hIndexSet (Locality.dependsOn_of_determined hI hE) hT hSmulFixedByStabilizer]

theorem stabilizer_proj_eq_fixed_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {u : X}
    (hu : Invariant2 Z' u) : stabilizerProj Z u = fixedProj u := by
  rw [stabilizer_proj_eq_of_cond_indep (RenamingInvariance.condIndep_unit_of_indep h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem supported_on_closed_convex (I : Finset CoordSlot) : ClosedConvexSet {y : X | SupportedOn I y} :=
  IsBoxCone.closed_convex_nonempty (supported_on_closed_subcone I).1 (supported_on_closed_subcone I).2

theorem restricted_stabilizer_proj_eq {I I₀ : Finset CoordSlot} (hd : Disjoint I I₀) {Z : SampleDomain → Γ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) {u : X}
    (hu : SupportedOn I u) :
    proj {y : X | ∀ (g : RenamingGroup) (I' : Finset CoordSlot), rename2 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      stabilizerProj Z u := by
  have hQ : RenamingInvariance.ConjugationStableOff (fun g _ => rename2 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.rename_eq_of_disjoint hσ hS.symm hDataZ
    have h2 : rename2 σ⁻¹ Z = Z := by simpa [h1] using RenamingInvariance.rename_inv_rename σ Z
    show rename2 σ⁻¹ (rename2 g (rename2 σ Z)) = Z
    rw [h1, hg, h2]
  refine (RenamingInvariance.proj_fixedOutside_eq_empty action_zero hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, hIndexJ⟩ := g.2
  exact h g J hg hIndexJ (Finset.disjoint_empty_right J)

theorem stabilizer_proj_supported_on {I : Finset CoordSlot} {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (I : Set CoordSlot)) (u : X) :
    SupportedOn I (stabilizerProj Z u) := fun g _ hr hd =>
  proj_mem (closed_convex_set_fixed_points {g | rename2 g Z = Z}) u g (Renaming.rename_eq_of_disjoint hr hd.symm hDataZ)

private theorem box_average_succ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u : ℕ → X) (n : ℕ) :
    boxAverage u (n + 1) = CompleteCATZeroSpace.runningMean u n := by
  have h : ∀ n, PrimeCoordinates.boxSum u n = MetricCone.boxSum u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show MetricCone.box _ _ = MetricCone.box _ _; rw [ih]
  rw [MetricCone.inductiveMean_eq_inv_smul_sum, boxAverage, h]
  push_cast
  rfl

private theorem supportProj_smul_eq {σ : RenamingGroup} {I B : Finset CoordSlot} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : supportProj I (σ • u) = supportProj I u := by
  have hL := supported_on_closed_convex (X := X) I
  have hK : (σ • ·) '' {y : X | SupportedOn I y} = {y | SupportedOn I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [supportProj, ← hK, ← smul_proj_eq_proj_image σ hL]
  exact CompleteCATZeroSpace.proj_mem hL u σ B hσ hB

private theorem proj_union_eq_supportProj {I A F : Finset CoordSlot} (hF : Disjoint F (I ∪ A)) {v : X}
    (hWitness : SupportedOn (I ∪ F) v) : CompleteCATZeroSpace.proj {y : X | SupportedOn (I ∪ A) y} v = supportProj I v := by
  have e : ∀ J, {y : X | SupportedOn (I ∪ J) y} = RenamingInvariance.fixedOutside X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr hIndexJ => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, hIndexJ.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have hIndexJ : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [supportProj, ← Finset.union_sdiff_self_eq_union, e, RenamingInvariance.proj_fixedOutside_eq_empty action_zero
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) hWitness hIndexJ, ← e, Finset.union_empty]

private theorem disjointSupport_of_swaps {I I₁ : Finset CoordSlot} {σ : ℕ → RenamingGroup} {J : ℕ → Finset CoordSlot}
    (hC : DisjointSupportSwaps I I₁ σ J) {u : X} (hu : SupportedOn (I ∪ I₁) u) :
    RenamingInvariance.IsSeparatedSupport (fun i => σ i • u) (supportProj I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.disjoint2, (Finset.disjoint_union_right.1 (hC.remove_basic_tensor i)).1.symm⟩
  have hSmulSupported : ∀ i, SupportedOn (I ∪ J i) (σ i • u) := fun i => hu.swap_action (hC.swap_action i) (hdisj i)
  intro M i
  refine ⟨{y | SupportedOn (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, supported_on_closed_convex _,
    fun a y hy => (supported_on_closed_subcone _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (hSmulSupported j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [proj_union_eq_supportProj ?_ (hSmulSupported i),
      supportProj_smul_eq (isInvolutiveSwap.renaming (hC.swap_action i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.remove_basic_tensor i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.hDisjoint7 (Finset.ne_of_mem_erase hj).symm⟩

private theorem norm_from_zero_smul_rename (g : RenamingGroup) (u : X) : norm2 (g • u) = norm2 u := by
  rw [MetricCone.norm2, MetricCone.norm2, ← _root_.dist_smul g u 0, action_zero]

private theorem dist_box_average_sq_le {x : ℕ → X} {p u : X} (hA : RenamingInvariance.IsSeparatedSupport x p)
    (hr : ∀ i, norm2 (x i) ≤ norm2 u) {N : ℕ} (hN : 0 < N) : dist (boxAverage x N) p ^ 2 ≤ norm2 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [box_average_succ]
  push_cast
  exact RenamingInvariance.IsSeparatedSupport.mean2 hA hr n

theorem dist_swap_average_sq_le {I I₁ σ J} (h : DisjointSupportSwaps I I₁ σ J) {u : X} (hu : SupportedOn (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (boxAverage (fun i => σ i • u) N) (supportProj I u) ^ 2 ≤ norm2 u ^ 2 / N :=
  dist_box_average_sq_le (disjointSupport_of_swaps h hu) (fun i => (norm_from_zero_smul_rename _ u).le) hN

structure IndependentCopiesOver (Z : SampleDomain → Γ) (familySeq : ℕ → SampleDomain → Δ) (g : ℕ → RenamingGroup) : Prop where
  keep : ∀ i, rename2 (g i) Z = Z
  move : ∀ i, rename2 (g i) (familySeq 0) = familySeq i
  ind : ∀ i, Indep (familySeq i) (pair2 Z fun ω (l : Fin i) => familySeq l ω)

theorem independent_copy_average_limits {Z : SampleDomain → Γ} {familySeq : ℕ → SampleDomain → Δ} {g} (h : IndependentCopiesOver Z familySeq g) {u : X}
    (hu : Invariant2 (pair2 Z (familySeq 0)) u) :
    (∀ N : ℕ, 0 < N → dist (boxAverage (fun i => g i • u) N) (stabilizerProj Z u) ^ 2 ≤ norm2 u ^ 2 / N) ∧
    Tendsto (prefixBarycenter fun i => g i • u) atTop (𝓝 (stabilizerProj Z u)) := by
  have hx : ∀ j, Invariant2 (pair2 Z (familySeq j)) (g j • u) := fun j => by
    have := Invariant2.smul hu (g j)
    rwa [RenamingInvariance.rename_pair, h.keep j, h.move j] at this
  have hDataZ := stabilizer_fixed_closed_subcone (X := X) Z
  have hp : ∀ i, g i • stabilizerProj Z u = stabilizerProj Z u := fun i =>
    proj_mem (IsBoxCone.closed_convex_nonempty hDataZ.1 hDataZ.2) u (g i) (h.keep i)
  have hA : RenamingInvariance.IsSeparatedSupport (fun i => g i • u) (stabilizerProj Z u) := fun N i => by
    have hV := stabilizer_fixed_closed_subcone (X := X) (RenamingInvariance.outsideOutputs Z familySeq i (N + 1))
    refine ⟨_, IsBoxCone.closed_convex_nonempty hV.1 hV.2, hV.1.smul, fun j hj hji =>
      Invariant2.mono (hx j) (RenamingInvariance.pair_determinedBy_outsideOutputs (by omega) hji), ?_⟩
    have hF : determinedBy Z (RenamingInvariance.outsideOutputs Z familySeq i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := stabilizer_proj_eq_of_cond_indep (RenamingInvariance.condIndep_pair_of_indep_determinedBy
        (RenamingInvariance.indep_outsideOutputs h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := smul_stabilizer_proj (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, norm2 (g i • u) ≤ norm2 u := fun i => (norm_from_zero_smul_rename _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => dist_box_average_sq_le hA hr hN, RenamingInvariance.IsSeparatedSupport.tendsto_uniform_barycenter hA hr⟩

theorem mean_sq_subgroup_average_error_le (S : Subgroup RenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (boxAverage (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ norm2 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : RenamingGroup)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := fixed_set_closed_subcone (X := X) (S : Set RenamingGroup)
  have hn := EquivariantIndependence.norm_sq_eq_proj_norm_sq_add_dist_sq hK.1 hK.2 u
  simp only [box_average_succ, hfix]
  refine (CompleteCATZeroSpace.random_walk_barycenter_fixed_point (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem finite_stabilizer_proj_approx {Z : SampleDomain → Γ} (hDataZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset CoordSlot) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I' → g • y = y} u)
        (stabilizerProj Z u) ≤ ε := by
  set K : Finset CoordSlot → Set X := fun I => {y | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : IsBoxCone (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using fixed_set_closed_subcone (X := X) {g | rename2 g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | Invariant2 Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := tendsto_proj_iInter (fun I => IsBoxCone.closed_convex_nonempty (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end AuxiliaryTheory.PrimeCoordinates
