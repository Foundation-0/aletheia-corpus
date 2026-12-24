/- Reading edition
Studies families indexed by the projective line approximated by saturated graded families,
proving pullback compatibility, common approximation levels, constant values,
completeness, and cofinite-limit comparison results.
-/

module
public import P.Auxiliary.A.ApproximableFamiliesOverProjectiveLine
import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace SupremumConstruction
open ValuedLattice
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}
private theorem projective_coordinates_ne_zero2 (s : OnePoint K) : point2 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [point2]

theorem pull_at_succ (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [SaturatedFamily.at]
  rw [𝔟.up_add_eq_up_comp Λ _ (projective_coordinates_ne_zero2 _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [point2, FrobeniusData.onePointInverseIterate, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem controlled_approx_pull_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε) :
    ControlledApprox Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_degree_eq Λ).2.1.2 h.1, fun s => by rw [pull_at_succ]; exact h.2 s⟩

theorem controlledApprox_of_le_level {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ControlledApprox Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, ControlledApprox Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, hInductionWitness⟩ := ih; exact ⟨_, controlled_approx_pull_succ hInductionWitness⟩

theorem exists_common_controlledApprox (x y : ApproximableFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, ControlledApprox Λ x.1 f 𝔞 ε ∧ ControlledApprox Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨approxA, ha'⟩, ⟨approxB, hb'⟩⟩ :=
    And.intro (controlledApprox_of_le_level ha (le_max_left f g)) (controlledApprox_of_le_level hb (le_max_right f g))
  exact ⟨_, approxA, approxB, ha', hb'⟩

theorem val_at_eq_growthRate (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.growthRate := 𝔟.dim_eval_eq_growthRate (projective_coordinates_ne_zero2 _)
theorem val_apply2 (x : ApproximableFamily Λ M) (s : OnePoint K) : val (x.1 s) = x.growthRate := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_val_sub_le_valDist (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_val_sub_le_valDist (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [val_at_eq_growthRate] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem uniformlyApproximable_of_approx {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : ApproximableFamily Λ M, ∀ s, dist2 (g s) (c.1 s) ≤ ε) :
    UniformlyApproximable Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, hApproxSpec⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, hApproxSpec.1, fun s => (valDist_triangle _ (c.1 s) _).trans (by linarith [hc s, hApproxSpec.2 s])⟩
theorem exists_limit_of_uniform_dist_bound (c : ℕ → ApproximableFamily Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, dist2 ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : ApproximableFamily Λ M, ∀ n s, dist2 (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => exists_limit_of_cauchy (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, dist2 (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (valDist_triangle (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [valDist_comm (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, uniformlyApproximable_of_approx fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b a' b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  linarith [dist_sup_inf_le_add a b a' b', valDist_nonneg (a ⊔ a') (b ⊔ b')]
theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b a' b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  linarith [dist_sup_inf_le_add a b a' b', valDist_nonneg (a ⊓ a') (b ⊓ b')]

theorem tendsto_root_cofinite (f : ℕ) : Tendsto (Λ.onePointInverseIterate f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem tendsto_val_inf_at {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.inf2 𝔟).growthRate) :=
  (SaturatedFamily.tendsto_val_inf_apply ha hb).comp (tendsto_root_cofinite f)

theorem le_val_inf_of_eventually (x y : ApproximableFamily Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_controlledApprox x y (show 0 < ε / 4 by positivity)
  have hInfValError : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (abs_val_sub_le_valDist _ _).trans ((dist_inf_le_add _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.inf2 𝔟).growthRate := ge_of_tendsto (tendsto_val_inf_at (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (hInfValError t)).2])
  have hs : (𝔞.inf2 𝔟).growthRate ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedFamily.scaled_inter_rank_le_val_inf 𝔞 𝔟 (projective_coordinates_ne_zero2 _)
  linarith [(abs_le.1 (hInfValError s)).1]

theorem rel_le_of_eventually (x y : ApproximableFamily Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.growthRate - val (x.1 t ⊓ y.1 t) := fun t => by rw [ValuedLattice.rel, val_apply2]
  have := le_val_inf_of_eventually x y (c := x.growthRate - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem dist_le_of_eventually (x y : ApproximableFamily Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, dist2 (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : dist2 (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, dist2 (x.1 t) (y.1 t) = x.growthRate + y.growthRate - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [dist_eq_val_sub_two_inf, val_apply2, val_apply2]
  have := le_val_inf_of_eventually x y (c := (x.growthRate + y.growthRate - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem le_of_tendsto_rel_zero {x y : ApproximableFamily Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    rel_le_of_eventually x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem exists_limit_of_approx {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : ApproximableFamily Λ M, ∀ᶠ s in cofinite, dist2 (c.1 s) (g s) ≤ ε) :
    ∃ c : ApproximableFamily Λ M, Tendsto (fun s => dist2 (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := exists_limit_of_uniform_dist_bound c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact dist_le_of_eventually _ _ (((hc m).and (hc n)).mono fun t ht =>
      (valDist_triangle _ (g t) _).trans (by rw [valDist_comm (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (valDist_nonneg _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : dist2 (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [valDist_triangle (b.1 s) ((c n).1 s) (g s)]

end SupremumConstruction
end LocalModels
end AuxiliaryTheory
