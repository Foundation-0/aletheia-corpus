module

public import AbcConjecture.Foundations.JetTheory.FrameCones.Frame
import AbcConjecture.Foundations.JetTheory.FrameCones.Fiber

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FrameCones
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {g g' : FinitaryGLZModPow p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem prec_iff : Prec d g β u ↔ LivesOffOddNames p j u ∧
    HCone.Par (FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d))) (negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d)) u ∧
    ∀ σ, ShiftOn (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ Theta W ιO g β) = u ⊞₂ Theta W ιO g β := by
  simp only [Prec, isShift_iff]
  exact and_congr_right fun _ => and_congr_left' ((opp_negCoordinateFiltration _).keeps_iff u)

theorem exists_livesOn_finset_off_oddNames {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, LivesOffOddNames p j (z i)) :
    ∃ I, (∀ i ∈ s, LivesOn I (z i)) ∧ ∀ l, nm (p ^ (j + 1)) (ιO l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem eventually_supp (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, FinitaryGLRing.MemFiniteLevel g d ∧ β.support ⊆ Finset.range d :=
  (FinitaryGLRing.eventually_in g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem prec_move (hg : FinitaryGLRing.MemFiniteLevel g d) (hβ : β.support ⊆ Finset.range d) (hg' : FinitaryGLRing.MemFiniteLevel g' d) (hu : Prec d g β u) :
    Prec d (g' * g) β (rho _ ιE g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prec_iff.1 hu
  have ren := rho_renaming ιE (two_le p j) hg'
  refine prec_iff.2 ⟨⟨I ∪ nms _ ιE d, (on.mono Finset.subset_union_left).renaming
    (ren.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (oddName_notMem_evenNames d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [HCone.Par, ← inner_smul_invariant (rho _ ιE g'), ← inner_smul_invariant (rho _ ιE g') u, (ends_fixed ren).1, (ends_fixed ren).2] at par
  · have both : rho _ ιE g' • u ⊞₂ Theta W ιO (g' * g) β =
        (rho _ ιE g' * rho _ ιO g') • (u ⊞₂ Theta W ιO g β) := by
      have supp : LivesOn (nms (p ^ (j + 1)) ιO d) (Theta W ιO (g' * g) β) := rho_theta (W := W) g' ▸
        (theta_livesOn hg hβ).renaming (rho_renaming ιO (two_le p j) hg')
      rw [g_box, mul_smul, mul_smul, fixed_of_off on off, rho_theta, supp _ _ ren (disjoint_evenNames_oddNames d d).symm]
    rw [both, ← mul_smul, hσ.comm (two_le p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem kept_of_livesOffOddNames (h : LivesOffOddNames p j u) (g : FinitaryGLZModPow p j) : u ∈ Kept W ιO g :=
  let ⟨_, on, off⟩ := h
  kept_of_off on off g
theorem par_of_off {I J : Finset Name} (h : LivesOn I u) (hd : Disjoint J I) :
    HCone.Par (FZ W (CoordinateRestriction₂ J)) (negCoordinateFiltration W J) u :=
  ((opp_negCoordinateFiltration J).keeps_iff u).1 fun t => keepsSub_off (h.off hd t)
theorem prec_of_livesOn (h : LivesOn (nms (p ^ (j + 1)) ιE d) u)
    (fix : ∀ σ, ShiftOn (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ Theta W ιO g β) = u ⊞₂ Theta W ιO g β) :
    Prec d g β u :=
  prec_iff.2 ⟨⟨_, h, oddName_notMem_evenNames d⟩, ((opp_negCoordinateFiltration _).keeps_iff u).1 h.keeps, fix⟩

theorem inner_frame_V_le_of_prec {x : UniformVariablePoint W (j + 1)} {m : ℝ} (hx : Nice x m) (hg : FinitaryGLRing.MemFiniteLevel g d) (hβ : β.support ⊆ Finset.range d)
    (hu : Prec d g β u) : ip (V ιE x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prec_iff.1 hu
  obtain ⟨σ, hσ⟩ := exists_shiftOn (two_le p j) (Finset.range d)
  have level := level_theta (W := W) ιO g β
  have kept := kept_of_off on off g
  have onE : LivesOn (nms _ ιE d) (V ιE x 1 (Finset.range d)) := V_range hx hg ▸ V_livesOn hx.isNormalPoint₂.eqv hg
  have onO : LivesOn (nms _ ιO d) (V ιO x g (Finset.range d)) := V_livesOn hx.isNormalPoint₂.eqv hg
  have onΘ := theta_livesOn (W := W) (ι := ιO) hg hβ
  have h₁ : ip (V ιE x 1 (Finset.range d)) u = ip (σ • V ιE x 1 (Finset.range d)) (u ⊞₂ Theta W ιO g β) := by
    rw [← fix σ hσ, inner_smul_invariant, level.inner_box kept (kept_of_off onE (oddName_notMem_evenNames d) g),
      inner_eq_zero_of_inN_of_livesOn (disjoint_evenNames_oddNames d d) (frameSum_inInvariantPolarCone hx.isNormalPoint₂) onE onΘ, add_zero]
  have h₂ := coneInner_box_superadditive (u ⊞₂ Theta W ιO g β) (σ • V ιE x 1 (Finset.range d)) (FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)))
  rw [shift_V hx hσ, V_range (ι := ιO) hx hg, HCone.Par.inner_box_of_parallel (opp_negCoordinateFiltration _) (par_of_off onO (disjoint_evenNames_oddNames d d))
    (par.box (opp_negCoordinateFiltration _) (par_of_off onΘ (disjoint_evenNames_oddNames d d)))] at h₂
  have h₃ : ip (V ιO x g (Finset.range d)) (u ⊞₂ Theta W ιO g β) = (β.sum fun _ b => b) * m := by
    rw [level.inner_box kept (V_kept hx.isNormalPoint₂.eqv), inner_eq_zero_of_inN_of_livesOn (disjoint_initialNames off d).symm (frameSum_inInvariantPolarCone hx.isNormalPoint₂) onO on, zero_add,
      inner_frame_V_Theta hx hβ]
  rw [h₁, ← h₃, coneInner_comm, coneInner_comm (V ιO x g _)]
  linarith

theorem prec_box (hu : Prec d g β u) (hu' : Prec d g β' u') : Prec d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := prec_iff.1 hu
  obtain ⟨off', par', fix'⟩ := prec_iff.1 hu'
  refine prec_iff.2 ⟨?_, par.box (opp_negCoordinateFiltration _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', on', hI'⟩ := off'
    exact ⟨I ∪ I', (cone_livesOn _).1.box _ (on.mono Finset.subset_union_left) _ (on'.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [theta_add, ← (level_theta ιO g β).box_box cone_kept (level_theta ιO g β') (kept_of_livesOffOddNames off g)
      (kept_of_livesOffOddNames off' g), g_box, fix σ hσ, fix' σ hσ]

theorem prec_smul (hu : Prec d g β u) (c : ℝ≥0) : Prec d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := prec_iff.1 hu
  refine prec_iff.2 ⟨⟨I, (cone_livesOn I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [theta_smul, ← smul_box, smul_comm, fix σ hσ]

theorem prec_bar {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, LivesOffOddNames p j (z i)) (hz : ∀ i ≤ N, Prec d g β (z i)) :
    Prec d g β (bar z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : IsCone 𝒦 ∧ IsClosed 𝒦) => (bar_spec z N).2.2.2 𝒦 (h.1.cconv h.2)
  obtain ⟨I, on, hI⟩ := exists_livesOn_finset_off_oddNames (s := Finset.Iic N) fun i _ => off i
  refine prec_iff.2 ⟨⟨I, mem z (cone_livesOn I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (bar_spec z N).2.2.2 _ (cconv_par (opp_negCoordinateFiltration _)) fun i hi => (prec_iff.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(level_theta ιO g β).bar_box fun i => kept_of_livesOffOddNames (off i) g]
  exact mem _ (cone_fixed {σ}) (fun i hi _ e => e ▸ (prec_iff.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem level_theta_sum {τ : Type} (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    IsLevel (Kept W ι g) (Theta W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * ip z ((frBlk ι g l).top W) :=
  (level_theta ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem prec_fib {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, Prec d g (β v) (z v)) (s) : Prec d g (∑ v ∈ C, β v) (hR p C z s) := by
  obtain ⟨I, on, hI⟩ := exists_livesOn_finset_off_oddNames fun v hv => (hz v hv).1
  refine prec_iff.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (rationalNodeFiber_ite_box_level (opp_negCoordinateFiltration _) fun v hv => (prec_iff.1 (hz v hv)).2.1).1, fun σ hσ => ?_⟩
  · rw [smul_rationalNodeFiber]
    exact rationalNodeFiber_congr_labels fun v hv => on v hv a I' ha hd
  · rw [← rationalNodeFiber_box_sum_levels cone_kept (fun v hv => kept_of_off (on v hv) hI g) (fun v => level_theta ιO g (β v))
      (level_theta_sum ιO g C β), smul_rationalNodeFiber]
    exact rationalNodeFiber_congr_labels fun v hv => (prec_iff.1 (hz v hv)).2.2 σ hσ

theorem prec_zero_of_livesOffEvenAndOddNames (h : LivesOffEvenAndOddNames p j u) : Prec d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine prec_iff.2 ⟨⟨I, on, fun l => off _⟩, par_of_off on (disjoint_initialNames (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [theta_zero, box_zero]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := mem_both.1 hn <;> exact off _

theorem prec_pt (hg : FinitaryGLRing.MemFiniteLevel g d) {i : ℕ} (hi : i < d) {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : ShiftLe x fun E => ϱ • FZ W E) : Prec d g (Finsupp.single i ϱ) (x (frm ιE g i)) := by
  have depE := form_dependsOn ιE (hg.2 i hi)
  have unif : Unif (pair (frm ιE g i) (frm ιO g i)) := unif_pair_iff.2 ⟨unif_frm_one ιE g i, unif_frm_one ιO g i,
    indep_of_disjoint depE (form_dependsOn ιO (hg.2 i hi)) (disjoint_evenNames_oddNames d d)⟩
  refine prec_of_livesOn ((hx.fix (unif_frm_one ιE g i)).livesOn depE) fun σ hσ => ?_
  rw [theta_single_nonneg, g_box, hx _ _ (unif_frm_one ιE g i), smul_comm, smul_varFiltration _ (unif_frm_one ιO g i).1,
    hσ.varMove_shift_form_even (hg.2 i hi), hσ.varMove_shift_form_odd (hg.2 i hi)]
  exact hle _ _ unif

theorem prec_theta (hg : FinitaryGLRing.MemFiniteLevel g d) (hβ : β.support ⊆ Finset.range d) : Prec d g β (Theta W ιE g β) := by
  have add : ∀ a b, Prec d g a (Theta W ιE g a) → Prec d g b (Theta W ιE g b) →
      Prec d g (a + b) (Theta W ιE g (a + b)) := fun a b ha hb => theta_add (W := W) ▸ prec_box ha hb
  have zero : Prec d g 0 (Theta W ιE g 0) :=
    prec_zero_of_livesOffEvenAndOddNames ⟨∅, fun a _ _ _ => by rw [theta_zero, g_zero], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, Prec d g (Finsupp.single l c) (Theta W ιE g (Finsupp.single l c)) := fun l hl c => by
    rw [theta_single_nonneg]
    exact prec_pt hg hl (x := fun E => c • FZ W E) (fun a E hE => by rw [smul_comm, smul_varFiltration a hE.1]) (varFiltration_le_self.smul c)
  have neg : Prec d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (Theta W ιE g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(theta_ones_range hg).2]
    refine prec_of_livesOn (by simpa [Blk.LivesOnBlock, Blk.neg, Blk.names] using (Blk.names _).on_top.2) fun σ hσ => ?_
    rw [(theta_ones_range hg).2, ← negCoordinateFiltration_union (disjoint_evenNames_oddNames d d)]
    exact (ends_fixed hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => Prec d g a (Theta W ιE g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (theta_smul (W := W) c ▸ prec_smul neg c)

end AbcFoundations.JetTheory.FrameCones
