module

public import AbcConjecture.Foundations.JetTheory.FrameCones.ShiftExchange
public import AbcConjecture.Foundations.Preliminaries.HadamardSpaces.CentralLevels

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FrameCones
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : FinitaryGLZModPow p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem two_le (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev frm (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : NameSampleSpace → ZMod (p ^ (j + 1)) := form _ ι (fr g l)

theorem unif_frm (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Unif fun ω α => frm ι g (i α) ω := by
  have := (unif_coord (two_le p j) (i.trans ι)).variableMap₃ (rho _ ι g)
  simp only [← rho_coord (two_le p j)]
  exact this
theorem unif_frm_on (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (s : Finset ℕ) : Unif fun ω (l : s) => frm ι g l ω :=
  unif_frm ι g (Function.Embedding.subtype _)
theorem unif_frm_one (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : Unif (frm ι g l) :=
  (unif_pi_iff.1 (unif_frm_on ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem is_frm (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : (frBlk ι g l).GeneratesBlock (frm ι g l) := by
  rw [Blk.GeneratesBlock, frm, ← rho_coord (two_le p j), ker_varMove, is_coord (two_le p j)]
  rfl
theorem renameVar_rho_frm (g' : FinitaryGLZModPow p j) (l : ℕ) : variableMap₂ (rho _ ι g') (frm ι g l) = frm ι (g' * g) l :=
  rho_form ι (two_le p j) g' _
theorem indep_frm (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => frm ι g l ω) fun ω (l : t) => frm ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => coord (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => nm (p ^ (j + 1)) (ι l) : Finset Name) : Set Name) := fun s _ _ e =>
    funext fun l => coord_dependsOn (Finset.mem_image_of_mem (fun l => nm _ (ι l)) l.2) e
  have := (indep_of_disjoint (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (name_inj₂.1 e)).2 h)).variableMap₄ (rho _ ι g)
  simp only [← rho_coord (two_le p j)]
  exact this

theorem fixed_of_off {I : Finset Name} {z : W.M.F} (h : LivesOn I z) (hI : ∀ l, nm (p ^ (j + 1)) (ι l) ∉ I)
    (g : FinitaryGLZModPow p j) : rho _ ι g • z = z :=
  let ⟨d, hd⟩ := (FinitaryGLRing.eventually_in g).exists
  h _ _ (rho_renaming ι (two_le p j) hd) (disjoint_initialNames hI d)
theorem livesOn_of_on (hg : FinitaryGLRing.MemFiniteLevel g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (frBlk ι g l).LivesOnBlock z) :
    LivesOn (nms (p ^ (j + 1)) ι d) z := by
  have := (LivesOn.mono h (Finset.singleton_subset_iff.2 (mem_initialNames.2 ⟨l, hl, rfl⟩))).renaming
    (rho_renaming ι (two_le p j) hg)
  exact smul_inv_smul (rho _ ι g) z ▸ this

def Kept (W : ResData p) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) : Set W.M.F :=
  {z | ∀ l, HCone.Par ((frBlk ι g l).top W) ((frBlk ι g l).neg W) z}
theorem cone_kept : IsCone (Kept W ι g) :=
  ⟨fun _ => par_zero _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (Blk.opp _) (hy l)⟩

theorem ends_fixed {a : Ren} {I : Finset Name} (h : Renaming a.1 I) :
    a • FZ W (CoordinateRestriction₂ I) = FZ W (CoordinateRestriction₂ I) ∧ a • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  ⟨(Blk.top_eq ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (LeveledPartitionParty.F Y)) h.move_fine.1),
    (Blk.neg_congr (B := ⟨a, I⟩) (B' := Blk.names I) h.move_fine.2).trans (one_smul _ _)⟩
theorem g_lev (a : Ren) (n n' : W.M.F) (b : ℝ) : a • lev n n' b = lev (a • n) (a • n') b := by
  rw [lev, g_box, smul_comm, smul_comm a, lev]
theorem rho_theta (g' : FinitaryGLZModPow p j) : rho _ ι g' • Theta W ι g β = Theta W ι (g' * g) β := by
  rw [Theta, renaming_smul_finsetBoxSum]
  refine finsetBoxSum_congr₃ fun l _ => ?_
  rw [g_lev, ← (Blk.top_move _ _).1, ← (Blk.top_move _ _).2, frBlk, frBlk, map_mul]
  rfl
theorem theta_livesOn (hg : FinitaryGLRing.MemFiniteLevel g d) (hβ : β.support ⊆ Finset.range d) :
    LivesOn (nms (p ^ (j + 1)) ι d) (Theta W ι g β) :=
  have cone := (cone_livesOn (X := W.M.F) (nms (p ^ (j + 1)) ι d)).1
  cone.finsetBoxSum₂ fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (livesOn_of_on hg hl' (Blk.on_top _).1)) _
      (cone.smul _ _ (livesOn_of_on hg hl' (Blk.on_top _).2))
theorem exists_flip_theta (W : ResData p) (j d : ℕ) : ∃ τ : Ren, ∀ (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ), FinitaryGLRing.MemFiniteLevel g d →
    β.support ⊆ Finset.range d → τ • Theta W ιE g β = Theta W ιO g β := by
  obtain ⟨τ, comm, move⟩ := exists_flip (two_le p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [Theta, renaming_smul_finsetBoxSum]
  refine finsetBoxSum_congr₃ fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((frBlk ιE g l).move τ).var = (frBlk ιO g l).var := by
    rw [Blk.var, Blk.move, frBlk, comm g hg, Subgroup.coe_mul, Var.move_mul, e]; rfl
  have cov : ((frBlk ιE g l).move τ).cov = (frBlk ιO g l).cov := by
    rw [Blk.cov, Blk.move, frBlk, comm g hg, Subgroup.coe_mul, Var.move_mul, e']; rfl
  rw [g_lev, ← (Blk.top_move _ _).1, ← (Blk.top_move _ _).2, Blk.neg_congr cov, Blk.top, var, ← Blk.top]

variable [W.IsDense]
theorem kept_of_livesOn {I : Finset Name} {z : W.M.F} (h : LivesOn I ((rho _ ι g)⁻¹ • z))
    (hI : ∀ l, nm (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {nm (p ^ (j + 1)) (ι l)}) : z ∈ Kept W ι g := fun l =>
  ((Blk.opp _).keeps_iff z).1 ((hI l).elim
    (fun hl => Blk.keeps_off (h.off (Finset.disjoint_singleton_left.2 hl))) fun hl => Blk.keeps_on (h.mono hl))
theorem kept_of_on {m : ℕ} {z : W.M.F} (h : (frBlk ι g m).LivesOnBlock z) : z ∈ Kept W ι g :=
  kept_of_livesOn h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (name_inj₂.1 (Finset.mem_singleton.1 e)))
theorem kept_of_fix {m : ℕ} {z : W.M.F} (h : Fix (frm ι g m) z) : z ∈ Kept W ι g :=
  kept_of_on (h.on (is_frm ι g m).ge)
theorem kept_of_off {I : Finset Name} {z : W.M.F} (h : LivesOn I z) (hI : ∀ l, nm (p ^ (j + 1)) (ι l) ∉ I)
    (g : FinitaryGLZModPow p j) : z ∈ Kept W ι g :=
  kept_of_livesOn (I := I) (by rwa [← map_inv, fixed_of_off h hI]) fun l => .inl (hI l)

theorem level_lev (l : ℕ) (b : ℝ) : IsLevel (Kept W ι g) (lev ((frBlk ι g l).top W) ((frBlk ι g l).neg W) b)
    fun z => b * ip z ((frBlk ι g l).top W) :=
  IsLevel.lev cone_kept (kept_of_on (Blk.on_top _).1) (kept_of_on (Blk.on_top _).2) (fun _ hz => hz l) b
theorem level_theta (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (β : ℕ →₀ ℝ) : IsLevel (Kept W ι g) (Theta W ι g β)
    fun z => β.sum fun l b => b * ip z ((frBlk ι g l).top W) :=
  IsLevel.isLevel_boxSum cone_kept fun l _ => level_lev l (β l)

omit [W.IsDense] in
theorem theta_zero : Theta W ι g 0 = 0 := finsetBoxSum_empty₃ _
theorem theta_add : Theta W ι g (β + β') = Theta W ι g β ⊞₂ Theta W ι g β' :=
  (level_theta ι g _).unique ((level_theta ι g β).box cone_kept (level_theta ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem theta_smul (c : ℝ≥0) : Theta W ι g ((c : ℝ) • β) = c • Theta W ι g β :=
  (level_theta ι g _).unique ((level_theta ι g β).smul cone_kept c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem theta_single (l : ℕ) (b : ℝ) :
    Theta W ι g (Finsupp.single l b) = lev ((frBlk ι g l).top W) ((frBlk ι g l).neg W) b :=
  (level_theta ι g _).unique (level_lev l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem theta_single_nonneg (l : ℕ) (c : ℝ≥0) : Theta W ι g (Finsupp.single l c) = c • FZ W (frm ι g l) := by
  rw [theta_single, lev, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), HCone.zero_smul,
    box_zero, (is_frm ι g l).top]

theorem theta_ones (s : Finset ℕ) :
    Theta W ι g (∑ l ∈ s, Finsupp.single l 1) = rho _ ι g • FZ W (CoordinateRestriction₂ (s.image fun l => nm (p ^ (j + 1)) (ι l))) ∧
    Theta W ι g (∑ l ∈ s, Finsupp.single l (-1)) = rho _ ι g • negCoordinateFiltration W (s.image fun l => nm (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : FZ W (CoordinateRestriction₂ ∅) = 0 :=
      (varFiltration_congr (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (varFiltration_const ())
    have neg : negCoordinateFiltration W ∅ = 0 := by simpa [Fil.Opp, top] using opp_negCoordinateFiltration (W := W) ∅
    simp [theta_zero, top, neg, g_zero]
  | insert a s ha ih =>
    have hd : Disjoint {nm (p ^ (j + 1)) (ι a)} (s.image fun l => nm (p ^ (j + 1)) (ι l)) := by
      simpa [name_inj₂] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, theta_add, theta_add, ih.1, ih.2, theta_single, theta_single,
      Finset.image_insert, Finset.insert_eq, top_union hd, negCoordinateFiltration_union hd, g_box, g_box, Blk.top_eq]
    simp [lev, frBlk, Blk.neg, Real.toNNReal_of_nonpos]
theorem theta_ones_range (hg : FinitaryGLRing.MemFiniteLevel g d) :
    Theta W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ι d)) ∧
    Theta W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = negCoordinateFiltration W (nms (p ^ (j + 1)) ι d) :=
  have fixed := ends_fixed (W := W) (rho_renaming ι (two_le p j) hg)
  ⟨(theta_ones _).1.trans fixed.1, (theta_ones _).2.trans fixed.2⟩
theorem theta_sum_single_one_eq_varFiltration (s : Finset ℕ) :
    Theta W ι g (∑ l ∈ s, Finsupp.single l 1) = FZ W fun ω (l : s) => frm ι g l ω := by
  have names : FZ W (CoordinateRestriction₂ (s.image fun l => nm (p ^ (j + 1)) (ι l))) =
      FZ W fun ω (l : s) => coord (p ^ (j + 1)) (ι l) ω := by
    refine varFiltration_congr (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      coord_dependsOn (Finset.mem_image_of_mem (fun l => nm _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have same : Setoid.ker (coord (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [is_coord (two_le p j)] at same
    exact congrFun same ⟨_, Finset.mem_singleton_self _⟩
  rw [(theta_ones s).1, names]
  simp only [← rho_coord (two_le p j)]
  exact smul_varFiltration _ (unif_coord (two_le p j) ((Function.Embedding.subtype _).trans ι)).1

end AbcFoundations.JetTheory.FrameCones
