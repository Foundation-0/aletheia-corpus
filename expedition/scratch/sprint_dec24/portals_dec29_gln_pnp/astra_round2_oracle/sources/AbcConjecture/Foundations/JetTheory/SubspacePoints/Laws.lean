module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.Products

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j d : ℕ}

namespace SubspacePoints
theorem nm_iotaE_ne_nm_iotaO (q l l' : ℕ) : nm q (ιE l) ≠ nm q (ιO l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem odd_notMem {q : ℕ} (l : ℕ) : nm q (ιO l) ∉ nms q ιE d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  nm_iotaE_ne_nm_iotaO q l' l e
omit [Fact p.Prime] in
theorem shift_form {σ : Ren} (hσ : IsShift p j d σ) {a : AA p j} (ha : a.support ⊆ Finset.range d) :
    variableMap₂ σ (fE a) = (fun ω => fE a ω + form _ ιO a ω) ∧ variableMap₂ σ (form _ ιO a) = form _ ιO a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem indep_name {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (fE (eA a : AA p j)) (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE t)) :=
  indep_of_disjoint (form_dependsOn_nameSet ιE (s := {a}) Finsupp.support_single_subset) (dependsOn_coordinateRestriction₅ _)
    (disjoint_nameSet (by simpa using ha))
theorem exists_ind (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) {g : FinitaryGLZModPow p j}
omit h hG in
theorem prec_of_livesOn {β : ℕ →₀ ℝ} {u : W.M.F} (hu : LivesOn (nms (p ^ (j + 1)) ιE d) u)
    (hσ : ∀ σ, IsShift p j d σ → σ • (u ⊞₂ Theta W ιO g β) = u ⊞₂ Theta W ιO g β) : Prec d g β u :=
  ⟨⟨_, hu, odd_notMem⟩, hu.keeps, hσ⟩
include h hG
theorem prec_pt (hg : FinitaryGLRing.MemFiniteLevel g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    Prec d g (Finsupp.single i 1) (pt G c (fE (fr g i))) ∧
      ip (StandardFrameSum G d) (pt G c (fE (fr g i))) = ip (StandardFrameSum G d) (Theta W ιE g (Finsupp.single i 1)) := by
  have theta : ∀ ι, Theta W ι g (Finsupp.single i 1) = FZ W (form _ ι (fr g i)) := fun ι => by
    rw [theta_ind ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], finsetBoxSum_singleton]
  have u := unif_frameVector g i
  have u' := unif_form_fr ιO g i
  have dep := fun ι => form_dependsOn ι (hg.2 i hi)
  refine ⟨prec_of_livesOn ((pt_mem h hG u).2.livesOn (dep ιE)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (fE (fr g i)) (form _ ιO (fr g i)) := indep_of_disjoint (dep ιE) (dep ιO)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact odd_notMem l')
    rw [theta, g_box, (isNormalPoint_pt h hG).eqv σ _ u, smul_varFiltration σ u'.1, (shift_form hσ (hg.2 i hi)).1,
      (shift_form hσ (hg.2 i hi)).2]
    exact pt_le_F h hG _ _ (unif_pair_iff.2 ⟨u, u', ind⟩)
  · have prod := fun y => inner_box_finsetBoxSum_point (Z := fun i => fE (fr g i)) (indep_fr g (Finset.range d))
      (fun i _ => pt_mem (c := i ∈ (∅ : Finset ℕ)) h hG (unif_frameVector g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, Vd_eq_framePoint_empty h hG hg, zFr_eq, (prod _ (polarSumPair_point h hG u)).1, (prod _ (polarSumPair_varFiltration u (pt_mem h hG u))).1,
      inner_point_point h hG u, inner_pt_FZ_of_unif h hG u]
    simp
theorem prec_finsetBoxSum (hg : FinitaryGLRing.MemFiniteLevel g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : Prec d g β (finsetBoxSum s fun i => pt G (c i) (fE (fr g i))) ∧
      ip (StandardFrameSum G d) (finsetBoxSum s fun i => pt G (c i) (fE (fr g i))) = ip (StandardFrameSum G d) (Theta W ιE g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [theta_ind ιE g hβ, finsetBoxSum_empty₂, finsetBoxSum_empty₂]
    refine ⟨prec_of_livesOn (cone_livesOn _).1.zero fun σ _ => ?_, rfl⟩
    rw [theta_ind ιO g hβ, finsetBoxSum_empty₂, box_zero, g_zero]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := exists_ind s
    have hs' := (Finset.subset_insert a s).trans hs
    have had := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := prec_pt h hG hg (Finset.mem_range.1 had) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := prec_box h hG hg (Finsupp.support_single_subset.trans (by simpa using had)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(flatOn_pt h hG g _ c).insert ha, e]
    exact ⟨this.1, this.2.1⟩
theorem prec_subspacePoint {Bs : Submodule (ZMod p) (Vec p)} (hB : Bs ≤ SubspaceAtIndex p d) (hg : FinitaryGLRing.MemFiniteLevel g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    Prec d' g β (zB G Bs d) ∧ ip (StandardFrameSum G d') (zB G Bs d) = ip (StandardFrameSum G d') (Theta W ιE g β) := by
  obtain ⟨k, s, ha⟩ := exists_adapted (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, Theta W ι g β = Theta W ι k β := fun ι => by
    rw [theta_ind ι g hβ', theta_ind ι k hβ', ← top_frame ι hg, ← top_frame ι ha.1]
  rw [subspacePoint_eq_of_adapted h hG ha, Prec, theta, theta]
  exact prec_finsetBoxSum h hG (in_mono ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end SubspacePoints
open SubspacePoints

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {Bs Bs' : Submodule (ZMod p) (Vec p)}
include h hG
theorem prec_subspacePoint_and_inner_eq_Theta (hB : Bs ≤ SubspaceAtIndex p d) {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    Prec d g β (zB G Bs d) ∧ ip (StandardFrameSum G d) (zB G Bs d) = ip (StandardFrameSum G d) (Theta W ιE g β) :=
  prec_subspacePoint h hG hB hg hβ le_rfl
theorem inner_Vd_subspacePoint_box (hB : Bs ≤ SubspaceAtIndex p d) (hB' : Bs' ≤ SubspaceAtIndex p d) :
    ip (StandardFrameSum G d) (zB G Bs d ⊞₂ zB G Bs' d) = ip (StandardFrameSum G d) (zB G Bs d) + ip (StandardFrameSum G d) (zB G Bs' d) := by
  obtain ⟨β, supp, hβ⟩ := exists_ind (Finset.range d)
  obtain ⟨p₁, i₁⟩ := prec_subspacePoint_and_inner_eq_Theta h hG hB (in_one d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := prec_subspacePoint_and_inner_eq_Theta h hG hB' (in_one d) β (by simpa using hβ)
  exact (prec_box h hG (in_one d) supp supp p₁ p₂ i₁ i₂).2.2

theorem adm_subspacePoint {d₀ : ℕ} (hB : Bs ≤ SubspaceAtIndex p d₀) : Adm (StandardFrameSum G) (zB G Bs) := by
  refine adm_of_law (y := zB G Bs d₀) (y' := StandardFrameSum G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (Ad_mono hd)
    have mem := pt_mem (c := False) h hG (unif_frameVector 1 d)
    rw [pt_neg G not_false] at mem
    have zero : ∀ y : W.M.F, Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) y → ip (G.up (j + 1) (fE (eA d))) y = 0 :=
      fun y => N_var (indep_name Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (subspacePoint_inN_fix_inner_nonneg h hG hd').2.1
    have f₂ := (subspacePoint_inN_fix_inner_nonneg h hG (bot_le (a := SubspaceAtIndex p d))).2.1
    rw [← ih, ← subspacePoint_bot h hG, ← subspacePoint_bot h hG, subspacePoint_succ h hG hd', subspacePoint_succ h hG bot_le]
    refine rig_diffLaw _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((cone_fix _).1.box _ f₁ _ f₂), add_zero]
theorem adm_erase (g : FinitaryGLZModPow p j) (i : ℕ) : Adm (StandardFrameSum G) fun d => FrameBlockSum G g ((Finset.range d).erase i) := by
  refine adm_of_law (y := 0) (y' := G.up (j + 1) (fE (fr g i))) ?_
  filter_upwards [FinitaryGLRing.eventually_in g, eventually_gt_atTop i] with d hg hi
  rw [Vd_eq_framePoint_empty h hG hg, zFr_eq, (flatOn_pt h hG g _ _).erase (Finset.mem_range.2 hi),
    ← rig_diffLaw (FrameBlockSum G g ((Finset.range d).erase i)) 0 _ (by simp), zero_box]
  rfl

end AbcFoundations.JetTheory
