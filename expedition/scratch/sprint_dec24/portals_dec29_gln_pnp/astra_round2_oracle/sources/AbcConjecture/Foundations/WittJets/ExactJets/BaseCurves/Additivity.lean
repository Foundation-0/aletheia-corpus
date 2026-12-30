module
public import AbcConjecture.Foundations.WittJets.ExactJets.TileCurves
public import AbcConjecture.Foundations.WittJets.ExactJets.JetProjection
public import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves.ThreeNodeCurves

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.BaseCurves
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime]

section Profiles
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem profileInner_comm₂ (γ γ' : ℝ → ℝ≥0) : profileInnerProduct p γ γ' = profileInnerProduct p γ' γ := by simp only [profileInnerProduct, mul_comm]
theorem profileInner_zero_right (γ : ℝ → ℝ≥0) : profileInnerProduct p γ 0 = 0 := by simp [profileInnerProduct]
theorem profileInner_sum_right₂ {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (hf : ∀ i ∈ s, IsWindowProfile p (f i)) :
    profileInnerProduct p γ (∑ i ∈ s, f i) = ∑ i ∈ s, profileInnerProduct p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [profileInner_zero_right]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsWindowProfile p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, profileInner_add (hf a (Finset.mem_insert_self a s)).1 (IsWindowProfile.sum hs).1 hγ.1,
      ih hs]

abbrev tile (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem half_le_lo (h : JetTheory.Par p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.η4, h.l2]
theorem profileInner_tile_self (h : JetTheory.Par p η l) : profileInnerProduct p (tile η l) (tile η l) = lo η l ^ 2 * wd η := by
  have lo0 : 0 ≤ lo η l := by linarith [half_le_lo h, h.l2]
  rw [← h.integral_windowIndicator_moments.1, ← MeasureTheory.integral_const_mul, profileInnerProduct]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ, lo0, pow_two]
theorem profileInner_tile_tile_eq_zero {l' : ℝ} (h : hi η l ≤ lo η l') : profileInnerProduct p (tile η l) (tile η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ win η l
  · simp [windowIndicator, show μ ∉ win η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [windowIndicator, hμ]
theorem profileInner_sum_tiles {Λ : Finset ℝ} (h : WindowJets.Wins p η Λ) (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) :
    profileInnerProduct p (∑ l ∈ Λ, tile η l) (∑ l ∈ Λ, tile η l) = ∑ l ∈ Λ, profileInnerProduct p (tile η l) (tile η l) := by
  have pf : ∀ l ∈ Λ, IsWindowProfile p (tile η l) := fun l hl => (profile_oneA (hI l hl)).smul _
  rw [profileInner_sum_right₂ (IsWindowProfile.sum pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [profileInner_comm₂, profileInner_sum_right₂ (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [profileInner_comm₂, profileInner_tile_tile_eq_zero (h.disj l' hl' l hl lt)]
  · exact profileInner_tile_tile_eq_zero (h.disj l hl l' hl' lt)
theorem tile_le_gam {U : Set ℝ} (h : win η l ⊆ U) : tile η l ≤ gam U := fun μ => by
  by_cases hμ : μ ∈ win η l
  · simpa [windowIndicator, gam, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]
theorem tile_err (h : JetTheory.Par p η l) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * wd η) ≤ 4 * t * profileInnerProduct p (tile η l) (tile η l) ∧
      2 * (η * l) ^ 2 * wd η ≤ 8 * t * profileInnerProduct p (tile η l) (tile η l) := by
  have η0 := h.η0
  have wd0 : 0 ≤ wd η := by linarith [h.wd_le.1]
  have half := half_le_lo h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.l2])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.l2]
  rw [profileInner_tile_self h]
  have low : η / 2 ≤ lo η l ^ 2 * wd η := h.wd_le.1.trans (le_mul_of_one_le_left wd0 one)
  have err : 2 * (η * l) ^ 2 * wd η ≤ 8 * η ^ 2 * (lo η l ^ 2 * wd η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) wd0)]
  generalize lo η l ^ 2 * wd η = P at low err
  have P0 : 0 ≤ P := by linarith
  have ηt : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) η0.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.η4]
end Profiles

variable {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem exists_plane {A B : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair A B)) : ∃ ℒ : Set W.M.F, FlatCone ℒ ∧
    (∀ {γ j}, IsWindowProfile p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, IsWindowProfile p γ → IsWindowProfile p γ' → j ≤ n → j' ≤ n → ip (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : Unif fun ω α => ![A, B] α ω := by
    convert hE.comp (balanced_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, orth⟩ := S.exists_many two
  have gen : ∀ {γ j} (E : NameSampleSpace → ZMod (p ^ n)), IsWindowProfile p γ → j ≤ n → Cone (S.gens n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => orth 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem G_box_add (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif (pair A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := exists_plane S hE
  obtain ⟨hA, hB, -⟩ := unif_pair_iff.1 hE
  rw [S.G_add hγ hγ' hj hA, S.G_add hγ hγ' hj' hB,
    flat.box_box_comm (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem inner_jet_nonneg_of_inPlus (hγ : IsWindowProfile p γ) {j : ℕ} (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) {u : W.M.F}
    (hu : InPlus u) : 0 ≤ ip u (S.G γ n j E) :=
  (inner_nonneg_of_le_self (S.isNormalPoint_exactJet hγ hj) (S.G_le hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (coneInner_comm _ _)

variable {m : ℕ} {X Y : NameSampleSpace → ZMod (p ^ (m + 1))}

abbrev zA (γ : ℝ → ℝ≥0) (X Y : NameSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (Kb p) → W.M.F :=
  tileLabelsMiddleSum (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev zB (γ : ℝ → ℝ≥0) (X Y : NameSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (Kb p) → W.M.F :=
  tileLabelsFirstSum (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev vF (γ : ℝ → ℝ≥0) (X Y : NameSampleSpace → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  fibV (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : Unif (pair X Y))
include hE

omit [W.IsDense] in
theorem unif_add : Unif (pair (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using WindowJets.unif_shear_one hE 1

theorem firstLabels_add (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (v) : zA S (γ + γ') X Y v = zA S γ X Y v ⊞₂ zA S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := unif_pair_iff.1 hE
  simp only [zA, tileLabelsMiddleSum]
  rw [← labelsAtZeroOneInfty_box, G_box_add S hγ hγ' le_rfl m.le_succ (unif_add hE), S.G_add hγ hγ' le_rfl hX,
    S.G_add hγ hγ' le_rfl hY]
theorem zB_add_profile (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (v) : zB S (γ + γ') X Y v = zB S γ X Y v ⊞₂ zB S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := unif_pair_iff.1 (unif_add hE)
  simp only [zB, tileLabelsFirstSum]
  rw [← labelsAtZeroOneInfty_box, G_box_add S hγ hγ' le_rfl m.le_succ hE, S.G_add hγ hγ' le_rfl hS, S.G_add hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem labels_prop {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, Unif E → FunOf E (pair X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (zA S γ X Y v) ∧ P (zB S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := unif_pair_iff.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (unif_pair_iff.1 (unif_add hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨labelsAtZeroOneInfty_prop x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, labelsAtZeroOneInfty_prop (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem labels_fix (hγ : IsWindowProfile p γ) (v) : Fix (pair X Y) (zA S γ X Y v) ∧ Fix (pair X Y) (zB S γ X Y v) :=
  labels_prop S hE (fun x y hx hy => (cone_fix _).1.box x hx y hy)
    (fun _ hj _ hE' fn => ((S.isNormalPoint_exactJet hγ hj).eqv.fix hE').mono fn) v
theorem labels_pos (hγ : IsWindowProfile p γ) {u : W.M.F} (hu : InPlus u) (v) :
    0 ≤ ip u (zA S γ X Y v) ∧ 0 ≤ ip u (zB S γ X Y v) :=
  labels_prop S hE (P := fun x => 0 ≤ ip u x) (fun x y hx hy => (add_nonneg hx hy).trans (coneInner_box_superadditive u x y))
    (fun _ hj _ hE' _ => inner_jet_nonneg_of_inPlus S hγ hj hE' hu) v

theorem norm_sq_le_inner_of_profile_le (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (le : γ ≤ γ') :
    nrm (hC p (nodes3 p) (zA S γ X Y)) ^ 2 ≤ ip (hC p (nodes3 p) (zA S γ X Y)) (hC p (nodes3 p) (zA S γ' X Y)) ∧
    nrm (hC p (nodes3 p) (zB S γ X Y)) ^ 2 ≤ ip (hC p (nodes3 p) (zB S γ X Y)) (hC p (nodes3 p) (zB S γ' X Y)) := by
  have rest : IsWindowProfile p (γ' - γ) := hγ'.sub hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine norm_sq_curve_le_inner_curve p (r := zA S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← firstLabels_add S hE hγ rest, ← split]
    · exact ((labels_pos S hE rest ((fix_hInf (fun v _ => (labels_fix S hE hγ v).1) s).inPlus hE.1) v).1).trans_eq
        (coneInner_comm _ _)
  · refine norm_sq_curve_le_inner_curve p (r := zB S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← zB_add_profile S hE hγ rest, ← split]
    · exact ((labels_pos S hE rest ((fix_hInf (fun v _ => (labels_fix S hE hγ v).2) s).inPlus hE.1) v).2).trans_eq
        (coneInner_comm _ _)

theorem inner_vF_eq_mul_profileInner (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (s : ZMod p) :
    ip (vF S γ X Y s) (vF S γ' X Y s) = (8 * m + 5) * profileInnerProduct p γ γ' := by
  have hE' := WindowJets.unif_shear_one hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, IsWindowProfile p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.sh_pow (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, orth⟩ := exists_plane S hE'
  obtain ⟨hA, hY, -⟩ := unif_pair_iff.1 hE'
  simp only [vF, fibV]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, IsWindowProfile p γ → ip z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * ip z (S.G γ (m + 1) (m + 1) A) +
        ip z (S.G γ (m + 1) (m + 1) Y) + ip z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', coneInner_comm _ (S.G γ' _ _ A),
    coneInner_comm _ (S.G γ' _ (m + 1) Y), coneInner_comm _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, orth hγ' hγ le_rfl le_rfl, orth hγ' hγ le_rfl m.le_succ,
    coneInner_comm (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), coneInner_comm (S.G γ' _ m Y) (S.G γ _ _ A), orth hγ hγ' le_rfl le_rfl,
    orth hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, profileInner_comm₂ γ' γ]
  push_cast
  ring

theorem norm_sq_baseFiber (hγ : IsWindowProfile p γ) (s : ZMod p) : nrm (vF S γ X Y s) ^ 2 = (8 * m + 5) * profileInnerProduct p γ γ := by
  rw [← coneInner_self, inner_vF_eq_mul_profileInner S hE hγ hγ]
theorem dist_sq_baseFiber (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (s : ZMod p) :
    dist (vF S γ X Y s) (vF S γ' X Y s) ^ 2 = (8 * m + 5) * profileLogSqDist p γ γ' := by
  rw [dist_sq_eq, norm_sq_baseFiber S hE hγ, norm_sq_baseFiber S hE hγ', inner_vF_eq_mul_profileInner S hE hγ hγ', profileLogSqDist_eq hγ.1 hγ'.1]
  ring
theorem baseFiber_add (hγ : IsWindowProfile p γ) (hγ' : IsWindowProfile p γ') (s : ZMod p) :
    vF S (γ + γ') X Y s = vF S γ X Y s ⊞₂ vF S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : nrm (vF S γ X Y s ⊞₂ vF S γ' X Y s) ^ 2 = (8 * m + 5) * profileInnerProduct p (γ + γ') (γ + γ') := by
    rw [nrm_box_sq, norm_sq_baseFiber S hE hγ, norm_sq_baseFiber S hE hγ', inner_vF_eq_mul_profileInner S hE hγ hγ', profileInner_add hγ.1 hγ'.1 sum.1,
      profileInner_comm₂ (γ + γ') γ, profileInner_comm₂ (γ + γ') γ', profileInner_add hγ.1 hγ'.1 hγ.1, profileInner_add hγ.1 hγ'.1 hγ'.1, profileInner_comm₂ γ' γ]
    ring
  refine eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_) ?_
  · rw [norm, norm_sq_baseFiber S hE sum]
  · rw [norm, inner_vF_eq_mul_profileInner S hE sum hγ, inner_vF_eq_mul_profileInner S hE sum hγ', profileInner_add hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_inner_baseFiber_le {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, IsWindowProfile p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, ip u (vF S (f i) X Y s) ≤ ip u (vF S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := norm_sq_baseFiber S hE IsWindowProfile.zero s
    rw [profileInner_zero_right, mul_zero, pow_eq_zero_iff two_ne_zero, nrm_eq_zero] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, coneInner_zero_right]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, IsWindowProfile p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, baseFiber_add S hE (hf a (Finset.mem_insert_self a t)) (IsWindowProfile.sum ht)]
    exact (add_le_add le_rfl (ih ht)).trans (coneInner_box_superadditive ..)

end AbcFoundations.WittJets.BaseCurves
