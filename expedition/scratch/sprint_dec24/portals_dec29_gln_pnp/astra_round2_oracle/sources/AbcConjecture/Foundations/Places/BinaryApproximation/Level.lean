module

public import AbcConjecture.Foundations.Places.ModelNorms
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace AbcFoundations.BinaryApprox
open HCone LeveledPartitionParty
set_option warn.classDefReducibility false

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x y w : LeveledPartitionParty N}

omit [DecidableEq N] in
theorem read_pos (h : x.IsOn I) {t : ℝ} (ht : 0 < t) : x.read I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem read_nonpos (hx : x.Chain) {t : ℝ} (ht : t ≤ 0) : x.read I t = fine I := by
  rw [LeveledPartitionParty.read, hx.2 t ht, bot_sup_eq]

theorem fine_inf_off (I : Finset N) : fine I ⊓ off I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then Supp.fine_iff.1 e.1 n hn else Supp.off_iff.1 e.2 n hn

def cut (φ : ℝ → Var N) : LeveledPartitionParty N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem cut_pos (φ : ℝ → Var N) {t : ℝ} (ht : 0 < t) : cut φ t = φ t := ite_eq_right ht.not_ge

theorem cut_isOn {φ : ℝ → Var N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).IsVariableOn I) : (cut φ).Chain ∧ (cut φ).IsOn I := by
  have neg : ∀ t ≤ 0, cut φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (cut φ).IsOn I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [cut_pos φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [cut_pos φ hs, cut_pos φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (cut_pos φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [cut_pos φ ht, cut_pos φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [cut_pos φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [LeveledPartitionParty.read, neg t ht, bot_sup_eq, fine_inf_off]

def above (I : Finset N) (x : LeveledPartitionParty N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ ent I (x t)}

theorem le_of_mem_above (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ above I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, ent_top] at h₂
  exact absurd hr h₂.not_gt

theorem bddAbove_above (h : x.IsOn I) {r : ℝ} (hr : 0 < r) : BddAbove (above I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => le_of_mem_above h.mono hT hr ht⟩

theorem sSup_above_nonneg (r : ℝ) : 0 ≤ sSup (above I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem level_eq (hx : x.Chain) (h : x.IsOn I) {r : ℝ} (hr : 0 < r) : x.level I r = sSup (above I x r) := by
  rw [LeveledPartitionParty.level]
  rcases le_or_gt r (ent I (fine I)) with hle | hgt
  · have hset : {t | r ≤ ent I (x.read I t)} = Set.Iic 0 ∪ above I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [read_nonpos hx ht, hle, ht]
      · simp [read_pos h ht, above, ht]
    rw [hset]
    rcases (above I x r).eq_empty_or_nonempty with he | hne
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (bddAbove_above h hr) hne, csSup_Iic]
      exact max_eq_right (sSup_above_nonneg r)
  · congr 1
    ext t
    have h₁ : ent I (x.read I t) < r := (ent_anti I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [read_pos h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem level_scale (x : LeveledPartitionParty N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.scale ξ).level I r = ξ * x.level I r := by
  rw [LeveledPartitionParty.level, LeveledPartitionParty.level, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem F_eq_box (m : ModelOn N) (hw : w.Chain) (hx : x.Chain) (hy : y.Chain) (wx : OneChain I w x)
    (wy : OneChain I w y) (xy : OneChain I x y)
    (h : ∀ r, 0 < r → w.level I r = x.level I r + y.level I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := ChainNormal.facts m.mass isLeveledPartitionPartyClass_chain m.normal
  have key : ∀ {x y : LeveledPartitionParty N}, x.Chain → y.Chain → OneChain I w x → OneChain I x y →
      (∀ r, 0 < r → w.level I r = x.level I r + y.level I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy wx xy h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have w2 := (wx.scale one_pos two_pos).1
    rw [LeveledPartitionParty.scale_one] at w2
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (isLeveledPartitionPartyClass_chain.scale hx two_pos) w2).2.1,
      (two I _ _ hx hy xy).2.1, entropyDist, entropyDist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (ent_nonneg _ _)] at hr
    rw [level_scale x two_pos, h r hr.1]
    push_cast
    ring
  refine HCone.eq_box_of_dist (key hx hy wx xy h) ?_
  rw [key hy hx wy xy.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem oneChain_of_vals (hw : Monotone w) (hx : x.Chain) (hy : y.Chain) (x_on : x.IsOn I) (y_on : y.IsOn I)
    (xw : ∀ t, 0 < t → ∃ s, x t = w s) (yw : ∀ t, 0 < t → ∃ s, y t = w s) : OneChain I x y := by
  refine ⟨x_on, y_on, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [read_nonpos hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [read_nonpos hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := xw s hs
  obtain ⟨t', ht'⟩ := yw t ht
  rw [read_pos x_on hs, read_pos y_on ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def rest (a : ℝ) (x : LeveledPartitionParty N) : LeveledPartitionParty N := cut fun t => x (t + a)

theorem rest_isOn (h : x.IsOn I) {a : ℝ} (ha : 0 ≤ a) : (rest a x).Chain ∧ (rest a x).IsOn I := by
  refine cut_isOn (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem scale_F_pos (Y : Var N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (LeveledPartitionParty.F Y).scale a t = if t ≤ a then Y else ⊤ := by
  simp only [LeveledPartitionParty.scale, LeveledPartitionParty.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem sSup_above_split (h : x.IsOn I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (above I x r) = sSup (above I ((LeveledPartitionParty.F (x a)).scale a) r) + sSup (above I (rest a x) r) := by
  have mem_rest : ∀ t, t ∈ above I (rest a x) r ↔ 0 < t ∧ r ≤ ent I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [rest, cut_pos _ ht]
  have mem_head : ∀ t, t ∈ above I ((LeveledPartitionParty.F (x a)).scale a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ ent I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [scale_F_pos _ ha ht]
    split_ifs with hta
    · simp [hta]
    · simp [hta, ent_top, hr]
  rcases le_or_gt r (ent I (x a)) with hle | hgt
  · have head : above I ((LeveledPartitionParty.F (x a)).scale a) r = Set.Ioc 0 a := by
      ext t; simp [mem_head, hle]
    have ha' : a ∈ above I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with hta | hta
      · linarith [sSup_above_nonneg (I := I) (x := rest a x) r]
      · have : t - a ∈ above I (rest a x) r := (mem_rest _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (bddAbove_above (rest_isOn h ha.le).2 hr) this]
    · have bdd := bddAbove_above h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [mem_rest] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → ent I (x t) < r := fun t ht => by
      rcases le_or_gt t a with hta | hta
      · rwa [first t ht hta]
      · exact (ent_anti I (h.mono hta.le)).trans_lt hgt
    have e₁ : above I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : above I ((LeveledPartitionParty.F (x a)).scale a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((mem_head t).1 ht).2
    have e₃ : above I (rest a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((mem_rest t).1 ht).2
    simp [e₁, e₂, e₃]

theorem F_split (m : ModelOn N) (hx : x.Chain) (h : x.IsOn I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (LeveledPartitionParty.F (x a))) ⊞₂ m.F (rest a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((LeveledPartitionParty.F (x a)).scale a).Chain := isLeveledPartitionPartyClass_chain.scale (chain_F hY) ha'
  have head_on := (isOn_F hY).scale ha'
  obtain ⟨tail, tail_on⟩ := rest_isOn h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (LeveledPartitionParty.F (x a)).scale a t = x s := fun t ht => by
    rw [scale_F_pos _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, rest a x t = x s := fun t ht => ⟨t + a, cut_pos _ ht⟩
  rw [← ((ChainNormal.facts m.mass isLeveledPartitionPartyClass_chain m.normal).2.1 _ (chain_F hY)).2.2.2 a ha.ne']
  refine F_eq_box m hx head tail (oneChain_of_vals h.mono hx head h head_on v₀ v₁)
    (oneChain_of_vals h.mono hx tail h tail_on v₀ v₂)
    (oneChain_of_vals h.mono head tail head_on tail_on v₁ v₂) fun r hr => ?_
  rw [level_eq hx h hr, level_eq head head_on hr, level_eq tail tail_on hr, sSup_above_split h ha' first hr]

end AbcFoundations.BinaryApprox
