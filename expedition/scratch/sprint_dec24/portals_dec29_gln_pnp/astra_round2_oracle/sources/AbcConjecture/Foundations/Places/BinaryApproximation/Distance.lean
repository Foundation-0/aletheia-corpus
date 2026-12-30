module

public import AbcConjecture.Foundations.Places.BinaryApproximation.Level

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.BinaryApprox
open HCone LeveledPartitionParty

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x x' : LeveledPartitionParty N}

def gap (I : Finset N) (Y Y' : Var N) : ℝ := √(ent I (Y ⊓ Y') - ent I Y') + √(ent I (Y ⊓ Y') - ent I Y)

theorem gap_nonneg (I : Finset N) (Y Y' : Var N) : 0 ≤ gap I Y Y' := by unfold gap; positivity

theorem gap_self (I : Finset N) (Y : Var N) : gap I Y Y = 0 := by simp [gap]

theorem dist_F_of_le (m : ModelOn N) {Z Y : Var N} (hZ : Z.IsVariableOn I) (le : Z ≤ Y) :
    dist (m.F (LeveledPartitionParty.F Z)) (m.F (LeveledPartitionParty.F Y)) = √(ent I Z - ent I Y) := by
  have hY : Y.IsVariableOn I := hZ.trans le
  rw [((ChainNormal.facts m.mass isLeveledPartitionPartyClass_chain m.normal).2.2 I _ _ (chain_F hZ) (chain_F hY)
    (oneChain_F hZ le).1).2.1]
  have sq := entropyDist_sq (isOn_F hZ) (isOn_F hY)
  rw [(oneChain_F hZ le_rfl).2, (oneChain_F hY le_rfl).2, (oneChain_F hZ le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ entropyDist I (LeveledPartitionParty.F Z) (LeveledPartitionParty.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_F_le (m : ModelOn N) {Y Y' : Var N} (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I) :
    dist (m.F (LeveledPartitionParty.F Y)) (m.F (LeveledPartitionParty.F Y')) ≤ gap I Y Y' := by
  have hZ : (Y ⊓ Y').IsVariableOn I := le_inf hY hY'
  rw [gap, ← dist_F_of_le m hZ inf_le_left, ← dist_F_of_le m hZ inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def Breaks (x : LeveledPartitionParty N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem Breaks.mono {B B' : Finset ℝ} (h : Breaks x B) (le : B ⊆ B') : Breaks x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem exists_breaks (h : x.IsOn I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ Breaks x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun htr => ne (le_antisymm (h.mono hst) ((h.mono htr).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have hsb : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le hsb⟩) with hlt | hle
  · exact hlt.not_ge hsb
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, hεr⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨hεr, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem Breaks.rest {B : Finset ℝ} (h : Breaks x B) {a : ℝ} (ha : 0 ≤ a) :
    Breaks (rest a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [BinaryApprox.rest, cut_pos _ hs, cut_pos _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b hbB => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, hbB⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem Breaks.eq_top (h : Breaks x ∅) (on : x.IsOn I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integral_split {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem dist_le_of_breaks (m : ModelOn N) (n : ℕ) : ∀ {x x' : LeveledPartitionParty N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.Chain → x'.Chain → x.IsOn I → x'.IsOn I → Breaks x B → Breaks x' B →
    IntegrableOn (fun t => gap I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, gap I (x t) (x' t) := by
  have base : ∀ {x x' : LeveledPartitionParty N}, x.Chain → x'.Chain → x.IsOn I → x'.IsOn I → Breaks x ∅ → Breaks x' ∅ →
      IntegrableOn (fun t => gap I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, gap I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.eq_top h ht, hB'.eq_top h' ht]
    simp [this, gap_self]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : LeveledPartitionParty N}, Breaks y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht hta =>
      hy t a ht hta fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (rest_isOn h ha.le).1 (rest_isOn h' ha.le).1 (rest_isOn h ha.le).2 (rest_isOn h' ha.le).2
      (hB.rest ha.le) (hB'.rest ha.le)
    obtain ⟨int', eq⟩ := integral_split (f := fun t => gap I (x t) (x' t)) (c := gap I (x a) (x' a)) ha
      (fun t ht hta => by rw [first hB t ht hta, first hB' t ht hta])
      (fun t ht => by rw [rest, rest, cut_pos _ ht, cut_pos _ ht]) int
    refine ⟨int', ?_⟩
    rw [eq, F_split m hx h (a := ⟨a, ha.le⟩) ha (first hB), F_split m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (dist_box _ _ _ _).trans (add_le_add ?_ le)
    exact (HCone.dist_smul _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_F_le m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem dist_le (m : ModelOn N) (hx : x.Chain) (hx' : x'.Chain) (h : x.IsOn I) (h' : x'.IsOn I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, gap I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := exists_breaks h
  obtain ⟨B', pos', hB'⟩ := exists_breaks h'
  exact (dist_le_of_breaks m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_mul (m : ModelOn N) (hx : x.Chain) (hx' : x'.Chain) (h : x.IsOn I) (h' : x'.IsOn I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → gap I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (dist_le m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, gap I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => gap_nonneg _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, gap_self]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end AbcFoundations.BinaryApprox
