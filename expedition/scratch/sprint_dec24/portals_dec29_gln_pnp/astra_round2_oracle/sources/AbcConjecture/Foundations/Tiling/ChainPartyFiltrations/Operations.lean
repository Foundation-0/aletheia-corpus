module

public import AbcConjecture.Foundations.Tiling.Levels
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.ChainParties
variable {I I' : Finset Bit} {x x' : LeveledPartitionParty Bit}

theorem renaming_symm {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, off I (g.symm ω) ω := fun ω => (off I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : Omega Bit := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : fine I η (g.symm ω') := Supp.fine_iff.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [Supp.fine_iff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (Supp.fine_iff.1 e n hn).symm
    · rw [Supp.off_iff.1 (hg.1 η) n hn, ← Supp.off_iff.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem fine_inf_off (I : Finset Bit) : fine I ⊓ off I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [Supp.fine_iff.1 e.1 n hn, Supp.off_iff.1 e.2 n hn]

theorem partyOn_of_on_pos_of_bot_nonpos (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → Var.IsVariableOn (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : ChainPartitionOn I x := by
  have on : x.IsOn I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [LeveledPartitionParty.read, neg t ht, bot_sup_eq, fine_inf_off] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem chainPartyOn_mono (h : ChainPartitionOn I x) (hI : I ⊆ I') : ChainPartitionOn I' x := ⟨h.1, Supp.isOn_mono h.2 hI⟩

theorem chainPartyOn_zero (I : Finset Bit) : ChainPartitionOn I LeveledPartitionParty.zero :=
  chainPartyOn_mono ⟨⟨⟨∅, Supp.isOn_zero⟩, fun t ht => by rw [Supp.zero_apply, ite_eq_left ht]⟩, Supp.isOn_zero⟩
    (Finset.empty_subset I)

theorem chainPartyOn_scale (h : ChainPartitionOn I x) {y : ℝ} (hy : 0 < y) : ChainPartitionOn I (x.scale y) := by
  refine partyOn_of_on_pos_of_bot_nonpos (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [LeveledPartitionParty.scale, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem partitionRay_zero (x : LeveledPartitionParty Bit) : partitionRay x 0 = LeveledPartitionParty.zero := ite_eq_left le_rfl

theorem chainPartyOn_pray (h : ChainPartitionOn I x) (y : ℝ) : ChainPartitionOn I (partitionRay x y) := by
  unfold partitionRay
  split_ifs with hy
  exacts [chainPartyOn_zero I, chainPartyOn_scale h (not_le.1 hy)]

theorem chain_pray_of_chain (h : x.Chain) (y : ℝ) : (partitionRay x y).Chain :=
  let ⟨_, on⟩ := h.1
  (chainPartyOn_pray ⟨h, on⟩ y).1

private theorem chainPartyOn_add (h : ChainPartitionOn I x) (h' : ChainPartitionOn I x') : ChainPartitionOn I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [LeveledPartitionParty.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine partyOn_of_on_pos_of_bot_nonpos (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have near := hs.1
    simp only [sub_lt_comm, lt_min_iff] at near
    rw [pos s (by linarith [near.1]), pos t ht, eq s ⟨by linarith [near.2.1], hs.2⟩,
      eq' s ⟨by linarith [near.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem chainPartyOn_union_add (h : ChainPartitionOn I x) (h' : ChainPartitionOn I' x') : ChainPartitionOn (I ∪ I') (x.add x') :=
  chainPartyOn_add (chainPartyOn_mono h Finset.subset_union_left) (chainPartyOn_mono h' Finset.subset_union_right)

theorem chainPartyOn_move (h : ChainPartitionOn I x) {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) : ChainPartitionOn I (x.move g) := by
  have on := Supp.isOn_move h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [LeveledPartitionParty.move, h.1.2 t ht]
  exact (Supp.moveIso g).map_bot

theorem add_zero (x : LeveledPartitionParty Bit) : x.add LeveledPartitionParty.zero = x ∧ LeveledPartitionParty.zero.add x = x := by
  constructor <;> funext t <;> rw [LeveledPartitionParty.add, Supp.zero_apply] <;> split_ifs <;> simp

theorem move_zero (g : Equiv.Perm (Omega Bit)) : (LeveledPartitionParty.zero : LeveledPartitionParty Bit).move g = LeveledPartitionParty.zero := by
  funext t
  rw [LeveledPartitionParty.move, Supp.zero_apply]
  split_ifs
  exacts [(Supp.moveIso g).map_bot, (Supp.moveIso g).map_top]

theorem pray_move_comm (x : LeveledPartitionParty Bit) (g : Equiv.Perm (Omega Bit)) (y : ℝ) : partitionRay (x.move g) y = (partitionRay x y).move g := by
  unfold partitionRay
  split_ifs
  exacts [(move_zero g).symm, rfl]

theorem partitionRay_add (x x' : LeveledPartitionParty Bit) (y : ℝ) : partitionRay (x.add x') y = (partitionRay x y).add (partitionRay x' y) := by
  unfold partitionRay
  split_ifs with hy
  · exact (add_zero _).1.symm
  · funext t
    simp only [LeveledPartitionParty.add, LeveledPartitionParty.scale, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem oneChain_self (h : x.IsOn I) : LeveledPartitionParty.OneChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem ent_nonneg (I : Finset Bit) (Y : Var Bit) : 0 ≤ ent I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem entropyInner_self_nonneg (I : Finset Bit) (x : LeveledPartitionParty Bit) : 0 ≤ LeveledPartitionParty.entropyInner I x x :=
  intervalIntegral.integral_nonneg (ent_nonneg I _) fun _ _ => mul_self_nonneg _

end AbcFoundations.Tiling.ChainParties
