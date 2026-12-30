module

public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
public import AbcConjecture.Foundations.Tiling.UniformTypes
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.RegisterFrames
variable {I : Finset Bit}

theorem ent_top' (I : Finset Bit) : ent I (⊤ : Var Bit) = 0 := by
  rw [ent]
  refine Finset.expect_eq_zero fun a _ => ?_
  simp

open Classical in
private theorem dens_cls_pos (Y : Var Bit) (a : Cube I) :
    (0 : ℝ) < dens (univ.filter fun b : Cube I => Y (extend I a) (extend I b)) := by
  have : (univ.filter fun b : Cube I => Y (extend I a) (extend I b)).Nonempty := ⟨a, by simp⟩
  exact_mod_cast this.dens_pos

private theorem fine_extend (ω : Omega Bit) : fine I ω (extend I fun n => ω n) :=
  Supp.fine_iff.2 fun n hn => by simp [extend, hn]

theorem ent_lt_of_lt {Y Y' : Var Bit} (hY : Y.IsVariableOn I) (h : Y < Y') : ent I Y' < ent I Y := by
  classical
  have hsub : ∀ a : Cube I, (univ.filter fun b : Cube I => Y (extend I a) (extend I b)) ⊆
      univ.filter fun b : Cube I => Y' (extend I a) (extend I b) := fun a b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact h.le hb
  obtain ⟨ω, ω', h', hn⟩ : ∃ ω ω', Y' ω ω' ∧ ¬Y ω ω' := by
    by_contra hc
    push Not at hc
    exact h.not_ge fun _ _ e => hc _ _ e
  have hY' : Y'.IsVariableOn I := le_trans hY h.le
  rw [ent, ent]
  refine Finset.expect_lt_expect (fun a _ => ?_) ⟨fun n => ω n, mem_univ _, ?_⟩
  · refine neg_le_neg (Real.log_le_log (dens_cls_pos Y a) ?_)
    exact_mod_cast dens_le_dens (hsub a)
  · refine neg_lt_neg (Real.log_lt_log (dens_cls_pos Y _) ?_)
    have : (univ.filter fun b : Cube I => Y (extend I fun n => ω n) (extend I b)) ⊂
        univ.filter fun b : Cube I => Y' (extend I fun n => ω n) (extend I b) := by
      refine (ssubset_iff_of_subset (hsub _)).2 ⟨fun n => ω' n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Y'.trans (Y'.symm (hY' (fine_extend ω))) (Y'.trans h' (hY' (fine_extend ω')))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun e => hn (Y.trans (hY (fine_extend ω)) (Y.trans e (Y.symm (hY (fine_extend ω')))))
    exact_mod_cast dens_lt_dens this

theorem integral_steps {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ) (c : Fin q → ℝ)
    (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  have hle : ∀ i : Fin q, E i.succ ≤ E i.castSucc := fun i => hE Fin.castSucc_lt_succ.le
  have hint : ∀ i : Fin q, IntervalIntegrable f volume (E i.castSucc) (E i.succ) := fun i => by
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (fun h hh => (hf i h hh).symm) measurableSet_Ioc
  have hval : ∀ i : Fin q, ∫ h in E i.castSucc..E i.succ, f h = -(c i * (E i.castSucc - E i.succ)) := fun i => by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (hf i), setIntegral_const, Real.volume_real_Ioc_of_le (hle i),
      smul_eq_mul, mul_comm]
  let a : ℕ → ℝ := fun k => if h : k < q + 1 then E ⟨k, h⟩ else 0
  have ha : ∀ i : Fin q, a i = E i.castSucc ∧ a (i + 1) = E i.succ := fun i =>
    ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := a) (n := q)
    fun k hk => by
      rw [(ha ⟨k, hk⟩).1, (ha ⟨k, hk⟩).2]
      exact hint _
  rw [Finset.sum_range, show a 0 = E 0 from dite_eq_left (by omega),
    show a q = E (Fin.last q) from dite_eq_left (by omega)] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha i).1, (ha i).2, hval, neg_neg]

structure VChain (I : Finset Bit) where
  q : ℕ
  Y : Fin (q + 1) → Var Bit
  mono : StrictMono Y
  bot : Y 0 = fine I
  top : Y (Fin.last q) = ⊤

theorem exists_vchain {S : Set (Var Bit)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S) (hI : ∀ Y ∈ S, Var.IsVariableOn Y I) :
    ∃ c : VChain I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  let T : Set (Var Bit) := insert (fine I) (insert ⊤ S)
  have hon : ∀ Y ∈ T, fine I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have hT : IsChain (· ≤ ·) T :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun Y hY _ => .inl (hon Y (.inr hY))
  have : Fintype T := ((hS.insert _).insert _).fintype
  let : LinearOrder T := hT.lt_of_le.linearOrder
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card T = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨_, .inl rfl⟩⟩).ne'
  let σ := monoEquivOfFin T hq
  have hm : StrictMono fun m => (σ m : Var Bit) := fun _ _ h => σ.strictMono h
  have hs : ∀ Y ∈ T, ∃ m, (σ m : Var Bit) = Y := fun Y hY => ⟨σ.symm ⟨Y, hY⟩, by simp⟩
  refine ⟨⟨q, fun m => σ m, hm, le_antisymm ?_ (hon _ (σ 0).2), top_le_iff.1 ?_⟩, fun Y hY => hs Y (.inr (.inr hY))⟩
  · obtain ⟨m, e⟩ := hs _ (.inl rfl)
    exact e ▸ hm.monotone (Fin.zero_le m)
  · obtain ⟨m, e⟩ := hs ⊤ (.inr (.inl rfl))
    exact e ▸ hm.monotone (Fin.le_last m)

namespace VChain
variable (c : VChain I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).IsVariableOn I := c.bot.ge.trans (c.mono.monotone (Fin.zero_le m))

def e (i : Fin c.q) : ℝ := ent I (c.Y i.castSucc) - ent I (c.Y i.succ)

theorem ent_strictAnti : StrictAnti fun m => ent I (c.Y m) := fun m _ h => ent_lt_of_lt (c.on m) (c.mono h)

theorem e_pos (i : Fin c.q) : 0 < c.e i := sub_pos.2 (c.ent_strictAnti Fin.castSucc_lt_succ)

structure Lev (x : LeveledPartitionParty Bit) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : LeveledPartitionParty Bit} {ξ ξ' : Fin c.q → ℝ}

private theorem read_of_pos (hx : ChainPartitionOn I x) {t : ℝ} (ht : 0 < t) : x.read I t = x t := sup_eq_left.2 (hx.2.pos t ht)

private theorem read_of_nonpos (hx : ChainPartitionOn I x) {t : ℝ} (ht : t ≤ 0) : x.read I t = fine I := by
  rw [LeveledPartitionParty.read, hx.1.2 t ht, bot_sup_eq]

theorem exists_lev (hx : ChainPartitionOn I x) (h : ∀ t, ∃ m, c.Y m = x.read I t) : ∃ ξ, c.Lev x ξ := by
  have key : ∀ i : Fin c.q, ∃ ξ, 0 ≤ ξ ∧ ∀ t, x t ≤ c.Y i.castSucc ↔ t ≤ ξ := fun i => by
    let S := {t | x t ≤ c.Y i.castSucc}
    have h0 : (0 : ℝ) ∈ S := (hx.1.2 0 le_rfl).le.trans bot_le
    obtain ⟨T, hT⟩ := hx.2.high
    have hb : BddAbove S := ⟨T, fun t ht => le_of_not_gt fun hlt => by
      have := (hT.ge.trans (hx.2.mono hlt.le)).trans ht
      rw [← c.top] at this
      exact (c.mono (Fin.castSucc_lt_last i)).not_ge this⟩
    refine ⟨sSup S, le_csSup hb h0, fun t => ⟨fun ht => le_csSup hb ht, fun ht => ?_⟩⟩
    obtain ⟨ε, hε, hl⟩ := hx.2.left (sSup S)
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup S) hε)
    exact (hx.2.mono ht).trans ((hl s ⟨hlt, le_csSup hb hs⟩).ge.trans hs)
  choose ξ h0 hξ using key
  refine ⟨ξ, h0, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [read_of_pos hx ht] at hm
  exact ⟨m, hm.symm, fun i => by rw [← hξ, ← hm, c.mono.le_iff_le]⟩

theorem lev_zero : c.Lev LeveledPartitionParty.zero 0 where
  nonneg _ := le_rfl
  eq t ht := ⟨Fin.last _, by rw [Supp.zero_apply, ite_eq_right ht.not_ge, c.top], fun i =>
    iff_of_false (Fin.castSucc_lt_last i).not_ge ht.not_ge⟩

theorem Lev.level_partitionRay (h : c.Lev x ξ) {y : ℝ} (hy : 0 ≤ y) : c.Lev (partitionRay x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_smul, Tiling.partitionRay, ite_eq_left le_rfl]
    exact lev_zero
  rw [Tiling.partitionRay, ite_eq_right hy.not_ge]
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, hm, fun i => by rw [hi, div_le_iff₀' hy, Pi.smul_apply, smul_eq_mul]⟩

theorem Lev.level (h : c.Lev x ξ) (hx : ChainPartitionOn I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (ent I (c.Y i.succ)) (ent I (c.Y i.castSucc))) : x.level I s = ξ i := by
  have key : ∀ m, s ≤ ent I (c.Y m) ↔ m ≤ i.castSucc := fun m =>
    ⟨fun hm => le_of_not_gt fun hlt => (hm.trans (c.ent_strictAnti.antitone
      (Fin.castSucc_lt_iff_succ_le.1 hlt))).not_gt hs.1, fun hm => hs.2.trans (c.ent_strictAnti.antitone hm)⟩
  have : {t | s ≤ ent I (x.read I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.mem_ofPred, read_of_nonpos hx ht, ← c.bot, key]
      exact iff_of_true (Fin.zero_le _) (ht.trans (h.nonneg i))
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      rw [Set.mem_ofPred, read_of_pos hx ht, hm, key, hi, Set.mem_Iic]
  rw [LeveledPartitionParty.level, this, csSup_Iic]

theorem Lev.entropyInner (h : c.Lev x ξ) (h' : c.Lev x' ξ') (hx : ChainPartitionOn I x) (hx' : ChainPartitionOn I x') :
    LeveledPartitionParty.entropyInner I x x' = ∑ i, ξ i * ξ' i * c.e i := by
  have := integral_steps (fun m => ent I (c.Y m)) c.ent_strictAnti.antitone
    (fun s => x.level I s * x'.level I s) (fun i => ξ i * ξ' i) fun i s hs => by
      rw [h.level hx i hs, h'.level hx' i hs]
  rw [c.top, c.bot, ent_top'] at this
  exact this

open Classical in
theorem Lev.breaksIn (h : c.Lev x ξ) : BreaksIn x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have key : ∀ i : Fin c.q, m ≤ i.castSucc ↔ m' ≤ i.castSucc := fun i => by
    rw [hi, hi']
    refine ⟨fun hle => ?_, hst.trans⟩
    exact (hE (ξ i) (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), hs.trans_le hle⟩)).resolve_left hle.not_gt
  have hmm : m = m' := by
    rcases m.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;> rcases m'.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · exact le_antisymm ((key i').2 le_rfl) ((key i).1 le_rfl)
    · exact absurd ((key i).1 le_rfl) (Fin.castSucc_lt_last i).not_ge
    · exact absurd ((key i').2 le_rfl) (Fin.castSucc_lt_last i').not_ge
    · rfl
  rw [hm, hm', hmm]

theorem Lev.mem_of_breaksIn (h : c.Lev x ξ) {E : Finset ℝ} (hE : BreaksIn x E) {i : Fin c.q} (hi : 0 < ξ i) :
    ξ i ∈ E := by
  by_contra hn
  have hev : ∀ᶠ t in 𝓝[>] ξ i, ∀ e ∈ E, e < ξ i ∨ t ≤ e := (eventually_all_finset E).2 fun e he => by
    rcases lt_trichotomy e (ξ i) with hlt | rfl | hlt
    · exact .of_forall fun _ => .inl hlt
    · exact absurd he hn
    · exact (eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => .inr ht
  obtain ⟨t, ht, hlt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hlt : ξ i < t := hlt
  obtain ⟨m, hm, h₁⟩ := h.eq _ hi
  obtain ⟨m', hm', h₂⟩ := h.eq t (hi.trans hlt)
  have hmm : m = m' := c.mono.injective (by rw [← hm, ← hm', hE.2 _ t hi hlt.le ht])
  exact hlt.not_ge ((h₂ i).1 (hmm ▸ (h₁ i).2 le_rfl))

end VChain

theorem exists_lev₂ {x x' : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (hx' : ChainPartitionOn I x') (hc : LeveledPartitionParty.OneChain I x x') :
    ∃ (c : VChain I) (ξ ξ' : Fin c.q → ℝ), c.Lev x ξ ∧ c.Lev x' ξ' := by
  have hfin : ∀ {x : LeveledPartitionParty Bit}, ChainPartitionOn I x → (Set.range (x.read I)).Finite := fun {x} hx =>
    (hx.2.finite.image (· ⊔ fine I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hS⟩ := exists_vchain (I := I) ((hfin hx).union (hfin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      exacts [hx.oneChain.2.2 s t, hc.2.2 s t, (hc.2.2 t s).symm, hx'.oneChain.2.2 s t])
    (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, hξ⟩ := VChain.exists_lev hx fun t => hS _ (.inl ⟨t, rfl⟩)
  obtain ⟨ξ', hξ'⟩ := VChain.exists_lev hx' fun t => hS _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, ξ', hξ, hξ'⟩

end AbcFoundations.Tiling.RegisterFrames
