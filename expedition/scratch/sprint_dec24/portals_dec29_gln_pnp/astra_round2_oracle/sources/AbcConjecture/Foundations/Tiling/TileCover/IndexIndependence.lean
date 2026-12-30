module

public import AbcConjecture.Foundations.Tiling.TileCover.BoundedPairs
public import AbcConjecture.Foundations.Tiling.TileCover.Cover

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {I I' J : Finset Bit} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset Bit) (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ)
    (j : ℕ) : ℝ :=
  (pencil 1 (fun k => (partyEnd I j (b k).c).up (-(b k).h)) (fun i => (partyEnd I j (a i).c).up (a i).h) m).ex F 1

theorem hy_le_atTop₂ : (hy : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem mul_up {A B : Type} (e : End A) (f : End B) (c : ℝ) : (e.mul f).up c = (e.up c).mul f := by
  simp only [End.mul, End.up]
  congr 1
  ring

private theorem le_of_forall_mul {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 (1 * v)) :=
    (tendsto_id.mul_const v).mono_left nhdsWithin_le_nhds
  rw [one_mul] at this
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

private theorem tendsto_beside_zero (I' : Finset Bit) {b : κ → Tag (LeveledPartitionParty Bit)} {a : ι → Tag (LeveledPartitionParty Bit)}
    {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) hy (𝓝 v)) :
    Tendsto (fun j => (pencil 1 (fun k : κ × Unit => ((partyEnd I j (b k.1).c).mul (partyEnd I' j .zero)).up (-(b k.1).h))
      (fun i : ι × Unit => ((partyEnd I j (a i.1).c).mul (partyEnd I' j .zero)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) hy (𝓝 v) := by
  let R : ℕ → ℝ := fun j => ∑ k, (partyEnd I j (b k).c).rad + ∑ i, (partyEnd I j (a i).c).rad
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun k _ => tendsto_rad_partyEnd I (b k).c).add
      (tendsto_finsetSum univ fun i _ => tendsto_rad_partyEnd I (a i).c)
  have hup := h.mul ((((hR.mono_left hy_le_atTop₂).const_mul 7).mul_const
    (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1).rexp
  simp only [mul_zero, zero_mul, zero_div, Real.exp_zero, mul_one v] at hup
  have key : ∀ᶠ j in (hy : Filter ℕ), max #I #I' ≤ j := (eventually_ge_atTop _).filter_mono hy_le_atTop₂
  have both : ∀ᶠ j in (hy : Filter ℕ), _ := key.mono fun j hj => by
    have := Words.nonempty (max_le_iff.1 hj).1
    have := Words.nonempty (max_le_iff.1 hj).2
    have hb : 0 ≤ ∑ k, (partyEnd I j (b k).c).rad := sum_nonneg fun _ _ => End.rad_nonneg _
    have ha : 0 ≤ ∑ i, (partyEnd I j (a i).c).rad := sum_nonneg fun _ _ => End.rad_nonneg _
    have hp : (End.plain (Words I' j)).rad ≤ R j := (rad_plain _).trans_le (add_nonneg hb ha)
    have H := ex_pencil_mul F (s := 1) (R := R j) one_pos (fun k => (partyEnd I j (b k).c).up (-(b k).h))
      (fun i => (partyEnd I j (a i).c).up (a i).h) m (fun _ : Unit => End.plain (Words I' j))
      (fun _ : Unit => End.plain _) 1 (add_nonneg hb ha)
      (fun k => (single_le_sum (f := fun k => (partyEnd I j (b k).c).rad) (fun _ _ => End.rad_nonneg _)
        (mem_univ k)).trans (le_add_of_nonneg_right ha))
      (fun i => (single_le_sum (f := fun i => (partyEnd I j (a i).c).rad) (fun _ _ => End.rad_nonneg _)
        (mem_univ i)).trans (le_add_of_nonneg_left hb)) (fun _ => hp) fun _ => hp
    simp only [ex_pencil_one, ex_pair_plain F zero_le_one, mul_one] at H
    exact H
  simp only [mul_up]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hup (both.mono fun j hj => hj.1.trans ?_)
    (both.mono fun j hj => le_trans ?_ (hj.2.trans_eq (by simp only [val, Fintype.card_prod])))
  · exact WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => (End.Img.refl _).mul partyEnd_zero.2)
      (fun _ => (End.Img.refl _).mul partyEnd_zero.2) _) one_pos
  · exact WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => (End.Img.refl _).mul partyEnd_zero.1)
      (fun _ => (End.Img.refl _).mul partyEnd_zero.1) _) one_pos

private theorem lim_union (hd : Disjoint I I') {b : κ → Tag (LeveledPartitionParty Bit)} {a : ι → Tag (LeveledPartitionParty Bit)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, ChainPartitionOn I (b k).c) (ha : ∀ i, ChainPartitionOn I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) hy (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) hy (𝓝 v')) : v' = v := by
  have hQ := tendsto_beside_zero I' h
  have cover := fun η (hη : 1 < η) => (pencil_cover F hd (fun k : κ × Unit => ⟨((b k.1).c, .zero), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zero), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
    (fun k => ⟨hb k.1, chainPartyOn_zero_partition I'⟩) (fun i => ⟨ha i.1, chainPartyOn_zero_partition I'⟩) hη).filter_mono hy_le_atTop₂
  simp only [(add_zero' _).1] at cover
  exact le_antisymm
    (le_of_forall_mul fun η hη => le_of_tendsto_of_tendsto h' (hQ.const_mul η) ((cover η hη).mono fun _ H => H.1))
    (le_of_forall_mul fun η hη => le_of_tendsto_of_tendsto hQ (h'.const_mul η) ((cover η hη).mono fun _ H => H.2))

set_option warn.classDefReducibility false in
open Classical in
def repl (I : Finset Bit) (x : LeveledPartitionParty Bit) : LeveledPartitionParty Bit := if ChainPartitionOn I x then x else .zero

theorem partyOn_replacement (I : Finset Bit) (x : LeveledPartitionParty Bit) : ChainPartitionOn I (repl I x) := by
  unfold repl
  split_ifs with h
  exacts [h, chainPartyOn_zero_partition I]

theorem replacement_eq_of_partyOn {x : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) : repl I x = x := by classical exact ite_eq_left h

structure ReadOn (F : Flat) (I : Finset Bit) (r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ), Tendsto (val F I (Tag.map (repl I) ∘ b) (Tag.map (repl I) ∘ a) m) hy (𝓝 (r.N b a m))

theorem exists_readOn (F : Flat) (I : Finset Bit) : ∃ r, ReadOn F I r ∧ r.Shifts := by
  have hs : Shrinks (hy : Filter ℕ) fun c j => partyEnd I j (repl I c) := fun c =>
    (tendsto_rad_partyEnd I _).mono_left hy_le_atTop₂
  obtain ⟨r, hr, hr'⟩ := exists_isRk F hy one_pos _ _ hs hs fun c k =>
    (pair_partyEnd_bdd F (partyOn_replacement I c) (partyOn_replacement I k) one_pos).imp fun _ h => h.filter_mono hy_le_atTop₂
  refine ⟨r, ⟨fun b a m => ?_⟩, hr'⟩
  have := hr b a m
  simp only [one_mul] at this
  exact this

omit [Fintype ι] in
private theorem map_repl_comp_eq_self {a : ι → Tag (LeveledPartitionParty Bit)} (ha : ∀ i, ChainPartitionOn I (a i).c) : Tag.map (repl I) ∘ a = a :=
  funext fun i => Tag.ext (replacement_eq_of_partyOn (ha i)) rfl

theorem ReadOn.tendsto {r} (h : ReadOn F I r) {b : κ → Tag (LeveledPartitionParty Bit)} {a : ι → Tag (LeveledPartitionParty Bit)}
    (hb : ∀ k, ChainPartitionOn I (b k).c) (ha : ∀ i, ChainPartitionOn I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hy (𝓝 (r.N b a m)) := by
  have := h.lim b a m
  rwa [map_repl_comp_eq_self hb, map_repl_comp_eq_self ha] at this

theorem ReadOn.tendsto_of_subset {r} (h : ReadOn F J r) (hJ : I ⊆ J) {b : κ → Tag (LeveledPartitionParty Bit)}
    {a : ι → Tag (LeveledPartitionParty Bit)} (hb : ∀ k, ChainPartitionOn I (b k).c) (ha : ∀ i, ChainPartitionOn I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) hy (𝓝 (r.N b a m)) := by
  obtain ⟨r', hr', -⟩ := exists_readOn F I
  obtain ⟨I', hd, rfl⟩ : ∃ I', Disjoint I I' ∧ I ∪ I' = J := ⟨J \ I, disjoint_sdiff, union_sdiff_of_subset hJ⟩
  have hm : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext k i
    simp
  have H := h.tendsto (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => (hb k.1).mono hJ) (fun i => (ha i.1).mono hJ) (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))
  have H' : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ)) = r.N b a m :=
    hm ▸ r.reindex b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← H', lim_union hd hb ha (hr'.tendsto hb ha m) H]
  exact hr'.tendsto hb ha m

private theorem exists_eventually_repl_eq (x : LeveledPartitionParty Bit) : ∃ I x', ChainPartitionOn I x' ∧ ∀ J, I ⊆ J → repl J x = x' := by
  by_cases h : ∃ I, ChainPartitionOn I x
  · obtain ⟨I, h⟩ := h
    exact ⟨I, x, h, fun J hJ => replacement_eq_of_partyOn (h.mono hJ)⟩
  · classical
    exact ⟨∅, .zero, chainPartyOn_zero_partition _, fun J _ => ite_eq_right fun H => h ⟨J, H⟩⟩

private theorem eventually_const {r : Finset Bit → HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : ∀ J, ReadOn F J (r J))
    (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ) :
    ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose Ib xb hb hb' using fun k => exists_eventually_repl_eq (b k).c
  choose Ia xa ha ha' using fun i => exists_eventually_repl_eq (a i).c
  let I := univ.biUnion Ib ∪ univ.biUnion Ia
  have sb : ∀ k, Ib k ⊆ I := fun k => (subset_biUnion_of_mem Ib (mem_univ k)).trans subset_union_left
  have sa : ∀ i, Ia i ⊆ I := fun i => (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (LeveledPartitionParty Bit) := fun k => ⟨xb k, (b k).h⟩
  let a' : ι → Tag (LeveledPartitionParty Bit) := fun i => ⟨xa i, (a i).h⟩
  have pb : ∀ k, ChainPartitionOn I (b' k).c := fun k => (hb k).mono (sb k)
  have pa : ∀ i, ChainPartitionOn I (a' i).c := fun i => (ha i).mono (sa i)
  refine ⟨(r I).N b' a' m, (eventually_ge_atTop I).mono fun J hJ => NNReal.coe_injective ?_⟩
  have eb : Tag.map (repl J) ∘ b = b' := funext fun k => Tag.ext (hb' k J ((sb k).trans hJ)) rfl
  have ea : Tag.map (repl J) ∘ a = a' := funext fun i => Tag.ext (ha' i J ((sa i).trans hJ)) rfl
  have h₁ := (h J).lim b a m
  rw [eb, ea] at h₁
  exact (tendsto_nhds_unique h₁ ((h J).tendsto (fun k => (pb k).mono hJ) (fun i => (pa i).mono hJ) m)).trans
    (tendsto_nhds_unique ((h J).tendsto_of_subset hJ pb pa m) ((h I).tendsto pb pa m))

theorem exists_partyRank (F : Flat) : ∃ r, IsPartyRankLimit F r ∧ r.Shifts := by
  choose r hr hs using exists_readOn F
  have h𝒰 := Ultrafilter.of_le (atTop : Filter (Finset Bit))
  obtain ⟨r', hr'⟩ := TwoSided.exists_ultrafilter_limit (Ultrafilter.of atTop) r fun b a => by
    obtain ⟨v, hv⟩ := eventually_const hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hv.filter_mono h𝒰).mono fun J hJ => (congrArg NNReal.toReal hJ).le⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
      (m : Matrix κ ι ℚ), ∀ᶠ J in atTop, r'.N b a m = (r J).N b a m := fun b a m => by
    obtain ⟨v, hv⟩ := eventually_const hr b a m
    rw [tendsto_nhds_unique (hr' b a m) (tendsto_const_nhds.congr' ((hv.filter_mono h𝒰).mono fun _ h => h.symm))]
    exact hv.mono fun _ h => h.symm
  refine ⟨r', fun I ι κ _ _ b a m hb ha => ?_, fun b a m c => ?_, fun b a m c => ?_⟩
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (eventually_ge_atTop I)).exists
    exact h₁ ▸ (hr J).tendsto_of_subset h₂ hb ha m
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key b (Tag.up c ∘ a) m)).exists
    rw [h₁, h₂, (hs J).col]
  · obtain ⟨J, h₁, h₂⟩ := ((key b a m).and (key (Tag.up c ∘ b) a m)).exists
    rw [h₁, h₂, (hs J).row]

theorem partyRank_flip {F F' : Flat} (hm : IsMirror F F') {r} (h : IsPartyRankLimit F r) : IsPartyRankLimit F' r.flip := by
  intro I ι κ _ _ b a m hb ha
  rw [TwoSided.flip_N]
  refine (h I (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [ex_pencil_flip hm]
  simp only [Function.comp, Tag.neg, neg_neg]
  exact le_antisymm
    (WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => partyEnd_flip.2.up le_rfl) (fun _ => partyEnd_flip.2.up le_rfl) _) one_pos)
    (WeightedPlacedTensor.Img.ex_le F (pencil_img (fun _ => partyEnd_flip.1.up le_rfl) (fun _ => partyEnd_flip.1.up le_rfl) _) one_pos)

end AbcFoundations.Tiling.TileCover
