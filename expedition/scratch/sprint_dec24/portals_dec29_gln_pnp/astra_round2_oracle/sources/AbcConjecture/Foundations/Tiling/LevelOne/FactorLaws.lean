module

public import AbcConjecture.Foundations.Tiling.Purity
public import AbcConjecture.Foundations.Tiling.LevelOne.Stages
public import AbcConjecture.Foundations.Tiling.LevelOne.RayValues

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.LevelOne

variable {F F' : Flat} {I : Finset Bit} {x : LeveledPartitionParty Bit} {r : HeightedRankFunction (Sym I) (Sym I)}

theorem IsSymRk.agree {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : IsSymRk F F' I r) (h₀ : IsPartyRankLimit F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, ChainPartitionOn I (b k).c) (ha : ∀ i, ChainPartitionOn I (a i).c) :
    r.N (Tag.map (partitionTag₂ I) ∘ b) (Tag.map (partitionTag₂ I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_outer_index).congr
    fun z => ex_pencil_congr one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, family_partyTag (hb k), one_mul]
    exact eqv_refl _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv_up (eqv_symm (mirrorFamily_partyTag (ha i) z)) _

theorem IsSymRk.belowR (hF : F.Homog) (h : IsSymRk F F' I r) (p : StepOn I) :
    r.BelowR (.inr p) (partitionTag₂ I LeveledPartitionParty.zero) :=
  IsRk.belowR F one_pos @h shrinks_fam (Eventually.of_forall fun z => (fam_zero z).2) (gain_fam hF p)

theorem IsSymRk.belowC (hm : IsMirror F F') (hF' : F'.Homog) (h : IsSymRk F F' I r) (p : StepOn I) :
    r.BelowC (.inr p) (partitionTag₂ I LeveledPartitionParty.zero) :=
  TwoSided.BelowR.of_flip (IsSymRk.belowR hF' (IsSymRk.flip hm @h) p)

theorem IsSymRk.tendsto_step (h : IsSymRk F F' I r) (p : StepOn I) (hx : ChainPartitionOn I x) :
    Tendsto (fun z : ℕ × Inner => (pair 1 (fam F I (.inr p) z) (partyEnd I z.2.2.2 x)).ex F 1) outer
      (𝓝 (r.one ⟨.inr p, 0⟩ ⟨partitionTag₂ I x, 0⟩)) :=
  (IsRk.one F @h _ _).congr fun z => ex_pair_congr one_pos (eqv_refl _) (mirrorFamily_partyTag hx z)

theorem eventually_lt_rpow {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have hexp : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow hexp (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem IsSymRk.target (hF : F.Homog) (h : IsSymRk F F' I r) (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x)
    (hv : RayVals F I x) (b : ℝ) :
    IsStepTarget r (partitionTag₂ I LeveledPartitionParty.zero) (fun y => partitionTag₂ I (partitionRay x y)) (stdDev I x) b (stepTag I x b) := by
  rw [stepTag_eq hx hσ]
  refine ⟨IsSymRk.belowR hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (IsSymRk.tendsto_step @h _ (hx.chainPartyOn_partitionRay y)) (eventually_outer fun m =>
      Eventually.of_forall fun n => eventually_ex_pair_weightedStepTarget_partyEnd_le hF hx hσ hv (scale_mem n).1 (scale_mem m) hy hp)
  · rw [partitionRay_zero_eq_zero]
    refine ge_of_tendsto (IsSymRk.tendsto_step @h _ (chainPartyOn_zero_partition I)) (eventually_outer fun m =>
      (eventually_lt_rpow hp).mono fun n hn => ?_)
    filter_upwards [eventually_le_ex_pair_weightedStepTarget_plain hF hx hσ hv (scale_mem n).1 (scale_mem m) hn] with Ξ hΞ
    filter_upwards [hΞ] with j hj
    exact hj.trans_eq (ex_pair_congr one_pos (eqv_refl _) (eqv_symm partyEnd_zero))

theorem isStepSource_of_flip {C R : Type} {r : HeightedRankFunction C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : IsStepTarget r.flip c₀ pr σ (-b) u) : IsStepSource r c₀ pr σ b u where
  below := TwoSided.BelowR.of_flip h.below
  kill y hy := by simpa only [flip_one, mul_neg] using h.kill y hy
  mass := (gaussianTail_le_one_sub hσ b).trans (h.mass.trans_eq (flip_one r _ _))

def stepSrc (F : Flat) (I : Finset Bit) : Option (StepOn I) → ∀ σ : Inner, End (Words I σ.2.2)
  | none, _ => End.plain _
  | some p, σ => (stepEnd F I p σ).flip

def srcTag (I : Finset Bit) (o : Option (StepOn I)) : Sym I := o.elim (partitionTag₂ I LeveledPartitionParty.zero) .inr

theorem eventually_nonempty (I : Finset Bit) : ∀ᶠ σ in (inner : Filter Inner), Nonempty (Words I σ.2.2) :=
  (tendsto_inner_atTop.eventually (eventually_ge_atTop #I)).mono fun _ => Words.nonempty

theorem radBdd_stepSrc : RadBdd (inner : Filter Inner) (stepSrc F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [stepSrc, End.rad, End.plain]⟩
  | some p => by simpa only [stepSrc, End.rad_flip] using radBdd_stepEnd p

theorem pairBdd_stepSrc (hm : IsMirror F F') (hF' : F'.Homog) :
    PairBdd F (inner : Filter Inner) (stepSrc F' I) fun (_ : Unit) σ => End.plain (Words I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_inner_atTop.eventually (eventually_ge_atTop #I)] with σ hσ
  have := Words.nonempty hσ
  rcases c with _ | p
  · exact (ex_pair_congr one_pos (End.plain_scale η) (End.plain_scale η)).trans_le (ex_pair_plain F zero_le_one 1).le
  · rw [stepSrc, ← flip_scale, ex_pair_flip hm]
    refine (ex_pair_le_of_gain one_pos (gain_weightedStepTarget_scale hF' hη.1.le _ hσ).le _).trans ?_
    exact (ex_pair_congr one_pos (eqv_refl _) (plain_flip_of (End.plain_scale η))).trans_le
      (ex_pair_plain F' zero_le_one 1).le

theorem mirrorFamily_srcTag (c : Option (StepOn I)) (z : ℕ × Inner) :
    (mirrorFamily F I (srcTag I c) z).Eqv (scaled (stepSrc F I) c z) := by
  rcases c with _ | p
  · exact eqv_trans (mirrorFamily_zero z) (eqv_symm (End.plain_scale _))
  · rw [scaled, stepSrc, ← flip_scale]
    exact eqv_refl _

theorem IsSymRk.pureCol (hm : IsMirror F F') (hF : F.Homog) (hF' : F'.Homog) (h : IsSymRk F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Sym I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, srcTag I o = a i) :
    (r.N (fun _ : ρ => ⟨partitionTag₂ I LeveledPartitionParty.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨partitionTag₂ I LeveledPartitionParty.zero, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨partitionTag₂ I LeveledPartitionParty.zero, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => srcTag I (o i) := funext fun i => (ho i).symm
  set r' : HeightedRankFunction (Option (StepOn I)) Unit :=
    r.pull (Tag.mapHom (srcTag I)) (Tag.mapHom fun _ => partitionTag₂ I LeveledPartitionParty.zero) with hr'
  have hrk : IsRk F (A := fun z : ℕ × Inner => Words I z.2.2.2) outer 1 (scaled (stepSrc F' I))
      (fun _ _ => End.plain _) r' :=
    IsRk.congr F one_pos (IsRk.pull F @h (srcTag I) fun _ : Unit => partitionTag₂ I LeveledPartitionParty.zero)
      (fun c => Eventually.of_forall (mirrorFamily_srcTag c)) fun _ => Eventually.of_forall fam_zero
  have hbelow : ∀ c, r'.BelowC c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.mapHom (srcTag I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨srcTag I c, t⟩ (Tag.map (srcTag I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', TwoSided.pull, e]
      exact IsSymRk.belowC hm hF' @h p _ _ m t
  have hpure := pure_scaled hF (eventually_nonempty I) radBdd_stepSrc (pairBdd_stepSrc hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqv_refl _) @hrk hbelow o v hc
  simp only [hr', TwoSided.pull, Sum.comp_elim] at hpure
  exact hpure

theorem pureRow_of_flip {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : HeightedRankFunction C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.flip.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.flip.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.flip_N, r.flip_N, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.neg, neg_zero] using h

theorem exists_srcTag {c : Sym I} {g : ℝ → ℝ}
    (h : c = partitionTag₂ I LeveledPartitionParty.zero ∨ ∃ x b, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ c = stepTag I x (g b)) : ∃ o, srcTag I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (stepTag_eq hx hσ _).symm⟩

structure Setup (F F' : Flat) (r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) : Prop where
  mirror : IsMirror F F'
  homog : F.Homog
  homog' : F'.Homog
  partyRank : IsPartyRankLimit F r₀
  level0 : Level0 r₀

variable {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (S : Setup F F' r₀) (h : IsSymRk F F' I r)
include S h

theorem Setup.source (x : LeveledPartitionParty Bit) (b : ℝ) (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x) :
    IsStepSource r (partitionTag₂ I LeveledPartitionParty.zero) (fun y => partitionTag₂ I (partitionRay x y)) (stdDev I x) b (stepTag I x (-b)) :=
  isStepSource_of_flip hσ (IsSymRk.target S.homog' (IsSymRk.flip S.mirror @h) hx hσ
    (rayVals_mirror S.mirror S.partyRank S.level0 hx) (-b))

theorem Setup.target (x : LeveledPartitionParty Bit) (b : ℝ) (hx : ChainPartitionOn I x) (hσ : 0 < stdDev I x) :
    IsStepTarget r (partitionTag₂ I LeveledPartitionParty.zero) (fun y => partitionTag₂ I (partitionRay x y)) (stdDev I x) b (stepTag I x b) :=
  IsSymRk.target S.homog @h hx hσ (rayVals S.partyRank S.level0 hx) b

omit S h in
def Setup.factor (S : Setup F F' r₀) (h : IsSymRk F F' I r) (hs : r.Shifts) : SymFactor r₀ I where
  C := Sym I
  R := Sym I
  r := r
  pc := partitionTag₂ I
  pr := partitionTag₂ I
  su x b := stepTag I x (-b)
  sτ := stepTag I
  shifts := hs
  agree := IsSymRk.agree @h S.partyRank
  source := S.source @h
  target := S.target @h
  pureCol a v _ hc ha := IsSymRk.pureCol S.mirror S.homog S.homog' @h a v hc fun i => exists_srcTag (ha i)
  pureRow b v _ hc hb := pureRow_of_flip (IsSymRk.pureCol S.mirror.symm S.homog' S.homog (IsSymRk.flip S.mirror @h)
    b v.transpose hc fun k => exists_srcTag (g := id) (hb k))

end AbcFoundations.Tiling.LevelOne
