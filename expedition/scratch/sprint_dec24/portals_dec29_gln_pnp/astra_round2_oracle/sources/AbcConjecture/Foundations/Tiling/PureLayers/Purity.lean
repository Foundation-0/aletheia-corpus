module

public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
public import AbcConjecture.Foundations.Tiling.PureLayers.ColumnSums
public import AbcConjecture.Foundations.Tiling.PureLayers.ExponentialSums

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.PureLayers
open PP PP.Sub

variable {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} {I : Finset Bit} {A : SymFactor r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem partitionRay_at_zero (x : LeveledPartitionParty Bit) : partitionRay x 0 = LeveledPartitionParty.zero := ite_eq_left le_rfl

theorem inFrame (h : Level0 r) (A : SymFactor r I) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) :
    InFrame A.r (fun (_ : Bool) y => A.pc (partitionRay x y)) (fun _ y => A.pr (partitionRay x y))
      fun _ _ => LeveledPartitionParty.entropyInner I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.oneChain
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨partitionRay x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨partitionRay x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.chainPartyOn_partitionRay _) fun _ => hx.chainPartyOn_partitionRay _).trans (hN b a m)⟩

abbrev K0 (ρ : LengthRealization A.r) : ρ.Sub Unit := ρ.K ⟨A.pr LeveledPartitionParty.zero, 0⟩
abbrev U0 (ρ : LengthRealization A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc LeveledPartitionParty.zero, c⟩
abbrev step1 (ρ : LengthRealization A.r) (x : LeveledPartitionParty Bit) (c b : ℝ) : ρ.Sub Unit :=
  ρ.cut ⟨A.pr LeveledPartitionParty.zero, 0⟩ (fun y => A.pc (partitionRay x y)) c b
def PureSrc (A : SymFactor r I) (u : A.C) : Prop :=
  u = A.pc LeveledPartitionParty.zero ∨ ∃ x b, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ u = A.su x b

section cut
variable {C R : Type} {r : HeightedRankFunction C R} (ρ : LengthRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem le_cut : ρ.K k₀ ≤ ρ.cut k₀ γ c b :=
  (ρ.isGLB_cut k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem cut_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_cut k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem cut_le_zero : ρ.cut k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using cut_le ρ k₀ γ c b le_rfl
end cut

theorem gaussianTail_zero (b : ℝ) : gaussianTail 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussianTail]
  split_ifs with hb <;> simp [hb]

variable (ρ : LengthRealization A.r)

theorem step1_le (x : LeveledPartitionParty Bit) (c b : ℝ) : step1 ρ x c b ≤ U0 ρ c ⊔ K0 ρ := by
  simpa only [partitionRay_at_zero] using cut_le_zero ρ ⟨A.pr LeveledPartitionParty.zero, 0⟩ (fun y => A.pc (partitionRay x y)) c b

theorem step1_eq (h : Level0 r) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (b : ℝ) :
    (∃ u, PureSrc A u ∧ ∀ c, step1 ρ x c b = ρ.U ⟨u, c⟩ ⊔ K0 ρ) ∨ ∀ c, step1 ρ x c b = K0 ρ := by
  have hc : ∀ _ : Bool, A.pc (partitionRay x 0) = A.pc LeveledPartitionParty.zero := fun _ => by rw [partitionRay_at_zero]
  have hr : ∀ _ : Bool, A.pr (partitionRay x 0) = A.pr LeveledPartitionParty.zero := fun _ => by rw [partitionRay_at_zero]
  rcases (entropyInner_self_nonneg I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (step1 ρ x c b) (K0 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(inFrame h A hx).rel_cut hc hr ρ true c b, ← h₀, Real.sqrt_zero, gaussianTail_zero]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (step1_le ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (le_cut ρ _ _ c b) (step1_le ρ x c b)
      have one := (inFrame h A hx).one_eq hc hr true le_rfl c 0
      rw [partitionRay_at_zero] at one
      rw [ρ.M.rel_sup_left, ρ.rel_one, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (le_cut ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < stdDev I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((inFrame h A hx).cut_eq_source hc hr ρ A.shifts true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem exists_col (h : Level0 r) {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, PureSrc A u ∧
    ∀ c, col v (step1 ρ x c b) ⊔ pow σ (K0 ρ) = col w (ρ.U ⟨u, c⟩) ⊔ pow σ (K0 ρ) := by
  rcases step1_eq ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, col_sup, sup_assoc, sup_eq_right.2 (col_le_pow _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, col_zero, bot_sup_eq, sup_eq_right.2 (col_le_pow _ _)]

theorem rel_cols {C R : Type} [Preorder C] [Preorder R] {r : TwoSided C R} (ρ : LengthRealization r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (cols w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.rel_sup_left, ← rows_one]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def plain (ρ : LengthRealization A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (U0 ρ c ⊔ K0 ρ)

def srcSum (ρ : LengthRealization A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  cols w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (K0 ρ)

section srcSum
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem rel_srcSum (c : ℝ) : ρ.M.rel (srcSum ρ u w c) (pow σ (K0 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr LeveledPartitionParty.zero, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [srcSum, rel_cols, ← A.shifts.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem rel_srcSum_sup (hu : ∀ i, PureSrc A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (srcSum ρ u w c ⊔ plain ρ σ c') (pow σ (K0 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr LeveledPartitionParty.zero, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : srcSum ρ u w c ⊔ plain ρ σ c' = cols (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc LeveledPartitionParty.zero, c'⟩) ⊔ pow σ (K0 ρ) := by
    rw [srcSum, plain, pow_sup, Sum.comp_elim, cols_fromCols, ← sup_sup_distrib_right, ← cols_one (U0 ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc LeveledPartitionParty.zero, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc LeveledPartitionParty.zero, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel_cols, ← ENNReal.ofReal_coe_nnreal, tags, A.shifts.col, A.pureCol u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end srcSum

variable (v : Matrix σ ι ℚ) (x : ι → LeveledPartitionParty Bit) (β₀ : ι → ℝ)

def layer (β c : ℝ) : ρ.Sub σ := (cols v fun i => step1 ρ (x i) c (β - β₀ i)) ⊔ pow σ (K0 ρ)

def layerLen (β : ℝ) : ℝ := (ρ.M.rel (layer ρ v x β₀ β 0) (pow σ (K0 ρ))).toReal

omit [DecidableEq σ] in
theorem layer_mono {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : layer ρ v x β₀ β c ≤ layer ρ v x β₀ β' c' :=
  sup_le_sup_right (cols_mono _ fun _ => ρ.cut_mono _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem layer_le (β c : ℝ) : layer ρ v x β₀ β c ≤ plain ρ σ c :=
  sup_le (cols_le_pow _ fun _ => step1_le ρ _ _ _) (pow_mono le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem exists_srcSum (h : Level0 r) (hx : ∀ i, ChainPartitionOn I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, PureSrc A (u i)) ∧ ∀ c, layer ρ v x β₀ β c = srcSum ρ u w c := by
  choose u w hu e using fun i => exists_col ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => cols_sup_eq fun i => e i c⟩

theorem layers (h : Level0 r) (hx : ∀ i, ChainPartitionOn I (x i)) :
    Layers (pow σ (K0 ρ)) (layer ρ v x β₀) (plain ρ σ) (layerLen ρ v x β₀) := by
  choose u w hu e using exists_srcSum ρ v β₀ h hx
  have len : ∀ β, layerLen ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr LeveledPartitionParty.zero, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [layerLen, e, rel_srcSum, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (layer ρ v x β₀ β c) (pow σ (K0 ρ)) =
      ENNReal.ofReal (Real.exp c * layerLen ρ v x β₀ β) := fun β c => by rw [len, e, rel_srcSum]
  refine ⟨fun _ _ => le_sup_right, layer_mono ρ v x β₀, fun c c' hc => ?_, layer_le ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact pow_mono (sup_le_sup_right (ρ.monoU (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.rel_mono_left (layer_mono ρ v x β₀ hβ le_rfl) _)
  · have low := rel_srcSum_sup ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (layer_le ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := rel_srcSum_sup ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := plain ρ σ c') (pow_mono le_sup_right) le_sup_right, ρ.M.rel_sup_left, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def image (ρ : LengthRealization A.r) (v : Matrix σ ι ℚ) (x : ι → LeveledPartitionParty Bit) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  cols v (ρ.U ∘ fun i => ⟨A.pc (partitionRay (x i) a), a * β₀ i⟩) ⊔ pow σ (K0 ρ)

omit [DecidableEq σ] in
theorem layer_le_image {a : ℝ} (ha : 0 < a) (β : ℝ) : layer ρ v x β₀ β (a * β) ≤ image ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (col_mono _ (cut_le ρ _ _ _ _ ha.le)).trans ((col_sup_le _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact col_le_cols v (ρ.U ∘ fun i => ⟨A.pc (partitionRay (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem image_span (h : Level0 r) (hx : ∀ i, ChainPartitionOn I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (image ρ v x β₀ a)
      ((B.sup fun β => layer ρ v x β₀ β (a * β)) ⊔ pow σ (K0 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (inFrame h A (hx i)).cut_span (fun _ => by rw [partitionRay_at_zero]) (fun _ => by rw [partitionRay_at_zero])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [image]
  refine (rel_sup_le_add _ _ _ _).trans ?_
  rw [ρ.M.rel_of_le le_sup_right, add_zero]
  refine (rel_cols_le _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (col_sup_le _ _ _).trans (sup_le_sup_right (map_le_iff_le_comap.2 (Finset.sup_le fun b hb => ?_)) _)
  refine map_le_iff_le_comap.1 (le_trans ?_ (le_sup (f := fun β => layer ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (col_le_cols v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem value_eq (h : Level0 r) (hx : ∀ i, ChainPartitionOn I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * layerLen ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr LeveledPartitionParty.zero, 0⟩) (fun i => ⟨A.pc (partitionRay (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * layerLen ρ v x β₀ β :=
  (layers ρ v β₀ h hx).eq_integral ha (layer_le_image ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel_cols ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => image_span ρ v β₀ h hx ha

end AbcFoundations.Tiling.PureLayers
