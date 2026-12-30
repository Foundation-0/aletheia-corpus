module

public import AbcConjecture.Foundations.Places.EnfloCube.Cube
public import AbcConjecture.Foundations.Places.EnfloCube.Span

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AbcFoundations.EnfloCube

variable (Z : Full) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : VolumeRealization LeveledPartitionParty.Plus (Z.Δ ℓ)) (hp : PairLaw LeveledPartitionParty.Plus (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem pure_ray {x : LeveledPartitionParty Name} (hx : x.Plus) (β : ℝ) : R.T.Pure (R.ray x β) :=
  (R.pure_ray isLeveledPartitionPartyClass_plus (Z.model.towers.laws ℓ hℓ) hp hx β).1

theorem span_ray_mem (v : Matrix ρ κ ℤ) {x : κ → LeveledPartitionParty Name} (hx : ∀ i, (x i).Plus) (b : κ → ℝ) :
    PP.Sub.span v (fun i => R.ray (x i) (b i)) ∈ R.T.C ρ ∧
      PP.Sub.span v (fun i => R.ray (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨Closed.span_mem_C v fun i => (pure_ray Z hℓ R hp (hx i) _).1,
    span_le_pow v fun i => (pure_ray Z hℓ R hp (hx i) _).2.1.trans (PP.Sub.pow_unit _).le⟩

theorem integral_rank_sat_slab_eq [DecidableEq ρ] {s : Sys Name ρ κ} (hs : s.Valid LeveledPartitionParty.Plus) :
    ∫ b, (R.T.rk (R.T.sat (R.raySpanAtHeight s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, bounds⟩ := R.integral_slab_le_and_le_integral_rank isLeveledPartitionPartyClass_plus (Z.model.towers.laws ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.scale ξ).Valid LeveledPartitionParty.Plus :=
    fun hξ => ⟨fun i => isLeveledPartitionPartyClass_plus.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => span_ray_mem Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (bounds _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => le_of_forall_mul_sub_le fun ξ hξ =>
        (bounds _ ξ (pos n) hξ).2.1.trans ((Z.model.towers.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotoneOn_ell_div (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((Closed.pure_sat (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := couplingLogRatioSumCost_le s.v
    refine le_of_forall_mul_sub_le (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (bounds 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_mul_sub_le Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → LeveledPartitionParty Name} (hx : ∀ i, (x i).Plus) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def rkAt (t : ℝ) : ℝ := R.T.rk (R.T.sat (PP.Sub.span v fun i => R.ray (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def shiftedSpanLength (t : ℝ) : ℝ := FiniteLengthSystem.lg (M := Z.M) (PP.Sub.span (intCastMatrix₂ ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitone_rkAt : Antitone (rkAt Z R v x b) := fun _ _ h =>
  rk_sat_mono (span_ray_mem Z hℓ R hp v hx _).1 (span_ray_mem Z hℓ R hp v hx _).1 (span_ray_mem Z hℓ R hp v hx _).2
    (span_mono v fun i => R.antitone_ray isLeveledPartitionPartyClass_plus (Z.model.towers.laws ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem antitone_shiftedSpanLength : Antitone (shiftedSpanLength Z v x b) := fun _ _ h =>
  FiniteLengthSystem.length_mono₂ (span_mono _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem rkAt_sub_le {ε : ℝ} (hε : 0 < ε) : rkAt Z R v x b (-ε) - rkAt Z R v x b 0 ≤
    ∑ i, (normalTail (x i).norm (b i - ε) - normalTail (x i).norm (b i)) := by
  have hf := Z.model.towers.laws ℓ hℓ
  refine (rk_span_sub_le v (fun i => pure_ray Z hℓ R hp (hx i) _) (fun i => pure_ray Z hℓ R hp (hx i) _)
    fun i => R.antitone_ray isLeveledPartitionPartyClass_plus hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.pure_ray isLeveledPartitionPartyClass_plus hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem lengthAt_sub_le_sum_normalTail {ε : ℝ} (hε : 0 < ε) : shiftedSpanLength Z v x b (-ε) - shiftedSpanLength Z v x b 0 ≤
    ∑ i, (normalTail (x i).norm (b i - ε) - normalTail (x i).norm (b i)) := by
  refine (length_span_sub_le _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.length_step_eq_normalTail isLeveledPartitionPartyClass_plus Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def cut (δ : ℝ) : Sys Name ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => LeveledPartitionParty.zero, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem valid_cut (δ : ℝ) : (cut v x b δ).Valid LeveledPartitionParty.Plus :=
  ⟨by rintro (i | j); exacts [hx i, isLeveledPartitionPartyClass_plus.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem rank_sat_slab_cut (δ t : ℝ) : R.T.rk (R.T.sat (R.raySpanAtHeight (cut v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else rkAt Z R v x b t := by
  rw [VolumeRealization.raySpanAtHeight, cut, span_fromCols_one v fun _ => R.ray_zero isLeveledPartitionPartyClass_plus (Z.model.towers.laws ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (span_ray_mem Z hℓ R hp v hx _).2, rk_sat_o]
  · rw [PP.Sub.pow_bot, sup_bot_eq, rkAt]

omit hℓ hp hx in
theorem joinDegreeIntegrand_cut (δ t : ℝ) : joinDegreeIntegrand (cut v x b δ).v (fun i => Z.F ((cut v x b δ).x i)) (cut v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else shiftedSpanLength Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : intCastMatrix₂ ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (intCastMatrix₂ ℚ v) 1 := by
    rw [intCastMatrix₂, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [joinDegreeIntegrand, colSpan_eq_span, cut, e, span_fromCols_one (V := (Z.F LeveledPartitionParty.zero).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, Fil.zero_step]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [PP.Sub.pow_top, sup_top_eq, FiniteLengthSystem.length_top_eq, Z.rep.mass, mul_one]
  · rw [PP.Sub.pow_bot, sup_bot_eq, shiftedSpanLength]

theorem intervalIntegral_rkAt {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, rkAt Z R v x b r = ∫ r in s..t, shiftedSpanLength Z v x b r := by
  refine intervalIntegral_eq_of_cut (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (antitone_rkAt Z hℓ R hp v hx b) (antitone_shiftedSpanLength Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [rank_sat_slab_cut Z hℓ R hp v hx] using
      (R.integral_slab_le_and_le_integral_rank isLeveledPartitionPartyClass_plus (Z.model.towers.laws ℓ hℓ) hp _ (valid_cut v hx b δ)).1
  · simp only [← joinDegreeIntegrand_cut]
    exact integrable_joinDegreeIntegrand Z.rep.mass (valid_cut v hx b δ).2 _ _
  · simp only [← joinDegreeIntegrand_cut, ← rank_sat_slab_cut Z hℓ R hp v hx]
    rw [integral_rank_sat_slab_eq Z hℓ R hp (valid_cut v hx b δ), ← Z.rep.deg _ (valid_cut v hx b δ), joinDeg_eq, jd]
end Cut

theorem rkAt_zero : rkAt Z R v x b 0 = shiftedSpanLength Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_normalTail (x i).norm (b i)).sub_const (normalTail (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (le_of_intervalIntegral_eq (antitone_rkAt Z hℓ R hp v hx b) (antitone_shiftedSpanLength Z v b)
      (intervalIntegral_rkAt Z hℓ R hp v hx b) tail fun _ => lengthAt_sub_le_sum_normalTail Z v hx b)
    (le_of_intervalIntegral_eq (antitone_shiftedSpanLength Z v b) (antitone_rkAt Z hℓ R hp v hx b)
      (fun h => (intervalIntegral_rkAt Z hℓ R hp v hx b h).symm) tail fun _ => rkAt_sub_le Z hℓ R hp v hx b)

end AbcFoundations.EnfloCube
