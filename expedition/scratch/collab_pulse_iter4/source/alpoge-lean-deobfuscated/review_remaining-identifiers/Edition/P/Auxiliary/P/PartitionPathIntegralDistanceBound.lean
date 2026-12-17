/- Reading edition
Defines a square-root entropy gap between partitions and, by induction over finite
breakpoint sets, bounds the distance between images of two adapted paths by the integral
of this gap along time.
-/

module
public import P.Auxiliary.P.PartitionPathScalingAndSplitting

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.BinaryEncoding
open MetricCone PartitionPath

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}

def entropyGap (I : Finset N) (Y Y' : ConfigPartition N) : ℝ := √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y)

theorem entropy_gap_nonneg (I : Finset N) (Y Y' : ConfigPartition N) : 0 ≤ entropyGap I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem entropy_gap_self (I : Finset N) (Y : ConfigPartition N) : entropyGap I Y Y = 0 := by simp [entropyGap]

theorem dist_unit_steps_of_le (m : PointModel N) {Z Y : ConfigPartition N} (hDataZ : Z.DependsOnlyOn I) (le : Z ≤ Y) :
    dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) = √(partitionEntropy I Z - partitionEntropy I Y) := by
  obtain ⟨hc, hEntropyRelation⟩ := compatible_F_and_pairing_of_le hDataZ le
  have sq : dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) ^ 2 = partitionEntropy I Z - partitionEntropy I Y := by
    rw [m.rep.dist_eq_quantileDist chainClosure_importedChain m.transform_limit_bound (admissible_F hDataZ) (admissible_F (hDataZ.trans le)) hc, dist_sq_eq_pairings hc.1 hc.2.1,
      (compatible_F_and_pairing_of_le hDataZ le_rfl).2, (compatible_F_and_pairing_of_le (hDataZ.trans le) le_rfl).2, hEntropyRelation]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem dist_embed_le_sqrt_sum (m : PointModel N) {Y Y' : ConfigPartition N} (hY : Y.DependsOnlyOn I) (hY' : Y'.DependsOnlyOn I) :
    dist (m.F (PartitionPath.F Y)) (m.F (PartitionPath.F Y')) ≤ entropyGap I Y Y' := by
  have hm : (Y ⊓ Y').DependsOnlyOn I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (PartitionPath.F (Y ⊓ Y')))).trans_eq ?_
  rw [dist_unit_steps_of_le m hm inf_le_left, dist_unit_steps_of_le m hm inf_le_right, entropyGap, add_comm]

def HasBreakpoints (x : PartitionPath N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem HasBreakpoints.mono {B B' : Finset ℝ} (h : HasBreakpoints x B) (le : B ⊆ B') : HasBreakpoints x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem exists_positive_breakpoints (h : x.AdaptedTo I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ HasBreakpoints x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra hNonzero
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => hNonzero (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact hNonzero (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem HasBreakpoints.combined_hypotheses {B : Finset ℝ} (h : HasBreakpoints x B) {a : ℝ} (ha : 0 ≤ a) :
    HasBreakpoints (combined_hypotheses a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show cut2 (fun t => x (t + a)) s = cut2 (fun t => x (t + a)) t
  rw [cut_out_in_weight_of_pos _ hs, cut_out_in_weight_of_pos _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem HasBreakpoints.eq_top_of_empty_breakpoints (h : HasBreakpoints x ∅) (on : x.AdaptedTo I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integral_Ioi_split_constant_head {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem dist_le_integral_of_breakpoints (m : PointModel N) (n : ℕ) : ∀ {x x' : PartitionPath N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.IsPosAdapted → x'.IsPosAdapted → x.AdaptedTo I → x'.AdaptedTo I → HasBreakpoints x B → HasBreakpoints x' B →
      IntegrableOn (fun t => entropyGap I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, entropyGap I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.eq_top_of_empty_breakpoints h ht, b'.eq_top_of_empty_breakpoints h' ht]
    simp [entropy_gap_self]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | hNonzero
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' hNonzero
    have ha : 0 < a := pos a (B.min'_mem hNonzero)
    have first : ∀ {y : PartitionPath N}, HasBreakpoints y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht hPowAux4 => hy t a ht hPowAux4 fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem hNonzero)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, hTailAdapted⟩ := tail_chain_and_adapted h ha.le
    obtain ⟨hTailChainPrime, rh'⟩ := tail_chain_and_adapted h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc hTailChainPrime hTailAdapted rh' (b.combined_hypotheses ha.le) (b'.combined_hypotheses ha.le)
    obtain ⟨fint, hIntegralEq⟩ := integral_Ioi_split_constant_head (f := fun t => entropyGap I (x t) (x' t)) (c := entropyGap I (x a) (x' a)) ha
      (fun t ht hPowAux4 => by simp only [first b t ht hPowAux4, first b' t ht hPowAux4])
      (fun t ht => by simp only [BinaryEncoding.combined_hypotheses, cut_out_in_weight_of_pos _ ht]) int
    refine ⟨fint, ?_⟩
    rw [map_eq_scaled_first_add_tail m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      map_eq_scaled_first_add_tail m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), hIntegralEq]
    refine (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ le)
    erw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (dist_embed_le_sqrt_sum m (h.pos a ha) (h'.pos a ha)) ha.le

theorem dist_le2 (m : PointModel N) (hx : x.IsPosAdapted) (hx' : x'.IsPosAdapted) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, entropyGap I (x t) (x' t) := by
  obtain ⟨B, hB, hBreakpointsSpec⟩ := exists_positive_breakpoints h
  obtain ⟨B', hB', hBreakpointsPrime⟩ := exists_positive_breakpoints h'
  exact (dist_le_integral_of_breakpoints m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (hBreakpointsSpec.mono Finset.subset_union_left) (hBreakpointsPrime.mono Finset.subset_union_right)).2

theorem dist_le_of_agree_after (m : PointModel N) (hx : x.IsPosAdapted) (hx' : x'.IsPosAdapted) (h : x.AdaptedTo I) (h' : x'.AdaptedTo I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → entropyGap I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (dist_le2 m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (entropy_gap_nonneg I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), entropy_gap_self]

end AuxiliaryTheory.BinaryEncoding
