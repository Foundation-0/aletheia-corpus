import GaussianModel.Foundations.Flag.Subquotient

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {y z : Flag α} {S T : Set ℝ} {φ : ℝ → ℝ} {a b s t : ℝ} {P : α → Prop}

theorem LawSupportedIn.mono (h : y.LawSupportedIn S) (l : S ⊆ T) : y.LawSupportedIn T := Eventually.mono h l

theorem LawSupportedIn.step_eq (h : y.LawSupportedIn S) (e : ∀ x ∈ S, s ≤ x ↔ t ≤ x) : y s = y t := by
  have : rk (y s) = rk (y t) := by simp only [← law_Ici]; exact measureReal_congr (Eventually.set_eq (Eventually.mono h e))
  obtain l | l := le_total s t
  exacts [(eq_of_le_of_rk_le (y.antitone l) this.le).symm, eq_of_le_of_rk_le (y.antitone l) this.ge]

theorem lawSupportedIn_Ici_iff : y.LawSupportedIn (Ici a) ↔ y a = ⊤ := by
  rw [← dist_eq_zero, dist_of_le le_top, ← law_Iio, measureReal_eq_zero_iff, ← compl_Ici]; rfl
theorem lawSupportedIn_Iio_iff : y.LawSupportedIn (Iio a) ↔ y a = ⊥ := by rw [← rk_eq_zero, ← law_Ici, measureReal_eq_zero_iff, ← compl_Iio]; rfl

theorem lawSupportedIn_Iic_iff : y.LawSupportedIn (Iic b) ↔ ∀ t > b, y t = ⊥ :=
  ⟨fun h _ l => lawSupportedIn_Iio_iff.1 (h.mono (Iic_subset_Iio.2 l)), fun h =>
    (ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun l => lawSupportedIn_Iio_iff.2 (h q l)).mono fun _ h => le_of_forall_lt_rat_imp_le fun q l => le_of_lt (h q l)⟩

theorem lawSupportedIn_Icc_iff : y.LawSupportedIn (Icc a b) ↔ y a = ⊤ ∧ ∀ t > b, y t = ⊥ := eventually_and.trans (and_congr lawSupportedIn_Ici_iff lawSupportedIn_Iic_iff)

theorem LawSupportedIn.comp (H : y.LawSupportedIn S) (h : Score φ) (m : MeasurableSet T) (e : MapsTo φ S T) : (y.comp φ h).LawSupportedIn T := by
  rw [LawSupportedIn, law_comp]; exact (ae_map_iff h.mono.measurable.aemeasurable m).2 (H.mono e)

theorem lawSupportedIn_comp (y : Flag α) (h : Score φ) (m : MeasurableSet T) (e : ∀ x, φ x ∈ T) : (y.comp φ h).LawSupportedIn T :=
  LawSupportedIn.comp (S := univ) univ_mem h m fun x _ => e x

theorem LawSupportedIn.integrable (h : y.LawSupportedIn (Icc a b)) {f : ℝ → ℝ} (c : Continuous f) : Integrable f y.law :=
  Measure.restrict_eq_self_of_ae_mem h ▸ c.integrableOn_Icc

theorem LawSupportedIn.mean_mem (h : y.LawSupportedIn (Icc a b)) : y.mean ∈ Icc (rk (⊤ : α) * a) (rk (⊤ : α) * b) :=
  ⟨by simpa [mean] using integral_mono_ae (integrable_const a) y.integrable (Eventually.mono h fun _ h => h.1),
    by simpa [mean] using integral_mono_ae y.integrable (integrable_const b) (Eventually.mono h fun _ h => h.2)⟩

theorem d2_sq_le_dist (h : y.LawSupportedIn (Icc a b)) (h' : z.LawSupportedIn (Icc a b)) : d2 y z ^ 2 ≤ (b - a) * dist y z := by
  rw [d2_sq_eq_integral, dist_def, ← integral_const_mul]
  refine integral_mono_ae (memLp_sub y z).integrable_sq (((memLp_sub y z).integrable one_le_two).abs.const_mul _) ?_
  filter_upwards [ae_fst y z h, ae_snd y z h'] with p h h'
  rw [← sq_abs, sq]; gcongr ?_ * _; exact Real.dist_le_of_mem_Icc h h'

def IsFinite (y : Flag α) : Prop := (range y).Finite

theorem LawSupportedIn.isFinite (h : y.LawSupportedIn S) (f : S.Finite) : y.IsFinite := ((f.image y).insert ⊥).subset <| range_subset_iff.2 fun t => by
  by_cases n : (S ∩ Ici t).Nonempty
  · obtain ⟨s, m, l⟩ := exists_min_image _ id (f.inter_of_left _) n
    exact .inr ⟨s, m.1, h.step_eq fun x hx => ⟨le_trans m.2, fun e => l x ⟨hx, e⟩⟩⟩
  · exact .inl (lawSupportedIn_Iio_iff.1 (h.mono fun x hx => mem_Iio.2 (lt_of_not_ge fun l => n ⟨x, hx, l⟩)))

def round (δ R x : ℝ) : ℝ := δ * ⌊δ⁻¹ * max (min x R) (-R)⌋

theorem score_round_of_nonneg {δ : ℝ} (h : 0 ≤ δ) (R : ℝ) : Score (round δ R) :=
  (Score.mul h).comp (Score.floor.comp ((Score.mul (inv_nonneg.2 h)).comp ((Score.max _).comp (.min R))))

theorem finite_round {δ : ℝ} (h : 0 ≤ δ) (R : ℝ) : (range (round δ R)).Finite :=
  ((finite_Icc ⌊δ⁻¹ * -R⌋ ⌊δ⁻¹ * max R (-R)⌋).image fun k : ℤ => δ * k).subset <| range_subset_iff.2 fun x =>
    ⟨⌊δ⁻¹ * max (min x R) (-R)⌋, ⟨by gcongr; simp, by gcongr; simp⟩, rfl⟩

theorem round_mem {δ : ℝ} (h : 0 < δ) (R x : ℝ) : round δ R x ∈ Ioc (max (min x R) (-R) - δ) (max (min x R) (-R)) :=
  ⟨by have := (inv_mul_lt_iff₀ h).1 (Int.lt_floor_add_one (δ⁻¹ * max (min x R) (-R))); unfold round; linarith,
    (le_inv_mul_iff₀ h).1 (Int.floor_le _)⟩

theorem exists_round (y : Flag α) {ε : ℝ} (h : 0 < ε) : ∃ φ, Score φ ∧ (range φ).Finite ∧ ∫ x, (φ x - x) ^ 2 ∂y.law ≤ ε := by
  have : Tendsto (fun R => ∫ x, (round R⁻¹ R x - x) ^ 2 ∂y.law) atTop (𝓝 (∫ _, 0 ^ 2 ∂y.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (|x| + 1) ^ 2) ((eventually_ge_atTop 0).mono fun R l => ?_)
      ((eventually_ge_atTop 1).mono fun R l => .of_forall fun x => ?_) (y.memLp.abs.add (memLp_const 1)).integrable_sq (.of_forall fun x => .pow ?_ 2)
    · exact (((score_round_of_nonneg (inv_nonneg.2 l) R).mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable
    · obtain ⟨_, _⟩ := round_mem (δ := R⁻¹) (by positivity) R x; have := inv_le_one_of_one_le₀ l
      rw [norm_pow, Real.norm_eq_abs]; gcongr; generalize R⁻¹ = δ at *; grind
    · refine squeeze_zero_norm' ((eventually_gt_atTop |x|).mono fun R l => ?_) tendsto_inv_atTop_zero
      obtain ⟨_, _⟩ := round_mem (inv_pos.2 ((abs_nonneg x).trans_lt l)) R x
      rw [Real.norm_eq_abs]; generalize R⁻¹ = δ at *; grind
  obtain ⟨R, e, l⟩ := ((this.eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
  exact ⟨_, score_round_of_nonneg (inv_nonneg.2 l) R, finite_round (inv_nonneg.2 l) R, e⟩

theorem isFinite_comp (y : Flag α) (h : Score φ) (f : (range φ).Finite) : (y.comp φ h).IsFinite :=
  (y.lawSupportedIn_comp h f.measurableSet mem_range_self).isFinite f

theorem exists_finite (y : Flag α) {ε : ℝ} (h : 0 < ε) : ∃ φ h, (range φ).Finite ∧ d2 (y.comp φ h) y ≤ ε :=
  let ⟨φ, s, f, e⟩ := y.exists_round (pow_pos h 2)
  ⟨φ, s, f, le_of_sq_le_sq (by rwa [d2_comp_sq]) h.le⟩

theorem eq_const (h : ∀ t, y t = ⊤ ∨ y t = ⊥) : ∃ c, y = const c := by
  by_cases n : rk (⊤ : α) = 0
  · have := subsingleton_of_top_eq_bot (rk_eq_zero.1 n); exact ⟨0, ext fun _ => Subsingleton.elim ..⟩
  have e s t : rk (⊤ : α) * rk (y s ⊓ y t) - rk (y s) * rk (y t) = 0 := by obtain e | e := h s <;> simp [e]
  have v := hoeffding y y; simp only [e, integral_zero] at v
  refine ⟨y.mean / rk (⊤ : α), eq_of_le_pair (le_of_eq ?_)⟩
  simp only [← pair_self, pair_const_right, mean_const]; field_simp; linarith

structure Chain (P : α → Prop) (W : ℕ → α) (n : ℕ) : Prop where
  mono : Monotone W
  bot : W 0 = ⊥
  top : W n = ⊤
  mem (i) : P (W i)

theorem Chain.grades {W : ℕ → α} {n} (h : Chain P W n) : Grades (Finset.range n) (fun _ => 1) fun i => induce (W i) (W (i + 1)) :=
  grades_chain h.mono h.bot h.top

theorem Chain.refine {W : ℕ → α} {n} (h : Chain P W n) (hP : IsLat P) {F : Set α} (f : F.Finite) (m : ∀ X ∈ F, P X) :
    ∃ V m, Chain P V m ∧ range W ⊆ range V ∧ ∀ X ∈ F, ∀ i, V (i + 1) ≤ X ⊓ V (i + 1) ⊔ V i ∨ X ⊓ V (i + 1) ≤ V i := by
  induction F, f using Set.Finite.induction_on with
  | empty => exact ⟨W, n, h, le_rfl, by simp⟩
  | @insert X F _ _ ih =>
  obtain ⟨V, n, h, sub, d⟩ := ih fun Y hY => m Y (.inr hY)
  have := RankLattice.isModular (α := α)
  obtain ⟨U, e, o⟩ : ∃ U : ℕ → α, (∀ i, U (2 * i) = V i) ∧ ∀ i, U (2 * i + 1) = X ⊓ V (i + 1) ⊔ V i :=
    ⟨fun i => if i % 2 = 0 then V (i / 2) else X ⊓ V (i / 2 + 1) ⊔ V (i / 2), by simp, by simp [Nat.mul_add_div]⟩
  have c j : ∃ i, U j = V i ∧ U (j + 1) = X ⊓ V (i + 1) ⊔ V i ∨ U j = X ⊓ V (i + 1) ⊔ V i ∧ U (j + 1) = V (i + 1) := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    exacts [⟨i, .inl ⟨e i, o i⟩⟩, ⟨i, .inr ⟨o i, e (i + 1)⟩⟩]
  have b j : ∃ i, V i ≤ U j ∧ U j ≤ U (j + 1) ∧ U (j + 1) ≤ V (i + 1) := (c j).imp fun i e => by
    obtain e | e := e <;> simp [e, h.mono i.le_succ]
  refine ⟨U, 2 * n, ⟨monotone_nat_of_le_succ fun j => (b j).elim fun _ h => h.2.1, (e 0).trans h.bot, (e n).trans h.top, fun j => ?_⟩,
    sub.trans (range_subset_iff.2 fun i => ⟨_, e i⟩), forall_mem_insert.2 ⟨fun j => ?_, fun Y hY j => ?_⟩⟩
  · obtain ⟨i, e | e⟩ := c j <;> rw [e.1]
    exacts [h.mem i, hP.sup (hP.inf (m X (.inl rfl)) (h.mem _)) (h.mem i)]
  · obtain ⟨i, e | e⟩ := c j <;> rw [e.1, e.2]
    exacts [.inl (sup_le_sup_right (le_inf inf_le_left le_sup_left) _), .inr le_sup_left]
  · obtain ⟨i, b1, b2, b3⟩ := b j
    refine (d Y hY i).imp (fun l => ?_) fun l => ((inf_le_inf_left Y b3).trans l).trans b1
    rw [sup_comm, ← sup_inf_assoc_of_le _ b2, sup_comm]; exact le_inf ((b3.trans l).trans (sup_le_sup inf_le_left b1)) le_rfl

theorem induce_inf {A B X : α} (l : A ≤ B) (h : X ≤ A ∨ B ≤ X) (Y : α) : induce A B (X ⊓ Y) = induce A B X ⊓ induce A B Y := by
  ext; simp only [val_induce, Between.val_inf]; obtain h | h := h <;> order

structure Graded {ι : Type*} (P : α → Prop) (y : ι → Flag α) (W : ℕ → α) (n : ℕ) (c : ℕ → ι → ℝ) : Prop extends Chain P W n where
  const (k b) : (y b).map (induce (W k) (W (k + 1))) = const (c k b)

theorem exists_graded {ι : Type*} [Finite ι] {y : ι → Flag α} (hP : IsLat P) (f : ∀ b, (y b).IsFinite) (m : ∀ b, (y b).In P) (b : ι) :
    ∃ W n c, Graded P y W n c ∧ range (y b) ⊆ range W := by
  have start (A : Finset ℝ) : ∃ W n, Chain P W n ∧ ∀ t ∈ A, y b t ∈ range W := by
    induction A using Finset.induction_on_max with
    | empty => exact ⟨fun | 0 => ⊥ | _ + 1 => ⊤, 1, ⟨monotone_nat_of_le_succ (by simp), rfl, rfl, fun | 0 => hP.bot | _ + 1 => hP.top⟩, by simp⟩
    | insert a A lt ih =>
    obtain ⟨W, n, h, r⟩ := ih
    refine ⟨fun | 0 => ⊥ | i + 1 => W i ⊔ y b a, n + 1, ⟨monotone_nat_of_le_succ fun | 0 => bot_le | i + 1 => sup_le_sup_right (h.mono i.le_succ) _,
      rfl, by simp [h.top], fun | 0 => hP.bot | i + 1 => hP.sup (h.mem i) (m b a)⟩, (Finset.forall_mem_insert ..).2 ⟨⟨1, by simp [h.bot]⟩, fun t ht => ?_⟩⟩
    obtain ⟨i, e⟩ := r t ht
    exact ⟨i + 1, by simp [e, (y b).antitone (lt t ht).le]⟩
  obtain ⟨A, -, fA, e⟩ := Set.Finite.exists_subset_finite_image_eq (f b) (image_univ (f := y b)).ge
  obtain ⟨W, n, h, r⟩ := start fA.toFinset
  obtain ⟨V, n, h, sub, d⟩ := h.refine hP (finite_iUnion f) fun X hX => let ⟨b, t, e⟩ := mem_iUnion.1 hX; e ▸ m b t
  choose c hc using fun k b => eq_const (y := (y b).map (induce (V k) (V (k + 1)))) fun t => (d (y b t) (mem_iUnion.2 ⟨b, t, rfl⟩) k).imp
    (fun l => top_unique (Between.le_def.2 (by simpa [h.mono k.le_succ]))) fun l => bot_unique (Between.le_def.2 (by simpa [h.mono k.le_succ]))
  exact ⟨V, n, c, ⟨h, hc⟩, e ▸ image_subset_iff.2 fun t ht => sub (r t (by simpa))⟩

theorem sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {w : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) (x : ℕ → X) (n : ℕ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : X → ℝ, ∫ x, f x ∂μ = ∑ k ∈ .range n, w k * f (x k) :=
  ⟨∑ k ∈ .range n, (w k).toNNReal • Measure.dirac (x k), inferInstance, fun f => by
    rw [integral_finsetSum_measure fun _ _ => (integrable_dirac (by simp)).smul_measure_nnreal]; simp [NNReal.smul_def, h]⟩

namespace Graded
variable {ι : Type*} {y : ι → Flag α} {W : ℕ → α} {n k : ℕ} {c : ℕ → ι → ℝ} (h : Graded P y W n c) {b : ι}
include h

theorem induce_eq (k b t) : induce (W k) (W (k + 1)) (y b t) = if t ≤ c k b then ⊤ else ⊥ := by rw [← map_apply, h.const, const_apply]

theorem sup_eq (l : t ≤ c k b) : y b t ⊓ W (k + 1) ⊔ W k = W (k + 1) := by
  simpa [l, h.mono k.le_succ] using congrArg Between.val (h.induce_eq k b t)
theorem inf_le (l : c k b < t) : y b t ⊓ W (k + 1) ≤ W k := by
  simpa [l.not_ge, h.mono k.le_succ] using congrArg Between.val (h.induce_eq k b t)

theorem mem_of_lawSupportedIn (H : (y b).LawSupportedIn S) (ne : W k ≠ W (k + 1)) : c k b ∈ S := by
  have H := H.map (induce (W k) (W (k + 1)))
  have e : ∀ᵐ x ∂((y b).map (induce (W k) (W (k + 1)))).law, x = c k b :=
    h.const k b ▸ lawSupportedIn_comp _ _ (measurableSet_singleton (c k b)) fun _ => rfl
  by_contra n
  have := lawSupportedIn_Iio_iff (a := c k b).1 ((e.and H).mono fun x h => (n (h.1 ▸ h.2)).elim)
  exact ne.symm (by simpa [h.induce_eq, Between.ext_iff, h.mono k.le_succ] using this)

theorem integral (b : ι) (f : ℝ → ℝ) : ∫ x, f x ∂(y b).law = ∑ k ∈ .range n, (rk (W (k + 1)) - rk (W k)) * f (c k b) := by
  obtain ⟨μ, _, e⟩ := sum_dirac (fun k => sub_nonneg.2 (rk_mono (h.mono k.le_succ))) (c · b) n
  rw [← e, (y b).law_eq (μ := μ) fun t => ?_]
  rw [← integral_indicator_one measurableSet_Ici, e, ← h.grades.rk_eq (y b t)]
  exact Finset.sum_congr rfl fun k _ => by by_cases l : t ≤ c k b <;> simp [h.induce_eq, l, Between.rk_def, h.mono k.le_succ]

theorem integral_joint (r : range (y b) ⊆ range W) (b' : ι) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂joint (y b) (y b') = ∑ k ∈ .range n, (rk (W (k + 1)) - rk (W k)) * f (c k b, c k b') := by
  obtain ⟨μ, _, e⟩ := sum_dirac (fun k => sub_nonneg.2 (rk_mono (h.mono k.le_succ))) (fun k => (c k b, c k b')) n
  rw [← e, joint_eq (y b) (y b') (J := μ) fun s t => ?_]
  rw [← integral_indicator_one (by measurability), e, ← h.grades.rk_eq (_ ⊓ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨i, e⟩ := r (mem_range_self s)
  rw [induce_inf (h.mono k.le_succ) (e ▸ (le_or_gt i k).imp (h.mono ·) (h.mono ·))]
  by_cases l : s ≤ c k b <;> by_cases l' : t ≤ c k b' <;> simp [h.induce_eq, l, l', Between.rk_def, h.mono k.le_succ]

end Graded

end GaussianFoundations.Flag
