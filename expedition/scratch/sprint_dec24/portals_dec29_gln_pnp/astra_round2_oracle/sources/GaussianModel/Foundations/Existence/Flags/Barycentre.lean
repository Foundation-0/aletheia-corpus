import GaussianModel.Foundations.Existence.Flags.MeasurableFamilies

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {a b a' b' c ε : ℝ} {y y' : Ω → Flag α} {z : Flag α} {j : ℕ}

theorem Bdd.abs_pair_sub (h : z.LawSupportedIn (Icc a b)) (u v : Flag α) : |pair u z - pair v z| ≤ max |a| |b| * dist u v := Flags.abs_pair_sub (h.mono (by grind)) u v

namespace Random

theorem of_continuous [TopologicalSpace Ω] [SecondCountableTopology Ω] [OpensMeasurableSpace Ω] (c : Continuous y) (h : ∀ ω, (y ω).LawSupportedIn (Icc a b)) : Random y a b :=
  ⟨c.stronglyMeasurable, h⟩

theorem const (h : z.LawSupportedIn (Icc a b)) : Random (fun _ : Ω => z) a b := ⟨stronglyMeasurable_const, fun _ => h⟩

variable (h : Random y a b)
include h

theorem comp {f : Ω' → Ω} (m : Measurable f) : Random (fun ω => y (f ω)) a b := ⟨h.measurable.comp_measurable m, fun _ => h.lawSupportedIn₂ _⟩
theorem widen (l : a' ≤ a) (l' : b ≤ b') : Random y a' b' := ⟨h.measurable, fun _ => (h.lawSupportedIn₂ _).mono (Icc_subset_Icc l l')⟩

theorem map {f : Map α β} (e : f.IsEmb) : Random (fun ω => (y ω).map f) a b :=
  ⟨(Isometry.of_dist_eq e.dist).continuous.comp_stronglyMeasurable h.measurable, fun _ => (h.lawSupportedIn₂ _).map f⟩

theorem smul (p : 0 ≤ c) : Random (fun ω => c • y ω) (c * a) (c * b) := ⟨h.measurable.const_smul c, fun _ => lawSupportedIn_Icc_smul (h.lawSupportedIn₂ _) p⟩

theorem add [CompleteSpace α] (k : Random y' a' b') : Random (fun ω => y ω + y' ω) (a + a') (b + b') :=
  ⟨h.measurable.add k.measurable, fun _ => lawSupportedIn_Icc_add (h.lawSupportedIn₂ _) (k.lawSupportedIn₂ _)⟩

theorem inf (k : Random y' a b) : Random (fun ω => y ω ⊓ y' ω) a b :=
  have d (u v w x : Flag α) : dist (u ⊓ v) (w ⊓ x) ≤ dist u w + dist v x :=
    (integrates_dist ..).le ((integrates_dist ..).add (integrates_dist ..)) fun _ => dist_inf_inf ..
  ⟨(LipschitzWith.uncurry (f := fun y z : Flag α => y ⊓ z) (fun z => .mk_one fun u v => by simpa using d u z v z) fun z => .mk_one fun u v => by
    simpa using d z u z v).continuous.comp_stronglyMeasurable (h.measurable.prodMk k.measurable), fun _ => lawSupportedIn_inf (h.lawSupportedIn₂ _) (k.lawSupportedIn₂ _)⟩

theorem measurable_meanOn (A) : Measurable fun ω => (y ω).meanOn A := by simpa using ((Bdd.ind A).continuous_pair.comp_stronglyMeasurable h.measurable).measurable

theorem bary_comp {f : Ω' → Ω} {ν} (m : MeasurePreserving f ν μ) : (bary ν fun ω => y (f ω)) = bary μ y := by
  simp only [bary, ← m.map_eq, integral_map m.aemeasurable (h.measurable_meanOn _).aestronglyMeasurable]

section
variable [IsFiniteMeasure μ]

theorem integrable {f : Flag α → ℝ} (C : ℝ) (l : ∀ u v : Flag α, u.LawSupportedIn (Icc a b) → v.LawSupportedIn (Icc a b) → |f u - f v| ≤ C * dist u v) :
    Integrable (fun ω => f (y ω)) μ := by
  obtain ⟨g, k, e⟩ := (LipschitzOnWith.of_dist_le' (f := f) (s := {u : Flag α | u.LawSupportedIn (Icc a b)}) fun u p v q => l u v p q).extend_real
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty Ω; · exact .of_isEmpty
  simp only [e (h.lawSupportedIn₂ _)]
  exact .of_bound (k.continuous.comp_stronglyMeasurable h.measurable).aestronglyMeasurable _ (.of_forall fun ω =>
    norm_le_norm_add_const_of_dist_le (k.dist_le_mul_of_le (dist_le_width (h.lawSupportedIn₂ ω) (h.lawSupportedIn₂ o))))

theorem integrable_pair (k : Bdd z) : Integrable (fun ω => pair (y ω) z) μ := let ⟨_, _, k⟩ := k; h.integrable _ fun u v _ _ => Bdd.abs_pair_sub k u v
theorem integrable_meanOn (A) : Integrable (fun ω => (y ω).meanOn A) μ := by simpa using h.integrable_pair (μ := μ) (.ind A)
theorem integrable_mean : Integrable (fun ω => (y ω).mean) μ := by simpa using h.integrable_meanOn (μ := μ) ⊤
theorem integrable_dist (z) : Integrable (fun ω => dist (y ω) z) μ := h.integrable (f := (dist · z)) 1 fun u v _ _ => by simpa using abs_dist_sub_le u v z

theorem integrable_norm : Integrable (fun ω => ‖y ω‖ ^ 2) μ := h.integrable (f := (‖·‖ ^ 2)) (2 * max |a| |b|) fun u v p q => by
  have p := Bdd.abs_pair_sub p u v; have q := Bdd.abs_pair_sub q u v
  simp only [pair_self, v.pair_comm u] at *; linarith [abs_sub_le (‖u‖ ^ 2) (pair u v) (‖v‖ ^ 2)]

theorem integrable_d2 (k : Bdd z) : Integrable (fun ω => d2 (y ω) z ^ 2) μ := by
  simp only [d2_sq]; exact (h.integrable_norm.sub ((h.integrable_pair k).const_mul 2)).add (integrable_const _)

end

variable [IsProbabilityMeasure μ]

theorem supermodular : Nullstellensatz.Supermodular (fun A => ∫ ω, (y ω).meanOn A ∂μ) a b := by
  have m ω := Nullstellensatz.supermodular_meanOn (h.lawSupportedIn₂ ω); have i := h.integrable_meanOn (μ := μ)
  refine ⟨by simp, fun X Y => ?_, fun {X Y} l => ?_, fun {X Y} l => ?_⟩
  · simpa [integral_add, i] using integral_mono ((i X).add (i Y)) ((i _).add (i _)) fun ω => (m ω).add_le X Y
  · simpa [integral_sub, i] using integral_mono (integrable_const _) ((i Y).sub (i X)) fun ω => (m ω).ge l
  · simpa [integral_sub, i] using integral_mono ((i Y).sub (i X)) (integrable_const _) fun ω => (m ω).le l

theorem integrates (k : Bdd z) : Integrates (fun t => ∫ ω, (y ω).meanOn (z t) ∂μ - if t ≤ 0 then ∫ ω, (y ω).meanOn ⊤ ∂μ else 0) (∫ ω, pair (y ω) z ∂μ) := by
  obtain ⟨_, _, k⟩ := k; simpa using integrates_integral_pair (μ := μ) h.lawSupportedIn₂ (fun _ => k) fun t => h.measurable_meanOn _

variable [CompleteSpace α]

theorem isShadow : IsShadow (fun _ => True) (fun A => ∫ ω, (y ω).meanOn A ∂μ) (bary μ y) := h.supermodular.isShadowOf isLat_true isClosed_univ
theorem lawSupportedIn_barycentre : (bary μ y).LawSupportedIn (Icc a b) := h.isShadow.lawSupportedIn_of_supermodular isLat_true h.supermodular
theorem bdd_bary : Bdd (bary μ y) := ⟨_, _, h.lawSupportedIn_barycentre⟩
theorem mean_bary : (bary μ y).mean = ∫ ω, (y ω).mean ∂μ := by simpa using (h.isShadow (μ := μ)).mean

theorem pair_le (k : Bdd z) : ∫ ω, pair (y ω) z ∂μ ≤ pair (bary μ y) z := h.isShadow.integral_le (h.integrates k) fun _ => trivial

theorem pair_comp {φ} (k : Score φ) : ∫ ω, pair (y ω) ((bary μ y).comp φ k) ∂μ = pair (bary μ y) ((bary μ y).comp φ k) :=
  h.isShadow.integral_eq (h.integrates (h.bdd_bary.comp k))
    (Nullstellensatz.Shadow.in_comp (P := fun A => ∫ ω, (y ω).meanOn A ∂μ = (bary μ y).meanOn A) h.isShadow.eq (by simp) (by simp [h.mean_bary]) k)

theorem integral_pair_flagLog_barycentre : ∫ ω, pair (y ω) (flagLog (bary μ y)) ∂μ = pair (bary μ y) (flagLog (bary μ y)) := h.pair_comp _
theorem pair_bary : ∫ ω, pair (y ω) (bary μ y) ∂μ = ‖bary μ y‖ ^ 2 := by simpa using h.pair_comp (μ := μ) .id

theorem bary_mono (k : Random y' a' b') (l : ∀ ω, y ω ≤ y' ω) : bary μ y ≤ bary μ y' := h.isShadow.mono k.isShadow isLat_true h.supermodular fun X Y m => by
  have i := h.integrable_meanOn (μ := μ); have j := k.integrable_meanOn (μ := μ)
  rw [← integral_sub (i Y) (i X), ← integral_sub (j Y) (j X)]
  exact integral_mono ((i Y).sub (i X)) ((j Y).sub (j X)) fun ω => Nullstellensatz.Shadow.meanOn_sub_mono (l ω) m

theorem bary_smul (p : 0 ≤ c) : (bary μ fun ω => c • y ω) = c • bary μ y := by
  have e (E : Flag α) Z : (c • E).meanOn Z = c * E.meanOn Z := by simpa using E.pair_smul_left (ind Z) p
  rw [← ((h.isShadow (μ := μ)).smul isLat_true (by simp) p).shadowOf_eq]; simp only [bary, e, integral_const_mul]

theorem dist_bary_le (k : Random y' a b) : dist (bary μ y) (bary μ y') ≤ ∫ ω, dist (y ω) (y' ω) ∂μ := by
  have m := h.inf k
  simp only [dist_eq_inf]
  rw [integral_sub (h.integrable_mean.fun_add k.integrable_mean) (m.integrable_mean.const_mul 2), integral_add h.integrable_mean k.integrable_mean, integral_const_mul,
    h.mean_bary, k.mean_bary, ← m.mean_bary]
  gcongr; exact le_inf (m.bary_mono h fun _ => inf_le_left) (m.bary_mono k fun _ => inf_le_right)

end Random

variable [CompleteSpace α] [CompleteSpace β]

def samples (y : Ω → Flag α) (l : Fin j → Ω) : Flag α := (List.ofFn fun i => y (l i)).sum

def avg (y : Ω → Flag α) (l : Fin j → Ω) : Flag α := (j : ℝ)⁻¹ • samples y l

omit [MeasurableSpace Ω] in
@[simp] theorem samples_zero (l : Fin 0 → Ω) : samples y l = 0 := by simp [samples]

omit [MeasurableSpace Ω] in
theorem samples_succ (l : Fin (j + 1) → Ω) : samples y l = y (l 0) + samples y fun i : Fin j => l i.succ := by simp [samples]

theorem Random.samples (h : Random y a b) (j : ℕ) : Random (samples (j := j) y) (j * a) (j * b) := by
  induction j with
  | zero => simpa [funext samples_zero] using Random.const (Ω := Fin 0 → Ω) (lawSupportedIn_const (α := α) (a := 0))
  | succ j ih =>
    convert (h.comp (measurable_pi_apply 0)).add (ih.comp (f := fun (l : Fin (j + 1) → Ω) i => l i.succ) (by fun_prop)) using 1
    exacts [funext samples_succ, by push_cast; ring, by push_cast; ring]

theorem Random.avg (h : Random y a b) (p : 0 < j) : Random (avg (j := j) y) a b := by
  convert! (h.samples j).smul (c := (j : ℝ)⁻¹) (by positivity) using 1 <;> field_simp

variable [IsProbabilityMeasure μ]

theorem bary_const (z : Flag α) : (bary μ fun _ => z) = z := Nullstellensatz.IsShadow.shadowOf_eq ⟨fun _ => trivial, by simp, by simp, by simp⟩

theorem tendsto_bary {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {x : I → Ω → Flag α} (h : ∀ i, Random (x i) a b) (k : Random y a b)
    (t : ∀ ω, Tendsto (x · ω) l (𝓝 (y ω))) : Tendsto (fun i => bary μ (x i)) l (𝓝 (bary μ y)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).dist_bary_le k) ?_)
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ) _ (.of_forall fun i => ((h i).measurable.dist k.measurable).aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun ω => (abs_dist ..).trans_le (dist_le_width ((h i).lawSupportedIn₂ ω) (k.lawSupportedIn₂ ω))) (integrable_const _)
    (.of_forall fun ω => tendsto_iff_dist_tendsto_zero.1 (t ω))

theorem continuous_bary {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {x : T → Ω → Flag α} (h : ∀ t, Random (x t) a b) (c : ∀ ω, Continuous (x · ω)) :
    Continuous fun t => bary μ (x t) := continuous_iff_continuousAt.2 fun t => tendsto_bary h (h t) fun ω => (c ω).tendsto t

namespace Random
variable (h : Random y a b)
include h

theorem variance_step (k : Bdd z) (p : 0 ≤ c) : ∫ ω, d2 (y ω + z) ((c + 1) • bary μ y) ^ 2 ∂μ ≤ d2 z (c • bary μ y) ^ 2 + max |a| |b| ^ 2 * rk (⊤ : α) := by
  have q : 0 ≤ c + 1 := by positivity
  have n ω : ‖y ω‖ ^ 2 ≤ rk (⊤ : α) * max |a| |b| ^ 2 := by
    simpa [Flag.norm_sq] using integral_mono_ae (y ω).integrable_sq (integrable_const (max |a| |b| ^ 2)) (Eventually.mono (h.lawSupportedIn₂ ω) fun x m => sq_le_sq' (by grind) (by grind))
  have i := (h.integrable_pair (μ := μ) k).const_mul 2; have i' := (h.integrable_pair (μ := μ) (h.bdd_bary (μ := μ))).const_mul (2 * (c + 1))
  have := integral_mono (μ := μ) ((h.add (.const k.choose_spec.choose_spec)).integrable_d2 ((h.bdd_bary (μ := μ)).smul (c + 1))) ((i.sub i').add
    (integrable_const (rk (⊤ : α) * max |a| |b| ^ 2 + ‖z‖ ^ 2 - 2 * (c + 1) * pair z (bary μ y) + ((c + 1) * ‖bary μ y‖) ^ 2))) fun ω => by
      simp only [d2_sq, Flag.norm_add_sq, pair_smul_right _ _ q, Flag.norm_smul _ q, Pi.add_apply, Pi.sub_apply]
      linear_combination n ω + 2 * (c + 1) * le_pair_add_left (y ω) z (bary μ y)
  rw [integral_add' (i.sub i') (integrable_const _), integral_sub' i i', integral_const_mul, integral_const_mul, h.pair_bary, integral_const, probReal_univ, one_smul] at this
  rw [d2_sq z, pair_smul_right _ _ p, Flag.norm_smul _ p]
  linear_combination this + 2 * h.pair_le (μ := μ) k + 2 * (bary μ y).pair_comm z + sq_nonneg ‖bary μ y‖

theorem variance (j : ℕ) : ∫ l : Fin j → Ω, d2 (Flags.samples y l) ((j : ℝ) • bary μ y) ^ 2 ∂.pi (fun _ => μ) ≤ j * (max |a| |b| ^ 2 * rk (⊤ : α)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have B := (h.bdd_bary (μ := μ)).smul
    have i := ((h.comp measurable_fst).add ((h.samples j).comp measurable_snd)).integrable_d2 (μ := μ.prod (.pi fun _ => μ)) (B (j + 1))
    have i' := (h.samples j).integrable_d2 (μ := .pi fun _ => μ) (B j)
    have := integral_mono i.integral_prod_right (i'.fun_add (integrable_const (max |a| |b| ^ 2 * rk (⊤ : α)))) fun l => by
      dsimp only; exact h.variance_step (μ := μ) ⟨_, _, (h.samples j).lawSupportedIn₂ l⟩ j.cast_nonneg
    rw [← integral_prod_symm _ i, integral_add i' (integrable_const _), integral_const, probReal_univ, one_smul,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0).integral_comp'] at this
    have e (l : Fin (j + 1) → Ω) : MeasurableEquiv.piFinSuccAbove _ 0 l = (l 0, fun i : Fin j => l i.succ) := rfl
    simp only [samples_succ, e] at this ⊢; push_cast; linarith

theorem large_numbers (p : 0 < j) : ∫ l : Fin j → Ω, d2 (Flags.avg y l) (bary μ y) ^ 2 ∂.pi (fun _ => μ) ≤ max |a| |b| ^ 2 * rk (⊤ : α) / j := by
  have (l : Fin j → Ω) : d2 (Flags.avg y l) (bary μ y) = (j : ℝ)⁻¹ * d2 (Flags.samples y l) ((j : ℝ) • bary μ y) := by
    rw [← d2_smul _ _ (by positivity), Flag.smul_smul _ (by positivity) (by positivity), inv_mul_cancel₀ (by positivity), Flag.one_smul]; rfl
  simp only [this, mul_pow, integral_const_mul]; grw [h.variance]; apply le_of_eq; field_simp

theorem integral_dist_avg (p : 0 < j) : ∫ l : Fin j → Ω, dist (Flags.avg y l) (bary μ y) ∂.pi (fun _ => μ) ≤ √(rk (⊤ : α) * (max |a| |b| ^ 2 * rk (⊤ : α)) / j) := by
  have m : MemLp (fun l : Fin j → Ω => dist (Flags.avg y l) (bary μ y)) 2 (.pi fun _ => μ) := .of_bound ((h.avg p).integrable_dist _).1 _
    (.of_forall fun l => (abs_dist ..).trans_le (dist_le_width ((h.avg p).lawSupportedIn₂ l) h.lawSupportedIn_barycentre))
  refine Real.le_sqrt_of_sq_le ((sub_nonneg.1 ((ProbabilityTheory.variance_nonneg ..).trans_eq (ProbabilityTheory.variance_eq_sub m))).trans ?_)
  have := rk_nonneg (⊤ : α)
  grw [mul_div_assoc, ← h.large_numbers (μ := μ) p, ← integral_const_mul]
  exact integral_mono m.integrable_sq (((h.avg p).integrable_d2 h.bdd_bary).const_mul _) fun _ => dist_sq_le ..

theorem tendsto_dist (z : Flag α) : Tendsto (fun j => ∫ l : Fin j → Ω, dist (Flags.avg y l) z ∂.pi fun _ => μ) atTop (𝓝 (dist (bary μ y) z)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun j p =>
    le_trans ?_ (h.integral_dist_avg (μ := μ) p)) (Real.sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat _).sqrt))
  simpa [integral_sub ((h.avg p).integrable_dist z)] using
    norm_integral_le_of_norm_le (f := fun l => dist (Flags.avg y l) z - dist (bary μ y) z) ((h.avg p).integrable_dist (μ := .pi fun _ => μ) (bary μ y)) (.of_forall fun l => abs_dist_sub_le ..)

theorem exists_avg (p : 0 < ε) : ∃ j > 0, ∃ l : Fin j → Ω, dist (bary μ y) (Flags.avg y l) < ε := by
  obtain ⟨j, q, d⟩ := ((eventually_gt_atTop 0).and ((h.tendsto_dist (μ := μ) (bary μ y)).eventually_lt_const (u := ε) (by simpa))).exists
  obtain ⟨l, e⟩ := exists_le_integral ((h.avg q).integrable_dist (μ := .pi fun _ => μ) (bary μ y))
  exact ⟨j, q, l, dist_comm (bary μ y) _ ▸ e.trans_lt d⟩

theorem in_bary {P : α → Prop} (l : IsLat P) (c : IsClosed {X | P X}) (m : ∀ ω, (y ω).In P) : (bary μ y).In P := by
  have k j (x : Fin j → Ω) : (Flags.samples y x).In P := by
    induction j with
    | zero => simpa using l.zero
    | succ j ih => rw [samples_succ]; exact (m _).add (ih _) l c
  exact (isClosed_in c).closure_subset (Metric.mem_closure_iff.2 fun _ p => let ⟨j, _, x, d⟩ := h.exists_avg p; ⟨_, (k j x).smul l _, d⟩)

theorem map_bary {f : Map α β} (e : f.IsEmb) : (bary μ y).map f = bary μ fun ω => (y ω).map f := by
  have k j (l : Fin j → Ω) : Flags.samples (fun ω => (y ω).map f) l = (Flags.samples y l).map f := by induction j <;> simp [samples_succ, e.map_add, *]
  refine (eq_of_dist_eq_zero (tendsto_nhds_unique ((h.map e).tendsto_dist _) ?_)).symm
  simpa only [Flags.avg, k, ← Flag.map_smul, e.dist, dist_self] using h.tendsto_dist (μ := μ) (bary μ y)

end Random

theorem Random.on_bary {L : Lin} [Sited L] [Complete L] {y : Ω → RankOneConstantFlag L} {S} (h : Random y a b) (o : ∀ ω t, On S (y ω t)) : ∀ t, On S (bary μ y t) :=
  h.in_bary (isLat_class _) (On.closed ..) o

end GaussianFoundations.Existence.Flags
