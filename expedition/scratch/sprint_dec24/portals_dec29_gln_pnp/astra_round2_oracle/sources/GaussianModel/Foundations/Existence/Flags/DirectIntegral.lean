import GaussianModel.Foundations.Existence.Flags.Barycentre
import GaussianModel.Foundations.Existence.Flags.Images
import GaussianModel.Foundations.Existence.Flags.FiniteSums

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {L : Lin} [Tensor L] [Complete L] {ι : Type} [Finite ι] {T Ω I : Type*} [MeasurableSpace T] {u : Label L T} {S : Set Site}
  {y z : T → Flag (L.Sub ι)} {Y Z : Flag (L.Sub ι)} {a b : ℝ}

theorem hasIntegral_div {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {u v : Label L G} (o : u.In (On S)) (k : v.In (On Sᶜ)) {V} (h : MeasurableSet V) : u.HasIntegral (fun g => v ((· * g⁻¹) ⁻¹' V)) ((v * u⁻¹) V) := by
  have i V V' := On.indep_compl (o V) (k V')
  have e : v * u⁻¹ = (u.prod v i).map Prod.snd * ((u.prod v i).map Prod.fst)⁻¹ := by rw [Label.prod_snd, Label.prod_fst]
  rw [e, Label.inv_map, Label.map_mul_map, Label.map_apply _ h]
  exact u.hasIntegral_prod v i (W := (fun p => p.2 * p.1⁻¹) ⁻¹' V) (h.preimage (by fun_prop))

theorem integral_of_steps (o : u.In (On S)) (k : ∀ t s, On Sᶜ (y t s)) (h : ∀ t, (y t).LawSupportedIn (Icc a b)) (m : ∀ s, StronglyMeasurable (y · s)) :
    Integral u S y (flagIntegral u y) := by
  have i s := Label.hasIntegral (m s) o (k · s); have e t := lawSupportedIn_Icc_iff.1 (h t)
  refine ⟨o, k, ⟨a, b, h⟩, fun s => ⟨(i s).1, Classical.epsilon_spec (p := fun Y : Flag _ => ∀ s, u.integral (y · s) = Y s) ⟨ofSteps (fun s => u.integral (y · s))
    (.of_bounded (fun s r l => (i r).le (i s) fun t => (y t).antitone l) ((i a).unique .top fun t => (e t).1) ((i (b + 1)).unique .bot fun t => (e t).2 _ (by simp)))
    fun s => tendsto_rk (tendsto_iff_seq_tendsto.2 fun r l => ?_), fun _ => rfl⟩ s⟩⟩
  exact (i s).tendsto (fun n => i (r n)) fun t => ((y t).tendsto_lt s).comp l

theorem Random.integral (h : Random y a b) (o : u.In (On S)) (k : ∀ t s, On Sᶜ (y t s)) : Integral u S y (flagIntegral u y) :=
  integral_of_steps o k h.lawSupportedIn₂ (measurable_step h.measurable)

namespace Integral

theorem const (o : u.In (On S)) (k : ∀ s, On Sᶜ (Y s)) (h : Bdd Y) : Integral u S (fun _ => Y) Y :=
  ⟨o, fun _ => k, h.imp fun _ => .imp fun _ h _ => h, fun s => Label.hasIntegral_on o (k s)⟩

theorem ind {A : T → L.Sub ι} {X} (o : u.In (On S)) (k : ∀ t, On Sᶜ (A t)) (h : u.HasIntegral A X) : Integral u S (fun t => .ind (A t)) (.ind X) :=
  ⟨o, fun t => (isLat_class _).ind (k t), ⟨0, 1, fun _ => lawSupportedIn_Icc_iff.2 (by simp only [ind_apply]; grind)⟩, fun s => by
    simp only [ind_apply]; split_ifs; exacts [.top, h, .bot]⟩

variable (h : Integral u S y Y) (k : Integral u S z Z)
include h

omit [Complete L] in
theorem congr (e : ∀ t, y t = z t) : Integral u S z Y := funext e ▸ h

theorem comp {φ} (s : Score φ) : Integral u S (fun t => (y t).comp φ s) (Y.comp φ s) := by
  have ⟨a, b, m⟩ := h.bounded
  refine ⟨h.label, fun t => In.comp (h.on t) (isLat_class _) s, ⟨_, _, fun t => (m t).comp s measurableSet_Icc s.mono.mapsTo_Icc⟩, fun r => ?_⟩
  obtain e | e | ⟨a, e⟩ := s.cases r <;> simp only [comp_eq_on, e, on_Ici, ofPred_false, ofPred_true, on_empty, Flag.on_univ]
  exacts [.bot, .top, h.step a]

theorem smul (c : ℝ) : Integral u S (fun t => c • y t) (c • Y) := h.comp _

theorem copy (g : Equiv.Perm Site) (f : ∀ s ∈ S, g s = s) : Integral u S (fun t => img (perm g) (y t)) (img (perm g) Y) :=
  ⟨h.label, fun t s => by simpa [g.image_compl, Site.image_of_fix f] using On.image (h.on t s) g, h.bounded.imp fun _ => .imp fun _ m t => (m t).map _,
    fun s => h.label.fixed f ▸ (h.step s).copy g⟩

theorem push {f : T → Op (L.Sub ι)} {F : Op (L.Sub ι)} (p : ∀ t, 0 ≤ y t) (o : ∀ t s, On Sᶜ (f t (y t s))) (e : ∀ s, u.HasIntegral (fun t => f t (y t s)) (F (Y s))) :
    Integral u S (fun t => Flags.push (f t) (y t)) (Flags.push F Y) := by
  have ⟨a, b, m⟩ := h.bounded
  refine ⟨h.label, fun t => in_push (P := (On Sᶜ ·)) (Class.top _) (o t), ⟨0, max b 0, fun t =>
    lawSupportedIn_push _ (lawSupportedIn_Icc_iff₃.2 ⟨p t, (lawSupportedIn_Icc_iff₃.1 (m t)).2.trans (const_mono (by simp))⟩) (by simp)⟩, fun s => ?_⟩
  obtain l | l := le_or_gt s 0
  · simp only [step_eq_top (push_nonneg _ (p _)) l, step_eq_top (push_nonneg F (const_le_iff.2 ((h.step 0).unique .top fun t => step_eq_top (p t) le_rfl))) l]; exact .top
  · simpa only [push_apply l] using e s

theorem meanOn_eq {A X} (i : u.HasIntegral A X) : (Measurable fun t => (y t).meanOn (A t)) ∧ Y.meanOn X = ∫ t, (y t).meanOn (A t) ∂u.law := by
  have ⟨a, b, m⟩ := h.bounded
  have e (y : Flag (L.Sub ι)) A : Integrates (fun s => rk (y s ⊓ A) - rk ((0 : Flag (L.Sub ι)) s ⊓ A)) (y.meanOn A) :=
    (y.integrates_meanOn A).congr (fun s => by rw [Flag.zero_apply]; split_ifs <;> simp) rfl
  have p s := (h.step s).inf i; have q s := ((const h.label (isLat_class _).zero .zero).step s).inf i
  refine (integrates_integral (μ := u.law) (fun t => e (y t) (A t)) (fun s => ((continuous_rk.comp_stronglyMeasurable (p s).measurable).sub
    (continuous_rk.comp_stronglyMeasurable (q s).measurable)).measurable)
    (fun t s => (tendsto_rk ((tendsto_left ..).inf_nhds tendsto_const_nhds)).sub (tendsto_rk ((tendsto_left ..).inf_nhds tendsto_const_nhds))) _ (max |a| |b|)
    (fun t s => (abs_rk_sub_le ..).trans (dist_le_card ..)) fun t s l => by rw [step_outside (m t) l, sub_self]).imp_right fun j => (e Y X).unique j fun s => ?_
  rw [(p s).rk_eq, (q s).rk_eq, integral_sub (integrable_rk (p s).measurable) (integrable_rk (q s).measurable)]

theorem mean_eq : Y.mean = ∫ t, (y t).mean ∂u.law := by simpa using (h.meanOn_eq .top).2

theorem integrable_mean : Integrable (fun t => (y t).mean) u.law := by
  have ⟨a, b, m⟩ := h.bounded
  simpa using Integrable.of_bound (μ := u.law) (h.meanOn_eq .top).1.aestronglyMeasurable _ (.of_forall fun t => abs_meanOn_le_rk (m t) ⊤)

include k

omit [Complete L] in
theorem unique (e : ∀ t, y t = z t) : Y = Z := Flag.ext fun s => (h.step s).unique (k.step s) (by simp [e])

theorem le (l : ∀ t, y t ≤ z t) : Y ≤ Z := fun s => (h.step s).le (k.step s) (l · s)

omit [Complete L] in
theorem common : ∃ a b, ∀ t, (y t).LawSupportedIn (Icc a b) ∧ (z t).LawSupportedIn (Icc a b) :=
  let ⟨a, b, m⟩ := h.bounded; let ⟨c, d, n⟩ := k.bounded; ⟨min a c, max b d, fun t => ⟨(m t).mono (by grind), (n t).mono (by grind)⟩⟩

theorem inf : Integral u S (fun t => y t ⊓ z t) (Y ⊓ Z) := ⟨h.label, fun t s => Class.inf _ (h.on t s) (k.on t s),
  (h.common k).imp fun _ => .imp fun _ m t => lawSupportedIn_inf (m t).1 (m t).2, fun s => (h.step s).inf (k.step s)⟩

theorem sup : Integral u S (fun t => y t ⊔ z t) (Y ⊔ Z) := ⟨h.label, fun t s => Class.sup _ (h.on t s) (k.on t s),
  (h.common k).imp fun _ => .imp fun _ m t => lawSupportedIn_sup (m t).1 (m t).2, fun s => (h.step s).sup (k.step s)⟩

theorem dist_eq : dist Y Z = ∫ t, dist (y t) (z t) ∂u.law := let ⟨a, b, m⟩ := h.common k
  (integrates_dist Y Z).unique (integrates_integral (fun t => integrates_dist (y t) (z t)) (fun s => ((h.step s).measurable.dist (k.step s).measurable).measurable)
    (fun _ _ => (tendsto_left ..).dist (tendsto_left ..)) _ (max |a| |b|) (fun _ _ => (abs_dist ..).trans_le (dist_le_card ..))
    fun t s l => by rw [step_outside (m t).1 l, step_outside (m t).2 l, dist_self]).2 fun s => (h.step s).dist_eq (k.step s)

theorem pair_eq : pair Y Z = ∫ t, pair (y t) (z t) ∂u.law := let ⟨_, _, m⟩ := h.common k
  (integrates_pair Y Z).unique (integrates_integral_pair (fun t => (m t).1) (fun t => (m t).2) fun s => (h.meanOn_eq (k.step s)).1)
    fun s => by rw [h.mean_eq, (h.meanOn_eq (k.step s)).2]

theorem add : Integral u S (fun t => y t + z t) (Y + Z) := by
  have ⟨a, b, m⟩ := h.common k
  have i := integral_of_steps h.label (fun t => In.add (h.on t) (k.on t) (isLat_class _) (On.closed ..)) (fun t => lawSupportedIn_Icc_add (m t).1 (m t).2) fun s =>
    stronglyMeasurable_of_tendsto atTop (fun F : Finset ℚ => (Label.HasIntegral.finsetInf (s := F) (A := fun t q => y t q ⊔ z t (s - q))
      fun q _ => (h.step q).sup (k.step (s - q))).measurable) (tendsto_pi_nhds.2 fun t => tendsto_finset_inf_glb _)
  rwa [add_eq (fun a b => ((h.step a).inf (k.step b)).le (i.step _) fun t => inf_le_add _ _ le_rfl)
    (by simp [i.mean_eq, h.mean_eq, k.mean_eq, integral_add h.integrable_mean k.integrable_mean])]

omit h k

theorem fsum {s : Finset I} {y : T → I → Flag (L.Sub ι)} {Y : I → Flag (L.Sub ι)} (o : u.In (On S)) (h : ∀ i ∈ s, Integral u S (y · i) (Y i)) :
    Integral u S (fun t => Flags.fsum s (y t)) (Flags.fsum s Y) := by
  simp only [← Finset.mem_toList] at h; revert h
  by_terms s; · exact fun _ => const o (isLat_class _).zero .zero
  rename_i ih; rw [List.forall_mem_cons]; exact fun h => h.1.add (ih h.2)

theorem cut_div {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {u v : Label L G} {y : G → RankOneConstantFlag L} {Y} (h : Integral u S y Y) (p : ∀ g, 0 ≤ y g) (o : v.In (On Sᶜ)) {V} (m : MeasurableSet V) :
    Integral u S (fun g => Flags.push (cut v ((· * g⁻¹) ⁻¹' V)) (y g)) (Flags.push (cut (v * u⁻¹) V) Y) :=
  h.push p (fun g s => cut_mem o (h.on g s)) fun s => ((h.step s).sup (hasIntegral_div h.label o m.compl)).inf (hasIntegral_div h.label o m)

end Integral

theorem continuous_avg {α X : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] [TopologicalSpace X] {j} {y : X → Ω → Flag α} {l : X → Fin j → Ω}
    (c : ∀ i, Continuous fun x => y x (l x i)) : Continuous fun x => avg (y x) (l x) := by
  refine Continuous.const_smul (g := fun x => samples (y x) (l x)) ?_ (j : ℝ)⁻¹
  induction j with
  | zero => simpa using continuous_const
  | succ j ih => simp only [samples_succ]; exact (c 0).add (ih fun i => c i.succ)

theorem Integral.bary [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T] [MeasurableSpace Ω] [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {y : T → Ω → Flag (L.Sub ι)} {Y : Ω → Flag (L.Sub ι)} (h : ∀ ω, Integral u S (y · ω) (Y ω))
    (c : Continuous y.uncurry) (m : ∀ t ω, (y t ω).LawSupportedIn (Icc a b)) :
    Continuous Y ∧ Random Y a b ∧ Integral u S (fun t => Flags.bary μ (y t)) (Flags.bary μ Y) := by
  have r t : Random (y t) a b := .of_continuous (c.uncurry_left t) (m t)
  have C : Continuous Y := continuous_iff_continuous_dist.2 <| by
    simp only [(h _).dist_eq (h _)]
    exact continuous_of_dominated (fun p => ((c.uncurry_right p.1).dist (c.uncurry_right p.2)).aestronglyMeasurable)
      (fun p => .of_forall fun t => (abs_dist ..).trans_le (dist_le_width (m t p.1) (m t p.2))) (integrable_const _)
      (.of_forall fun t => (c.uncurry_left t).fst'.dist (c.uncurry_left t).snd')
  have o := (h (nonempty_of_isProbabilityMeasure μ).some).label
  have R : Random Y a b := .of_continuous C fun ω => lawSupportedIn_Icc_iff₃.2 ⟨(const o ((isLat_class _).const a) (.const a)).le (h ω) fun t => (lawSupportedIn_Icc_iff₃.1 (m t ω)).1,
    (h ω).le (const o ((isLat_class _).const b) (.const b)) fun t => (lawSupportedIn_Icc_iff₃.1 (m t ω)).2⟩
  have e := continuous_bary (μ := μ) r fun ω => c.uncurry_right ω
  have i := (Random.of_continuous e fun t => (r t).lawSupportedIn_barycentre).integral o fun t => (r t).in_bary (isLat_class _) (On.closed ..) fun ω => (h ω).on t
  have k j (l : Fin j → Ω) : Integral u S (fun t => samples (y t) l) (samples Y l) := by
    induction j with
    | zero => simpa using const (ι := ι) o (isLat_class _).zero .zero
    | succ j ih => simp only [samples_succ]; exact (h _).add (ih _)
  refine ⟨C, R, ?_⟩
  rwa [dist_le_zero.1 (le_of_tendsto_of_tendsto (R.tendsto_dist (μ := μ) (flagIntegral u fun t => Flags.bary μ (y t)))
    (Real.sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat (rk (⊤ : L.Sub ι) * (max |a| |b| ^ 2 * rk (⊤ : L.Sub ι)))).sqrt) ((eventually_gt_atTop 0).mono fun j p => ?_))]
  have d (l : Fin j → Ω) : dist (avg Y l) _ = ∫ t, dist (avg (y t) l) _ ∂_ := ((k j l).smul _).dist_eq i
  have n : Integrable (fun p : (Fin j → Ω) × T => dist (avg (y p.2) p.1) (Flags.bary μ (y p.2))) ((Measure.pi fun _ => μ).prod u.law) :=
    .of_bound ((continuous_avg fun i => c.comp₂ continuous_snd (continuous_apply i).fst').dist e.snd').aestronglyMeasurable _
      (.of_forall fun x => (abs_dist ..).trans_le (dist_le_width (((r _).avg p).lawSupportedIn₂ _) (r _).lawSupportedIn_barycentre))
  simp only [d]; rw [integral_integral_swap n]
  exact (integral_mono n.integral_prod_right (integrable_const _) fun t => (r t).integral_dist_avg p).trans (by simp)

end GaussianFoundations.Existence.Flags
