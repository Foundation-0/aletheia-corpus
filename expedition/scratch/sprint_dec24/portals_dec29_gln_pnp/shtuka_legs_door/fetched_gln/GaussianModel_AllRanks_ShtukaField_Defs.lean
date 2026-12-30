import GaussianModel.AllRanks.ShtukaField.Genericity
import Mathlib.Algebra.AlgebraicCard

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {W : AllFields τ L} {n : ℕ} [HasField n] {ι : Type} [Finite ι] {ε : ℝ}
  {j : SitedFieldEmbedding (Const L) Ω} {j' : SitedFieldEmbedding (Const L) Ω'} {T : FarModel Ω n} {T' : FarModel Ω' n}

variable (W j T) in
def IsGeneric : Prop := ∀ t : FarTest L n, t.value j T = genericCount W t

namespace IsGeneric
variable (h : IsGeneric W j T)
include h

theorem sameCounts (h' : IsGeneric W j' T') : SameCounts j T j' T' := fun t => (h' t).trans (h t).symm
theorem of_sameCounts (s : SameCounts j T j' T') : IsGeneric W j' T' := fun t => (s t).trans (h t)
theorem of_alike {T' : FarModel Ω n} (a : ∀ w, Alike (T w) (T' w)) : IsGeneric W j T' := h.of_sameCounts (.of_alike j a)
protected theorem map (i : SitedFieldEmbedding Ω Ω') : IsGeneric W (i.comp j) fun w l => i (T w l) := h.of_sameCounts (.of_emb j T i)
protected theorem scale (ξ : ℝ) : IsGeneric W j (T.scale ξ) := fun t => by rw [← t.value_scale, h, genericCount_scale]
protected theorem act {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) : IsGeneric W j (T.act g) := fun t => by rw [← t.value_act, h, genericCount_act W t m]

end IsGeneric

theorem isGeneric_ultralimit {I : Type} [Countable I] {𝒰 : Ultrafilter I} {E : I → Lin} [∀ i, Tensor (E i)] {j : ∀ i, SitedFieldEmbedding (Const L) (E i)}
    {T : ∀ i, FarModel (E i) n} (h : ∀ t : FarTest L n, Tendsto (fun i => t.value (j i) (T i)) 𝒰 (𝓝 (genericCount W t))) :
    IsGeneric W (.ulim 𝒰 j) fun w l => ulim 𝒰 (T · w l) := fun t => tendsto_nhds_unique (t.tendsto_value 𝒰 j T) (h t)

variable (W n) in
structure GenericPoint where
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  pt : ℕ → FarPoint n
  tendsto : Tendsto pt 𝒰 (generic W n)

namespace GenericPoint

theorem exists_mem {S : Set (FarPoint n)} (c : S.Countable) (h : ∃ᶠ x in generic W n, x ∈ S) : ∃ x : GenericPoint W n, ∀ i, x.pt i ∈ S := by
  obtain ⟨f, rfl⟩ := c.exists_eq_range h.exists
  have : (atTop ⊓ comap (fun i : ℕ => f i.unpair.1) (generic W n)).NeBot := (atTop_basis.inf ((basis_sets _).comap _)).neBot_iff.2 fun {p} m => by
    obtain ⟨_, ⟨i, rfl⟩, k⟩ := (h.and_eventually m.2).exists
    exact ⟨i.pair p.1, Nat.right_le_pair .., by simpa⟩
  obtain ⟨𝒰, l⟩ := exists_ultrafilter_le (atTop ⊓ comap (fun i : ℕ => f i.unpair.1) (generic W n))
  exact ⟨⟨𝒰, l.trans inf_le_left, _, tendsto_comap.mono_left (l.trans inf_le_right)⟩, fun _ => ⟨_, rfl⟩⟩

theorem exists_of_frequently {P : FarPoint n → Prop} (h : ∃ᶠ x in generic W n, P x) : ∃ x : GenericPoint W n, ∀ i, P (x.pt i) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝔸))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝔸)).symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) 𝔸) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : Countable Motives.Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ _).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  choose S sub c dense using fun α => (TopologicalSpace.IsSeparable.of_separableSpace {g | P ⟨g, α⟩ ∧ FarPoint.IsLinear ⟨g, α⟩}).exists_countable_dense_subset
  refine (exists_mem (W := W) (Set.countable_iUnion fun α => (c α).image (FarPoint.mk · α)) fun e => ?_).imp fun x m i => ?_
  · obtain ⟨V, v, G, g, near⟩ := eventually_prod_iff.1 <| eventually_inf_principal.1 <|
      (tendsto_generic_near W (l := 𝓝 1 ×ˢ generic W n ⊓ 𝓟 {q | FarPoint.IsLinear ⟨q.1 * q.2.g, q.2.α⟩}) (tendsto_inf_left tendsto_fst) (tendsto_inf_left tendsto_snd)
        (mem_inf_of_right (mem_principal_self _))).eventually e
    obtain ⟨x, p, g, lin⟩ := (h.and_eventually (g.and (eventually_isLinear W))).exists
    obtain ⟨y, v, m⟩ := mem_closure_iff_nhds.1 (dense x.α ⟨p, lin⟩) _ ((continuous_mul_const x.g⁻¹).tendsto' x.g 1 (by simp) v)
    exact near v g (by simpa using (sub _ m).2) (Set.mem_iUnion.2 ⟨x.α, y, m, by simp⟩)
  · obtain ⟨α, g, m, e⟩ := Set.mem_iUnion.1 (m i); exact e ▸ (sub α m).1

theorem tendsto_of_forall {E : Type*} {l : Filter E} {f : FarPoint n → E} (h : ∀ x : GenericPoint W n, Tendsto (f <| x.pt ·) x.𝒰 l) : Tendsto f (generic W n) l :=
  fun s m => by_contra fun e => let ⟨x, a⟩ := exists_of_frequently (not_eventually.1 e); let ⟨i, b⟩ := ((h x).eventually_mem m).exists; a i b

theorem exists_int {g : ℕ → GL (Fin n) 𝔸} (t : Tendsto g atTop (stableRecedingFilter n)) :
    ∃ x : GenericPoint W n, ∀ i, ∃ m α, ⟨g m, intDir α⟩ = x.pt i := by
  have : Countable (NumberField.RingOfIntegers (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  simpa using exists_mem (W := W) (Set.countable_range fun p : ℕ × _ => (⟨g p.1, intDir p.2⟩ : FarPoint n)) fun h =>
    let ⟨m, α, k⟩ := (t.eventually (eventually_exists_int W h)).exists; k ⟨(m, α), rfl⟩

instance instNonempty : Nonempty (GenericPoint W n) := (exists_int (tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop)).nonempty

variable (x : GenericPoint W n)

theorem isLinear : ∀ᶠ i in x.𝒰, (x.pt i).IsLinear := x.tendsto.eventually (eventually_isLinear W)

abbrev field : Lin := FieldUltrapower x.𝒰 L

def const : SitedFieldEmbedding (Const L) x.field := (udiag x.𝒰 L).comp (constants L).incl

def model : FarModel x.field n := fun w l => ulim x.𝒰 fun i => (x.pt i).model W w l

theorem isGeneric_scale (ξ : ℕ → ℝ) : IsGeneric W x.const fun w l => ulim x.𝒰 fun i => ((x.pt i).model W).scale (ξ i) w l := by
  rw [const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
  exact isGeneric_ultralimit fun t => ((tendsto_count W t).comp x.tendsto).congr fun i => ((x.pt i).sameCounts_scale W _ t).symm

theorem isGeneric : IsGeneric W x.const x.model := by
  rw [const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]; exact isGeneric_ultralimit fun t => (tendsto_count W t).comp x.tendsto

end GenericPoint

variable (W n) in
structure Far.Universal where
  x : GenericPoint W n
  lin : Lin
  [tensor : Tensor lin]
  [complete : Complete lin]
  incl : SitedFieldEmbedding lin x.field
  range_incl : incl.range = invariants x.const x.model

variable (W n) in
def Far.universal : Universal W n := Classical.choice <|
  Nonempty.map (fun x : GenericPoint W n => ⟨x, _, (invariants x.const x.model).incl, SubField.range_incl _⟩) inferInstance

variable (W n) in
def Sht : Lin := (universal W n).lin

namespace Sht

instance : Tensor (Sht W n) := (universal W n).tensor
instance : Complete (Sht W n) := (universal W n).complete

variable (W n) in
def incl : SitedFieldEmbedding (Sht W n) (universal W n).x.field := (universal W n).incl

theorem range_incl : (incl W n).range = invariants (universal W n).x.const (universal W n).x.model := (universal W n).range_incl

def gap (X : (Sht W n).Sub ι) (e : FarFormula L n ι) : ℝ := e.gap (universal W n).x.const (universal W n).x.model (incl W n X)

theorem incl_mem ⦃ι : Type⦄ [Finite ι] (X : (Sht W n).Sub ι) : invariants (universal W n).x.const (universal W n).x.model (incl W n X) :=
  range_incl.le ((incl W n).range_self X)

theorem gap_nonneg (X : (Sht W n).Sub ι) (e) : 0 ≤ gap X e := e.gap_nonneg ..

theorem exists_gap_lt (X : (Sht W n).Sub ι) (p : 0 < ε) : ∃ e, gap X e < ε := incl_mem X ε p

theorem dist_le_gap (X Y : (Sht W n).Sub ι) (e) : dist X Y ≤ gap X e + gap Y e := ((incl W n).dist_eq X Y).ge.trans (e.dist_le_gap ..)

variable (W n)

theorem exists_const : ∃ i : SitedFieldEmbedding (Const L) (Sht W n), ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), incl W n (i C) = (universal W n).x.const C :=
  (incl W n).exists_lift _ fun _ _ C => range_incl.ge (invariants_const _ _ C)

def const : SitedFieldEmbedding (Const L) (Sht W n) := (exists_const W n).choose

abbrev consts : SubField (Sht W n) := (const W n).range

@[simp] theorem incl_const (C : (Const L).Sub ι) : incl W n (const W n C) = (universal W n).x.const C := (exists_const W n).choose_spec C

theorem packings : (consts W n).HasPackings :=
  (SubField.HasPackings.of_image (k := ⊤) (constants L).incl (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact Integers.hasPackings le_rfl)).image _

instance isRich_const [HasCopies L] : IsRich (Const L) :=
  (SubField.Rich.of_hasSwaps (k := constants L) (Integers.hasPackings le_rfl) HasCopies.swaps le_rfl).isRich_lin

theorem swaps [HasCopies L] : (consts W n).Swaps ⊤ := .of_image (incl W n) <| (swaps_invariants (universal W n).x.const (universal W n).x.model).mono
  ((SitedFieldEmbedding.range_le _).2 fun _ _ C => ⟨_, (const W n).range_self C, incl_const W n C⟩) range_incl.le

theorem rich_shtuka_constants [HasCopies L] : (consts W n).Rich := ⟨packings W n, (swaps W n).mono le_rfl le_top⟩

instance [HasCopies L] : IsRich (Sht W n) := ⟨(packings W n).mono le_top, (swaps W n).mono le_top le_rfl⟩

end Sht

namespace IsGeneric
variable [Complete Ω] [Complete Ω'] (h : IsGeneric W j T) (h' : IsGeneric W j' T') (X : (Sht W n).Sub ι) {Y : Ω.Sub ι}

def emb : SitedFieldEmbedding (Sht W n) Ω := ((universal W n).x.isGeneric.sameCounts h).emb.after (Sht.incl W n) Sht.incl_mem

@[simp] theorem gap_emb (e : FarFormula L n ι) : e.gap j T (h.emb X) = Sht.gap X e := SameCounts.gap_emb _ (Sht.incl_mem X) e

variable {X} in
theorem emb_eq (m : ∀ ε > 0, ∃ e, Sht.gap X e < ε ∧ e.gap j T Y < ε) : h.emb X = Y := SameCounts.emb_eq _ m

variable {X} in
theorem emb_eq_of_le (l : ∀ e : FarFormula L n ι, e.gap j T Y ≤ Sht.gap X e) : h.emb X = Y :=
  h.emb_eq fun _ p => (Sht.exists_gap_lt X p).imp fun e a => ⟨a, (l e).trans_lt a⟩

@[simp] theorem emb_const (C : (Const L).Sub ι) : h.emb (Sht.const W n C) = j C := by
  rw [emb, PartialFieldEmb.after_apply, Sht.incl_const, SameCounts.emb_const]

theorem emb_mem : invariants j T (h.emb X) := fun _ p => by simpa using Sht.exists_gap_lt X p

theorem range_emb : h.emb.range = invariants j T := le_antisymm (h.emb.range_le.2 fun _ _ => h.emb_mem) fun _ _ Y y => by
  have s := h.sameCounts (universal W n).x.isGeneric
  obtain ⟨X, e⟩ := (Sht.incl W n).range_apply.1 (Sht.range_incl.ge (s.emb_mem y))
  exact h.emb.range_apply.2 ⟨X, h.emb_eq_of_le fun _ => by rw [Sht.gap, e, s.gap_emb y]⟩

theorem sameCounts_emb (s : SameCounts j T j' T') : s.emb (h.emb X) = h'.emb X := s.emb_eq_of_le (h.emb_mem X) (by simp)

theorem sameCounts_over : SameCounts h.emb T h'.emb T' := fun t => by
  simpa only [h.sameCounts_emb h', RankTest.value] using (h.sameCounts h').solCount_emb t.toLayout (h.emb_mem t.coeff)

theorem emb_map (i : SitedFieldEmbedding Ω Ω') : (h.map i).emb X = i (h.emb X) := emb_eq_of_le _ fun e => by rw [e.gap_emb, gap_emb]

theorem emb_alike {T' : FarModel Ω n} (h' : IsGeneric W j T') (a : ∀ w, Alike (T w) (T' w)) : h.emb X = h'.emb X :=
  h.emb_eq_of_le fun e => by rw [e.gap_eq_of_alike j a, gap_emb]

theorem tendsto_emb {I : Type*} {l : Filter I} {T' : I → FarModel Ω n} (h' : ∀ i, IsGeneric W j (T' i))
    (a : ∀ (w) (σ : Type) [Finite σ] (c : σ → Cond n), ∀ ε > 0, ∀ᶠ i in l, Akin ε (T' i w <| c ·) (T w <| c ·)) :
    Tendsto (fun i => (h' i).emb X) l (𝓝 (h.emb X)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨e, small⟩ := Sht.exists_gap_lt X (ε := ε / 4) (by positivity)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (half_pos p) (6 * e.weight)
  filter_upwards [eventually_all.2 fun b => a (e.kind b) _ e.label δ d] with i a
  linarith [le_of_abs_le (e.abs_gap_sub_le j d.le a (h.emb X)), e.dist_le_gap j (T' i) ((h' i).emb X) (h.emb X), h.gap_emb X e, (h' i).gap_emb X e]

theorem emb_congr {T' : FarModel Ω n} (h' : IsGeneric W j T') (e : T = T') : h.emb X = h'.emb X := by subst e; rfl

theorem emb_point {y : Point Ω Ω'} (o : y.Over j j') (h' : IsGeneric W j' fun w l => y (T w l)) : h'.emb X = y (h.emb X) :=
  h'.emb_eq_of_le fun e => ((h.sameCounts h').gap_point o e _).trans_eq (h.gap_emb X e)

attribute [irreducible] emb

end IsGeneric

abbrev GenericPoint.emb (x : GenericPoint W n) : SitedFieldEmbedding (Sht W n) x.field := x.isGeneric.emb

theorem Sht.exists_relabel (f : Pos → Pos) (m : Cond n → Cond n) (c : ∀ t : FarTest L n, genericCount W (t.relabel f fun _ => m) = genericCount W t) :
    ∃ σ : SitedFieldEmbedding (Sht W n) (Sht W n), ∀ {ι : Type} [Finite ι] (X : (Sht W n).Sub ι) (e : FarFormula L n ι), gap (σ X) (e.relabel f fun _ => m) = gap X e := by
  have h : IsGeneric W (universal W n).x.const fun w l => (universal W n).x.model (f w) (m l) :=
    fun t => by rw [← t.value_relabel _ f fun _ => m, (universal W n).x.isGeneric, c]
  obtain ⟨σ, e⟩ := (incl W n).exists_lift h.emb fun _ _ X => range_incl.ge (invariants_relabel_le f (fun _ => m) (h.emb_mem X))
  exact ⟨σ, fun X _ => by rw [gap, e, Formula.gap_relabel, h.gap_emb]⟩

namespace Sht
variable [Complete Ω] (X : (Sht W n).Sub ι) (C : (Const L).Sub ι) (ξ : ℝ) (g : GL (Fin n) 𝔸)

variable (W n) in
def flow (ξ : ℝ) : SitedFieldEmbedding (Sht W n) (Sht W n) := (exists_relabel _ _ fun t => genericCount_scale W t ξ).choose

variable (W) in
open Classical in
def act (g : GL (Fin n) 𝔸) : SitedFieldEmbedding (Sht W n) (Sht W n) := if m : g ∈ linearGL n then (exists_relabel _ _ fun t => genericCount_act W t m).choose else .id _

theorem act_of_notMem {g} (m : g ∉ linearGL n) : act W g = .id _ := dite_eq_right m

theorem gap_flow (e : FarFormula L n ι) : gap (flow W n ξ X) (e.scale ξ) = gap X e := (exists_relabel _ _ fun t => genericCount_scale W t ξ).choose_spec X e
theorem gap_act {g} (m : g ∈ linearGL n) (e : FarFormula L n ι) : gap (act W g X) (e.act g) = gap X e := by
  rw [act, dite_eq_left m]; exact (exists_relabel _ _ fun t => genericCount_act W t m).choose_spec X e

theorem _root_.Grand.IsGeneric.emb_flow (h : IsGeneric W j T) : h.emb (flow W n ξ X) = (h.scale ξ).emb X :=
  ((h.scale ξ).emb_eq_of_le fun e => ((h.gap_emb _ (e.scale ξ)).trans (gap_flow X ξ e)).le).symm

theorem _root_.Grand.IsGeneric.emb_act {g} (m : g ∈ linearGL n) (h : IsGeneric W j T) : h.emb (act W g X) = (h.act m).emb X :=
  ((h.act m).emb_eq_of_le fun e => ((h.gap_emb _ (e.act g)).trans (gap_act X m e)).le).symm

theorem ext_emb {X Y : (Sht W n).Sub ι} (h : ∀ x : GenericPoint W n, x.isGeneric.emb X = x.isGeneric.emb Y) : X = Y := (Emb.eq_iff _).1 (h (universal W n).x)

@[simp] theorem flow_const : flow W n ξ (const W n C) = const W n C := ext_emb fun _ => by simp [IsGeneric.emb_flow]
@[simp] theorem act_const : act W g (const W n C) = const W n C := by
  by_cases m : g ∈ linearGL n
  exacts [ext_emb fun _ => by simp [IsGeneric.emb_act _ m], by rw [act_of_notMem m]; rfl]
@[simp] theorem flow_zero : flow W n 0 X = X := ext_emb fun _ => by rw [IsGeneric.emb_flow]; exact IsGeneric.emb_congr _ _ _ (by simp)
@[simp] theorem act_one : act W 1 X = X := ext_emb fun _ => by rw [IsGeneric.emb_act _ (one_mem _)]; exact IsGeneric.emb_congr _ _ _ (by simp)

theorem flow_flow (a b : ℝ) : flow W n a (flow W n b X) = flow W n (a + b) X :=
  ext_emb fun _ => by simp only [IsGeneric.emb_flow]; exact IsGeneric.emb_congr _ _ _ (FarModel.scale_scale ..)

theorem act_act {g h} (a : g ∈ linearGL n) (b : h ∈ linearGL n) : act W g (act W h X) = act W (g * h) X := ext_emb fun _ => by
  rw [IsGeneric.emb_act _ a, IsGeneric.emb_act _ b, IsGeneric.emb_act _ (mul_mem a b)]; exact IsGeneric.emb_congr _ _ _ (FarModel.act_act ..)

@[simp] theorem act_inv_act : act W g⁻¹ (act W g X) = X := by
  by_cases m : g ∈ linearGL n
  exacts [by simp [act_act X (inv_mem m) m], by rw [act_of_notMem m, act_of_notMem (mt inv_mem_iff.1 m)]; rfl]

@[simp] theorem act_act_inv : act W g (act W g⁻¹ X) = X := by simpa using act_inv_act X g⁻¹

theorem act_flow : act W g (flow W n ξ X) = flow W n ξ (act W g X) := by
  by_cases m : g ∈ linearGL n
  · exact ext_emb fun _ => by simp only [IsGeneric.emb_act _ m, IsGeneric.emb_flow]; exact IsGeneric.emb_congr _ _ _ (FarModel.act_scale ..)
  · rw [act_of_notMem m]; rfl

theorem continuous_flow : Continuous fun ξ => flow W n ξ X := continuous_iff_continuousAt.2 fun ξ => by
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  simp only [ContinuousAt, x.emb.isometry.tendsto_nhds_iff, Function.comp_def, IsGeneric.emb_flow]
  refine IsGeneric.tendsto_emb _ _ _ fun w σ _ c ε p => (eventually_abs_sub_lt ξ (half_pos p)).mono fun η l => ?_
  exact Akin.ulim (.of_forall fun i => (((x.pt i).akin_model_scale W η ξ w).comp c).mono (by linarith))

theorem continuous_act : Continuous fun g : linearGL n => act W g.1 X := continuous_iff_continuousAt.2 fun g => by
  suffices ∀ Y : (Sht W n).Sub ι, Tendsto (fun h : linearGL n => act W h.1 Y) (𝓝 1) (𝓝 Y) from
    ((this (act W g X)).comp ((continuous_mul_const g⁻¹).tendsto' g 1 (by simp))).congr fun h => (act_act X (h * g⁻¹).2 g.2).trans (by simp)
  obtain ⟨x⟩ : Nonempty (GenericPoint W n) := inferInstance
  simp only [x.emb.isometry.tendsto_nhds_iff, Function.comp_def, IsGeneric.emb_act _ (SetLike.coe_mem _)]
  refine fun Y => IsGeneric.tendsto_emb _ _ _ fun w σ _ c ε p =>
    ((continuous_subtype_val.tendsto (1 : linearGL n)).eventually (eventually_akin_act W c w p).curry).mono fun h a => ?_
  exact Akin.ulim ((((tendsto_lattice W).comp x.tendsto).eventually a).mono fun i a => a (x.pt i).α)

theorem continuousOn_act : ContinuousOn (fun g => act W g X) (linearGL n) := continuousOn_iff_continuous_domRestrict.2 (continuous_act X)

@[simp] theorem act_multGL (c : (Fld n)ˣ) : act W (multGL n c) X = X := ext_emb fun x => by
  rw [IsGeneric.emb_act _ (multGL_mem c)]
  exact IsGeneric.emb_alike _ _ _ fun w => Alike.ulim (x.isLinear.mono fun _ l => l.alike_act W c w)

theorem act_scalar (q : ℚˣ) : act W (ratGL (GeneralLinearGroup.scalar (Fin n) q)) X = X := by
  rw [ratGL, GeneralLinearGroup.map_scalar]; exact multGL_rat n q ▸ act_multGL X _

end Sht
end Grand
