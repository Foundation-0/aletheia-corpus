import Intrinsic.TraceSecond

/-! Narrow the ordinal-valued control functions to an explicitly
prescribed nonzero ordinal. Name the narrowing operation on a
sufficiently large *fixed* set of candidate functions. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Forcing Companion
open TA.Tuples
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {G K W : Z}

namespace SecondPlay

def narrow (I G f : Z) := filterPairs (prod I G)
  fun i k => pair i k ∈ f ∨ (k = ∅ ∧ ¬ ∃ a ∈ G, pair i a ∈ f)

theorem narrow_ready (m : ModelsZF D) (hi : I ∈ D) (hg : G ∈ D) (hw : W ∈ D) :
    Prepare D (fun _ M => ∀ f ∈ W, f ∈ M → narrow I G f ∈ M) := by
  have p : Formula3 (k := 2) (fun _ v f i k =>
    pair i k ∈ f ∨ (k = v 0 ∧ ¬ ∃ a ∈ v 1, pair i a ∈ f)) := by
    intro β j f i k; firstOrder
  have v : InModel D ![(∅ : Z),G] := by intro i; fin_cases i; exact m.empty; exact hg
  exact Prepare.graphs m hw (m.product hi hg) (@p) v

theorem narrow_fn (hz : (∅ : Z) ∈ G) (un : UniqueValues f) :
    IsFunc I G (narrow I G f) := by
  refine ⟨by unfold narrow filterPairs; exact sep_subset,?_⟩
  intro i hi
  by_cases h : ∃ a ∈ G, pair i a ∈ f
  · obtain ⟨a,ha,p⟩ := h
    refine ⟨a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,ha⟩,.inl p⟩,?_⟩
    intro b e
    have q := (pair_filterPairs.mp e).2
    exact un (q.resolve_right (fun k => k.2 ⟨a,ha,p⟩)) p
  · refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hz⟩,.inr ⟨rfl,h⟩⟩,?_⟩
    intro b e
    obtain ⟨a,q⟩ := pair_filterPairs.mp e
    exact (q.resolve_left (fun k => h ⟨_,(pair_mem_prod.mp a).2,k⟩)).1

end SecondPlay

theorem second_play_fixed (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hy : Y ∈ D) (ne : Y.Nonempty) (hx : X ∈ D) (tr : X.IsTransitive)
    (sub : CountableIn D Y ⊆ X) (hk : K ∈ CountableIn D X) (v : FineMeasure D Y V)
    (hg : G ∈ D) (o : G.IsOrdinal) (hz : (∅ : Z) ∈ G) :
    Prepare D (fun _ M => ∃ B ∈ CountableIn D X, K ⊆ B ∧ Hull B X ∧ M ∩ X ⊆ B ∧
      M ∩ Y ∈ B ∧ (∀ z ∈ B, z ∈ G → ∃ f ∈ M, IsFunc (CountableIn D Y) G f ∧ pair (M ∩ Y) z ∈ f) ∧
      ∀ A ∈ M, A ∈ powers D (CountableIn D Y) → (A ∈ V ↔ M ∩ Y ∈ A)) := by
  have hi := countable_in m hy
  have room := m.un (m.un hx hy) (m.power _ hi)
  obtain ⟨W,hw,tw,inc,J,hj,applyTo⟩ :=
    Prepare.realize m room (second_play m dc ta hy ne hx tr sub hk v)
  have xw : X ⊆ W := fun _ k => inc (mem_union.mpr (.inl (mem_union.mpr (.inl k))))
  have yw : Y ⊆ W := fun _ k => inc (mem_union.mpr (.inl (mem_union.mpr (.inr k))))
  have pw : powers D (CountableIn D Y) ⊆ W := fun _ k => inc (mem_union.mpr (.inr k))
  apply (Prepare.both m dc (Prepare.seed hw hj)
    (Prepare.both m dc (Language.prepare_hull m dc hw tw)
      (SecondPlay.narrow_ready m hi hg hw))).refine_of
  rintro _ _ _ M hm _ ⟨seed,hull,get⟩
  have small := trace_small m hw hm
  have j : J ⊆ M ∩ W := fun _ k => mem_inter.mpr ⟨seed k,(countable_parts hj).2 k⟩
  obtain ⟨B,hb,k,e,contains,point,ctl,tests⟩ := applyTo _ small j hull.closed
  rw [trace_restrict xw] at contains
  rw [trace_restrict yw] at point ctl tests
  refine ⟨B,hb,k,e,contains,point,?_,fun A ha h => tests _ (mem_inter.mpr ⟨ha,pw h⟩) h⟩
  intro z a g
  obtain ⟨f,hf,_,_,fn,q⟩ := ctl _ a (o.mem g)
  obtain ⟨fm,fw⟩ := mem_inter.mp hf
  refine ⟨_,get _ fw fm,SecondPlay.narrow_fn hz (isFunc_iff.mp fn).2.1,?_⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(pair_mem_prod.mp (fn.1 q)).1,g⟩,.inl q⟩

end
end UniversalDet.Intrinsic
