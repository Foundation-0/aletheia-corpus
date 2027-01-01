import UniversalDet.IterationLocalSubsets
import UniversalDet.IterationLiftAtCut
import UniversalDet.LimitLiftChoice

/-!
# Concrete presentation data for an individual bounded iteration

B marks the chosen good cuts after collapse. Every proper prefix has
the earlier induction data. No regularity, rank estimate, homogeneity
or lift at the current endpoint is assumed here. Codes are the actual
graphs of coordinate names with empty labels omitted.
-/
namespace UniversalDet.Iteration.Frame
noncomputable section
open ZFSet Forcing Search.Code
variable {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z}
    {D G : Z} {C : Coding D T} {a : Alphabet C} {worlds : Tower C}
    {γ : Ord → Ord} {B : Ord → Prop} {i b c : Ord}

structure Concrete (a : Alphabet C) (worlds : Tower C) (γ : Ord → Ord)
    (B : Ord → Prop) where
  pres : T.Presentation
  realized : Realized D a worlds
  tokens : Tokens a worlds
  size : AtLeastThree worlds
  top : Q
  empty : ∀ i < T.endPt, T.read top i = ∅
  tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅
  literal : ∀ i ≤ T.endPt, ∀ p, C.code (T.proj i p) = takeBelow i.toZFSet (C.code p)
  direct : ∀ i ≤ T.endPt, B i → i ∈ C.cuts
  real : ∀ H, GenericOver a D H → Alphabet.fromWorld (C := C) H ∈ T.worlds
  all : ∀ g ∈ T.worlds, ∃ H, GenericOver a D H ∧ Alphabet.fromWorld (C := C) H = g
  early : ∀ H, GenericOver a D H → Earlier a worlds γ H
  columns : ∀ H, GenericOver a D H → SuccessorColumns a γ H

namespace Concrete
variable (w : Concrete a worlds γ B)
include w

theorem model : ModelsZF D := w.realized.exterior

theorem local_data (h : B T.endPt) (gen : GenericOver a D G) :
    Limit.LocalSubsets D G T.endPt ∧ Limit.Columns D G T.endPt := by
  have d := w.direct _ le_rfl h
  have r := w.real _ gen
  have e := w.early _ gen
  have s := w.columns _ gen
  exact ⟨limit_local_subsets w.pres w.model w.realized w.tokens gen r e s d,
    limit_columns w.model gen r e s (C.direct _ d).limit⟩

theorem bounded (h : B i) (hi : i < T.endPt) {x : Z} (hx : x ∈ a.earlier i) :
    ∃ k < i, x ∈ a.earlier k := by
  obtain ⟨p,rfl⟩ := C.range _ (mem_sep.mp hx).1
  have atI := (a.earlier_iff hi p).mp hx
  have eq := w.literal i hi.le p
  rw [atI] at eq
  obtain ⟨k,hk,small⟩ := Coding.supported (w.direct i hi.le h) _ (a.contains p)
  refine ⟨k,hk,(a.earlier_iff (hk.trans hi) p).mpr (code_injective w.pres a ?_)⟩
  rw [w.literal _ (hk.trans hi).le]
  ext z
  constructor
  · intro hz
    unfold takeBelow filterPairs at hz
    exact (mem_sep.mp hz).1
  · intro hz
    have hz' := eq ▸ hz
    unfold takeBelow filterPairs at hz'
    obtain ⟨_,u,v,rfl,hu⟩ := mem_sep.mp hz'
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    exact take_pair.mpr ⟨hz,Ordinal.toZFSet_mem_toZFSet_iff.mpr (small j hj ⟨v,hz⟩)⟩

theorem low (gen : GenericOver a D G) (h : B i) (hi : i < T.endPt) :
    a.earlier i ⊆ rankIn D i := by
  intro x hx
  obtain ⟨k,hk,hx'⟩ := w.bounded h hi hx
  have hr := (w.early _ gen).rank _ (w.direct _ hi.le h) k hk
  exact rankIn_iff.mpr ⟨w.model.trans _ C.known (mem_sep.mp hx).1,(rank_lt_of_mem hx').trans hr⟩

theorem earlier_of_low (hi : i < T.endPt) {x : Z}
    (hx : x ∈ C.poset) (r : x.rank < i) : x ∈ a.earlier i := by
  obtain ⟨p,rfl⟩ := C.range _ hx
  have eq := w.literal _ le_rfl p
  rw [w.pres.last] at eq
  apply (a.earlier_iff hi p).mpr
  apply code_injective w.pres a
  rw [w.literal i hi.le]
  ext z
  constructor
  · intro hz
    unfold takeBelow filterPairs at hz
    exact (mem_sep.mp hz).1
  · intro hz
    have hz' := eq ▸ hz
    unfold takeBelow filterPairs at hz'
    obtain ⟨_,u,v,rfl,hu⟩ := mem_sep.mp hz'
    obtain ⟨j,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    have lt := (Ordinal.rank_toZFSet j).symm.trans_lt ((first_lower hz).trans r)
    exact take_pair.mpr ⟨hz,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt⟩

theorem master_column (good : B b) (hbc : b < c) (hc : c < T.endPt)
    (g : Set Q) (hg : g ∈ T.worlds) :
    Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b) := by
  obtain ⟨H,gen,rfl⟩ := w.all _ hg
  have hb := hbc.trans hc
  have le : b + 1 ≤ c := Order.succ_le_iff.mpr hbc
  have h := le.trans_lt hc
  have early := w.early H gen
  have steps := w.columns H gen
  have low : (a.earlier b).rank ≤ b :=
    subset_vonNeumann.mp (fun _ k => (mem_inter.mp (w.low gen good hb k)).2)
  have small : a.earlier b ∈ rankIn D (γ (b+1)) := rankIn_iff.mpr
    ⟨a.earlier_mem w.model hb,(low.trans_lt (Order.lt_succ b)).trans_le (early.above hg steps h)⟩
  have ne : (a.earlier b).Nonempty := ⟨_,(a.earlier_iff hb _).mpr
    (proj_proj w.pres le_rfl hb.le w.top)⟩
  obtain ⟨f,hf,onto⟩ := steps.covers b h _ small ne
  have t := w.realized.evaluated _ h _ hg
  have eq : (worlds.atCut _ h _ hg).row.W = extension D (H ∩ a.earlier (b+1)) := by
    rw [filter_prefix_eq a h (worlds.atCut _ h _ hg).generic] at t
    exact ZFSet.ext fun x => (t x).trans (eval_extension _ _ x).symm
  rw [← eq] at hf
  have k := worlds.increasing _ _ le hc h _ hg
  rw [early.fixed _ h _ hg] at k
  exact ⟨γ b,(steps.advances b h).trans_le k,f,worlds.nested _ _ le hc h _ hg hf,onto⟩

end Concrete
end
end UniversalDet.Iteration.Frame
