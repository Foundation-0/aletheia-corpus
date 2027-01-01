import MLReflect
import MLConclusion

/-! Separate the change of a forcing presentation, already proved,
    from extending a new generic through later stages of the iteration. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages Reread Tri
variable {D W G M P R q g K : Z} {i j κ : Ord} {α : Type} [Fintype α]

def Relift (D G : Z) (i j : Ord) :=
  ∀ H, Generic D (series D i).P (series D i).R H → extension D H = pre D G i →
    ∃ J, Generic D (series D j).P (series D j).R J ∧
      J ∩ (series D i).P = H ∧ extension D J = pre D G j

def Lifts (D G : Z) :=
  ∀ i j : Ord, i < j → j.toZFSet ∈ D → Relift D G i j

namespace Actual
variable (a : Actual D W G)
include a

theorem openRank (lift : Lifts D G) (hi : i.toZFSet ∈ D)
    (b : Base M P R) (sub : D ⊆ M) (top : IsTop P R q) (gen : Generic M P R g)
    (same : extension M g = pre D G i) (φ : Form (Option α)) {v : α → Z}
    (hv : InModel M v) (yes : Holds W φ (bindVar g v)) :
    ∃ s ∈ g, ∀ h, Generic M P R h → extension M h = extension M g → s ∈ h →
      Holds W φ (bindVar h v) := by
  have old := a.stage hi
  have d := (a.run.built hi).success.ctx.base
  have c : M ⊆ pre D G i := fun _ e => same ▸ b.ground gen e
  have n : M ⊆ W := fun _ e => a.preSub hi (c e)
  obtain ⟨j,lt,hj,β,hβ,hP,hv',elem⟩ := a.for_args hi (n b.order.conditions)
    (v := v) (fun k => n (hv k))
  have l := (a.run.legal.nested lt hj).proj
  have full := a.stage hj
  have r := (a.run.built hj).success.ctx.base
  have m := r.zf full
  have hβ' := r.ground full hβ
  have bound (h : Z) (hg : Generic M P R h) (e : extension M h = extension M g) :
      h ∈ rankIn (pre D G j) β := by
    have t : h ∈ pre D G i := (e.trans same) ▸ b.generic_mem hg
    have k := r.ground full d.order.conditions
    have y := (r.zf full).intersection (r.generic_mem full) k
    rw [a.restrictStage lt hj] at y
    have inside := evaluations_subset (eval_extension D (G ∩ (series D i).P))
      (r.zf full) (r.ground full) y
    exact rankIn_iff.mpr ⟨inside t,lt_of_le_of_lt
      (rank_le_iff.mpr (fun _ u => rank_lt_of_mem (hg.cond _ u))) (rankIn_iff.mp hP).2⟩
  have cv : InModel (pre D G i) v := fun k => c (hv k)
  choose u hu eq using fun k => (eval_extension _ _ _).mp (cv k)
  obtain ⟨t,ht,et⟩ := (eval_extension _ _ _).mp
    (show g ∈ pre D G i from same ▸ b.generic_mem gen)
  have e : val (G ∩ (series D i).P) ∘ u = v := funext eq
  let z := check ∅ β.toZFSet
  have hz := check_mem d.model d.model.empty hβ
  have top' := (a.run.built hi).success.top
  let x := bindVar t (bindVar z u)
  have hx : InModel D x := (show InModel D u from hu).cons hz |>.cons ht
  have read (H h : Z) (y : Generic D (series D i).P (series D i).R H)
      (k : val H t = h) (v' : val H ∘ u = v) :
      val H ∘ x = bindVar h (bindVar β.toZFSet v) := by
    funext a
    rcases a with _|_|a
    · exact k
    · exact val_check (top'.member y) _
    exact congrFun v' a
  have above : InModel (pre D G j) v := fun k => (rankIn_iff.mp (hv' k)).1
  have point (h : Z) (hh : h ∈ rankIn (pre D G j) β) :
      Holds (pre D G j) (onRank φ) (bindVar h (bindVar β.toZFSet v)) ↔
        Holds W φ (bindVar h v) :=
    (onRank_iff m hβ' (rankIn_iff.mp hh).1 φ v above).trans
      (Limit.cut_holds elem φ _ (hv'.cons hh))
  have test : Holds (pre D G j) (onRank φ)
      (val (G ∩ (series D j).P ∩ (series D i).P) ∘ x) := by
    rw [a.restrictStage lt hj,read _ _ old et e]
    exact (point g (bound g gen rfl)).mpr yes
  obtain ⟨p,hp,pass⟩ := prefix_truth r d.order.conditions l (a.relative lt hj)
    full (onRank φ) hx test
  rw [a.restrictStage lt hj] at hp
  obtain ⟨s,hs,go⟩ := nearby d b sub top old gen same.symm hp ht et hu hv e
  refine ⟨s,hs,?_⟩
  intro h hg e' a'
  obtain ⟨H,y,ph,ex,th,uv⟩ := go _ hg e' a'
  obtain ⟨J,jg,pr,jex⟩ := lift i j lt hj H y ex
  have pJ := (mem_inter.mp (show p ∈ J ∩ (series D i).P from pr.symm ▸ ph)).1
  have ans := pass J jg pJ
  rw [pr,jex,read _ _ y th uv] at ans
  exact (point h (bound h hg e')).mp ans

theorem transport (lift : Lifts D G) (big : Ordinal.omega0 < κ) : Transport D W G κ := by
  intro i M g st F f _ B hB fam _ L hl _ hit
  have o := isOrdinal_toZFSet κ
  have k := st.card.1
  have pos : ∅ ∈ κ.toZFSet := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans big)
  have hi : (i+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact a.run.basis.model.adjoin st.index st.index
  have b : Base M (nodes M κ.toZFSet) (Tri.order M κ.toZFSet) :=
    ⟨st.model,Tri.ground st.model k o⟩
  have inc : M ⊆ W := fun _ w => st.inside (b.ground st.gen w)
  obtain ⟨n,φ,v,hv,defn⟩ := fam
  let w := bindVar κ.toZFSet (bindVar F (bindVar L v))
  have hw : InModel M w := ((hv.cons hl).cons f).cons k
  obtain ⟨ψ,eq⟩ := test_code φ
  have correct (h : Z) (hg : TreeGen M κ.toZFSet h)
      (e : extension M h = extension M g) :
      Holds W ψ (bindVar h w) ↔ Gives W κ.toZFSet F B h L := by
    have wh : h ∈ W := st.inside (e ▸ b.generic_mem hg)
    have w' : InModel W w := fun x => inc (hw x)
    exact (eq W a.zfc.1.trans (fun _ => False) _ (w'.cons wh)).trans
      (test_iff a.zfc.1 o inc hg hB defn)
  obtain ⟨s,hs,t⟩ := a.openRank lift hi b st.below (top_node st.model o pos) st.gen st.result
    ψ hw ((correct _ st.gen rfl).mpr hit)
  exact ⟨_,hs,fun h hg e u => (correct h hg e).mp (t h hg e u)⟩

#print axioms openRank
#print axioms transport
end Actual
end
end UniversalDet.MitchellChoice
