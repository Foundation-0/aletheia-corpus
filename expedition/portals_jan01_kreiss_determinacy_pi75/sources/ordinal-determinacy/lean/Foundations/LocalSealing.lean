import Foundations.LayerCover

/-! The target model comparison of Berkeley 2.3(3) from representations,
ordinal invariance, and the local closed projection data. No comparison
of canonical structures is used as input. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

def Core {M : Z} {κ : Ord} (s : OrdinaryTower M κ) :=
  Cross.AllHereditary s ∧ ∀ X ∈ M, X.IsOrdinal → Fixed s X

def CoreSupply :=
  ∀ M : Z, ModelsZFC M → (M : Set Z).Countable → UnboundedSupercompacts M →
    ∀ κ, SupercompactIn M κ → ∃ s : OrdinaryTower M κ, Core s

theorem CoreSupply.functions (h : CoreSupply) : Functions := by
  intro M m cnt unb κ sc
  obtain ⟨s,r⟩ := h _ m cnt unb _ sc
  exact ⟨s,r.1⟩

def HighLayers (D V : Z) :=
  ∀ α : Ord, α.toZFSet ∈ V → ∃ δ > α, SupercompactIn D δ ∧ SupercompactIn V δ ∧ Layers D V δ

theorem of_layers (h : CoreSupply) (d : ModelsZFC D) (v : ModelsZFC V)
    (cnt : (V : Set Z).Countable) (ds : UnboundedSupercompacts D)
    (vs : UnboundedSupercompacts V) (sub : D ⊆ V)
    (o : ∀ α : Ord, α.toZFSet ∈ V → α.toZFSet ∈ D) (high : HighLayers D V) :
    N D = N V := by
  have cd : (D : Set Z).Countable := cnt.mono (fun _ k => sub k)
  have old : OldPlays D V := by
    apply Layers.plays d cd ds
    intro A ha
    obtain ⟨δ,l,_,_,a⟩ := high _ (v.1.rankOrdinal ha)
    exact ⟨δ,l,a⟩
  have supply := h.functions
  apply Agreement.expanded
  refine ⟨d.1,v.1,sub,o,old,?_,?_⟩
  · intro X hx
    obtain ⟨δ,l,_,sv,a⟩ := high _ (v.1.rankOrdinal (sub hx))
    exact (a.cover supply d v cd ds sv old).correct supply d cd ds sub _ hx l
  intro η he
  obtain ⟨δ,l,sd,sv,a⟩ := high _ (sub he)
  have cover := a.cover supply d v cd ds sv old
  obtain ⟨s,r⟩ := h D d cd ds _ sd
  obtain ⟨u,t⟩ := h V v cnt vs _ sv
  exact alphabet d v cnt sub old (cover.correct supply d cd ds sub) ds vs
    (supply D d cd ds) (supply V v cnt vs) sd sv r.1.reps t.1.reps r.2
    (cover.localize supply d cd ds sd r.1.reps r.2) l

def Projects {M : Z} {κ : Ord} (s : OrdinaryTower M κ) :=
  ∀ k, ∀ δ > κ, SupercompactIn M δ →
    Layers (s.images k).target (extension M (s.filters k)) δ

theorem sealing (h : CoreSupply) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    {s : OrdinaryTower M κ} (r : Core s) (p : Projects s) (k : s.Index) :
    N (s.images k).target = N (extension M (s.filters k)) := by
  let j := s.images k
  have d := target_model m j
  have v := s.base.zfc (s.gen k) m.2
  have ds := (CardinalCode.unbounded m.1 d.1 j.elem).mp unb
  have vs := unbounded_preserved s.base (s.gen k) unb
  refine of_layers h d v (extension_countable cnt _) ds vs (s.target k)
    (fun _ t => same_ordinals m.1 j (old_ordinal s.base t)) ?_
  intro α ha
  have a := old_ordinal s.base ha
  have b := s.base.order.conditions
  have c := s.base.order.order
  have l (ξ γ : Ord) (x : ξ.toZFSet ∈ M) (y : γ.toZFSet ∈ M) :
      (max ξ γ).toZFSet ∈ M := by
    rcases le_total ξ γ with z|z
    · rwa [max_eq_right z]
    · rwa [max_eq_left z]
  obtain ⟨δ,lt,sc⟩ := unb _ (l _ _ (l _ _ a sk.2.1.1)
    (l _ _ (m.1.rankOrdinal b) (m.1.rankOrdinal c)))
  obtain ⟨e,small⟩ := max_lt_iff.mp lt
  obtain ⟨ad,kd⟩ := max_lt_iff.mp e
  have sd := (CardinalCode.map m.1 d.1 j.elem unb sc.2.1.1).mp sc
  rw [show j.map δ.toZFSet = δ.toZFSet from higher_fixed m cnt sk sc kd r.1.reps r.2 k,
    Ordinal.rank_toZFSet] at sd
  exact ⟨δ,ad,sd,supercompact_preserved s.base (s.gen k) unb sc small,p k δ kd sc⟩

end
end UniversalDet.Foundations.Sealing
