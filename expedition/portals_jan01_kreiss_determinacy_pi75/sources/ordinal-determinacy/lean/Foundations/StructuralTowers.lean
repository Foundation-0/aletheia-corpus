import Foundations.ProperSealing

/-! Reduce the tower theorem to ordinary towers with hereditary
representatives and ordinal invariance, local closed projections,
and the common forcing extension of Theorem 2.32. The structural
hypotheses here contain no canonical-model predicates. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

def ProperExtension (D V : Z) :=
  ∃ P R t g, Forcing.Base D P R ∧ IsTop P R t ∧ Proper D P R ∧
    Generic D P R g ∧ V = extension D g

theorem ProperExtension.same (a : ProperExtension D V) (h : CoreSupply)
    (d : ModelsZFC D) (cnt : (D : Set Z).Countable) (ds : UnboundedSupercompacts D) :
    N D = N V := by
  obtain ⟨P,R,t,g,b,ht,p,gen,rfl⟩ := a
  obtain ⟨δ,l,sc⟩ := ds _ (d.1.rankOrdinal b.order.conditions)
  obtain ⟨s,_⟩ := h D d cnt ds δ sc
  exact invariant h d cnt ds b ht gen (p.total d b cnt (sc.2.1.limit d.1 sc.1.le) l s)

def Joins {M : Z} {κ : Ord} (s : OrdinaryTower M κ) :=
  ∀ k, ∃ H, FullCollapse M κ H ∧ ∃ W, ProperExtension (extension M (s.filters k)) W ∧
    ProperExtension H W

theorem via_collapse (h : CoreSupply) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    {s : OrdinaryTower M κ} (a : Joins s) (k : s.Index) :
    ∃ H, FullCollapse M κ H ∧ N (extension M (s.filters k)) = N H := by
  obtain ⟨H,c,W,l,r⟩ := a k
  refine ⟨H,c,(l.same h (s.base.zfc (s.gen k) m.2) (extension_countable cnt _)
    (unbounded_preserved s.base (s.gen k) unb)).trans ?_⟩
  obtain ⟨_,g,hg,_,e⟩ := c
  have gen := Collapse.reverse_generic (P := Collapse.levy κ) (fun _ => Collapse.levy_mem) hg
  have b := Collapse.levy_order m.1 sk.2.1.1
  rw [Small.extension_eq (raw_valuation e m.1.trans).universe_eq] at r ⊢
  exact (r.same h (b.zfc gen m.2) (extension_countable cnt g)
    (unbounded_preserved b gen unb)).symm

def Structural :=
  ∀ M : Z, ModelsZFC M → (M : Set Z).Countable → UnboundedSupercompacts M →
    ∀ κ, SupercompactIn M κ → ∃ s : OrdinaryTower M κ, Core s ∧ Projects s ∧ Joins s

theorem Structural.cores (h : Structural) : CoreSupply := by
  intro M m cnt unb κ sk
  obtain ⟨s,c,_⟩ := h M m cnt unb κ sk
  exact ⟨s,c⟩

theorem towers (h : Structural) : TowerTheorem := by
  intro M m cnt unb κ sk
  obtain ⟨s,r,p,a⟩ := h M m cnt unb κ sk
  exact ⟨s,r.1,r.2,sealing h.cores m cnt unb sk r p,via_collapse h.cores m cnt unb sk a⟩

theorem main (h : Structural) (n : NeemanAtExtendibles) : MainStatement :=
  Berkeley.Two.main (towers h) n

end
end UniversalDet.Foundations.Sealing
