import UniversalDet.CanonicalOrdinals
import UniversalDet.MeasureEqual
import UniversalDet.WeakWitness

/-!
The separate §8 result for the specified interpretation of N.
The primary theorem does not depend on this module.
-/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Search.Code Forcing Limit Order
variable {Ω : Cardinal.{0}} {L : Language} {N : Z → Search.Code.Expanded}
    {g : Ord → Ord} {K : Ord} {P R : Z}

theorem stable (eq : chain Ω L K = Successor.next restoration L (chain Ω L K)) :
    ∀ i ≥ K, chain Ω L i = chain Ω L K := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro h
    rw [show K = 0 from le_bot_iff.mp h]
  | add_one i ih =>
    intro h
    rcases h.eq_or_lt with rfl|lt
    · rfl
    rw [following,ih (lt_succ_iff.mp lt),← eq]
  | limit i lim ih =>
    intro h
    ext x
    refine ⟨fun hx => (build i).descend h le_rfl hx,?_⟩
    intro hx
    apply ((build i).limit _ le_rfl lim _).mpr
    intro j hj
    rcases le_total j K with l|l
    · exact (build K).descend l le_rfl hx
    rwa [ih j hj l]

theorem identify (lit : Successor.Literature N L) (detect : ClubGame.Detection N)
    (measures : Measure.Literature N)
    (c : PresentedFrame restoration (chain Ω L) g Ω.ord K P R)
    {B : Ord → Prop} (u : c.Supported B)
    (sp : Successor.Splices restoration (c.D c.κ) c.carrier c.relation)
    (w : Witness (c.D c.κ) (extension (c.D c.κ) c.G)) :
    c.D c.κ = (N (extension (c.D c.κ) c.G)).carrier ∧
      ∀ i ≥ K, chain Ω L i = chain Ω L K := by
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have v := c.presented
  have d := c.frame.diagonal v.sub w.plays u.model
  have b := (lit _ u.model cnt u.extendibles).1
  have j := Successor.identify_universal v c.collapse.count u.basis.dc u.common sp lit
  have eq := ClubGame.ordinal_subsets v c.collapse.count u.basis.dc u.common sp lit detect w.games
  have same := Measure.equal d b.canonical (j.trans (next_hull c (following K)).symm)
    (measures _ u.model cnt u.extendibles) eq
  refine ⟨same,stable ?_⟩
  rw [← c.stage,← Successor.next_eq c.collapse.toMap v.sep v.ground restoration L]
  exact congrArg c.π (same.trans j)

theorem canonical (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles)
    (detect : ClubGame.Detection N) (measures : Measure.Literature N) :
    ∃ W : Z, Witness (N W).carrier W ∧ Weak.Universal (N W).carrier ∧
      ∃ K < Ω.ord, (∀ i ≥ K, chain Ω L i = chain Ω L K) ∧
        ∀ x : Z, x ∈ chain Ω L K ↔ ∀ i < Ω.ord, x ∈ chain Ω L i := by
  have all := ready v lit
  obtain ⟨K,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp⟩ := restore_at v (all K f.bound) f.bound (build K) start f rfl
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (sol _ u.model cnt u.extendibles)
  have w := witness n c u src
  obtain ⟨eq,h⟩ := identify lit detect measures c u sp w
  have wc := Eq.mp (congrArg (fun X => Witness X (extension (c.D c.κ) c.G)) eq) w
  refine ⟨_,wc,wc.weak,K,f.bound,h,fun x => ⟨?_,fun k => k _ f.bound⟩⟩
  intro hx i _
  rcases le_total i K with l|l
  · exact (build K).descend l le_rfl hx
  rwa [h i l]

end
end UniversalDet.Construction
