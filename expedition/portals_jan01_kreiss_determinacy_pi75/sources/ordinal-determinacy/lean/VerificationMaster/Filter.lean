import TransportGraph
import Boundary.Push

/-! Complete and normal intersection over internally coded predicates.
All large sets used in the argument are members of the given model. -/
namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A X Y x y : Z} {p : Z → Z → Prop}

def Rule (M : Z) (p : Z → Z → Prop) :=
  Rel M (fun v : Option Unit → Z => p (v (some ())) (v none))

theorem Rule.use {α : Type} {f g : (α → Z) → Z}
    (t : Rule M p) (h : Tm M f) (k : Tm M g) :
    Rel M (fun v => p (f v) (g v)) := by
  apply h.subst (P := fun v x => p x (g v))
  apply (k.lift some).subst (P := fun v y => p (v none) y)
  exact Rel.lift t (Option.map fun _ => none)

theorem Rule.fixed (t : Rule M p) (x : Z) (h : x ∈ M) : Pred M (p x) :=
  t.use (Tm.const h) (Tm.var ())

theorem large_iff {q : Z → Prop} : Sieve.large I U q ↔ I.sep q ∈ U := by
  constructor
  · rintro ⟨A,h,e⟩
    have r : A = I.sep q := ZFSet.ext fun _ => (e _).trans mem_sep.symm
    exact r ▸ h
  exact fun t => ⟨_,t,fun _ => mem_sep⟩

theorem measure (m : ModelsZF M) (h : Sieve.measure (Sieve.inside M) I U) :
    IsMeasure M I U := by
  obtain ⟨⟨hi,hu,d,a,i,k,b⟩,n,hn,c⟩ := h
  obtain ⟨_,rfl⟩ := omega_iff.mp hn
  have w {B : Z} (v : B ∈ U) : B ∈ powers M I :=
    mem_powers.mpr ⟨m.trans _ hu v,(a _ v).1⟩
  refine ⟨⟨fun _ v => w v,d,?_,?_,?_,?_,?_⟩,hu⟩
  · intro t
    obtain ⟨x,hx⟩ := (a _ t).2
    exact notMem_empty _ hx
  · intro A h B t r
    exact k A B h (mem_powers.mp t).1 r (mem_powers.mp t).2
  · intro A h B t
    obtain ⟨C,hc,s⟩ := i _ _ h t
    have r : C = A ∩ B := by
      ext z
      rw [s,mem_inter]
      exact ⟨And.right,fun u => ⟨(a _ h).1 _ u.1,u⟩⟩
    exact r ▸ hc
  · intro A h
    obtain ⟨t,r⟩ := mem_powers.mp h
    exact (b _ t r).imp_right fun ⟨B,w,e⟩ =>
      (show B = I \ A from ZFSet.ext fun z => (e z).trans mem_sdiff.symm) ▸ w
  intro f hf mem
  have g : IsFunc omegaZ U (seqZ f) := play_isFunc (fun i => ⟨f i,mem i⟩ : Play (Letter U))
  obtain ⟨B,hb,s⟩ := c _ (maps_iff.mpr ⟨hf,g⟩)
  have e : B = meet I f := by
    ext z
    rw [s,meet,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · exact fun h i => h _ _ (at_iff.mpr ((seqZ_apply _ _ _).mpr rfl))
    intro h j A t
    obtain ⟨n,rfl⟩ := omegaZ_cases (pair_mem_prod.mp (g.1 (at_iff.mp t))).1
    rw [←(seqZ_apply _ _ _).mp (at_iff.mp t)]
    exact h n
  exact e ▸ hb

def All (M U J : Z) :=
  ∀ p, Rule M p → (∀ x ∈ J, AE U (p x)) → AE U fun s => ∀ x ∈ J, p x s

theorem rows (m : ModelsZF M) (u : IsMeasure M I U) (j : J ∈ M) (r : Rule M p)
    (h : ∀ x ∈ J, AE U (p x)) :
    Sieve.maps (Sieve.inside M) (graphOn J fun x => I.sep (p x)) J U := by
  have hi := dom u
  refine maps_iff.mpr ⟨graph_mem m j ?_,graph_fn fun x hx => (h _ hx).closed m u
    (r.fixed x (m.trans _ j hx))⟩
  exact Tm.sep (P := fun v : Unit → Z => p (v ())) m (Tm.const hi) r

theorem all (m : ModelsZF M) (u : IsMeasure M I U) (j : J ∈ M)
    (k : Sieve.completeAt (Sieve.inside M) I U J) : All M U J := by
  intro p r h
  obtain ⟨A,a,b⟩ := k _ (rows m u j r h)
  exact ⟨_,a,fun s l x t => (mem_sep.mp (((b _).mp l).2 _ _
    (at_iff.mpr (pair_graphOn.mpr ⟨t,rfl⟩)))).2⟩

theorem diag (m : ModelsZF M) (u : IsMeasure M I U) (j : J ∈ M)
    (k : Sieve.diagonal (Sieve.inside M) J I U) (sub : ∀ s ∈ I, s ⊆ J)
    (r : Rule M p) (h : ∀ x ∈ J, AE U (p x)) : AE U fun s => ∀ x ∈ s, p x s := by
  obtain ⟨A,a,b⟩ := k _ (rows m u j r h)
  refine ⟨_,a,fun s l x t => ?_⟩
  have w := (b _).mp l
  exact (mem_sep.mp (w.2 x _ t (at_iff.mpr (pair_graphOn.mpr ⟨sub _ w.1 t,rfl⟩)))).2

end
end VerificationMaster.SC
