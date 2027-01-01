import UniversalDet.SearchAbsorption
import UniversalDet.IterationValClosed

/-!
# An ordinal set common to all generic extensions is old

Fix a putative new ordinal set T. For each name there is a dense open
set excluding T as its valuation. These open sets need not belong to M.
Use external countability just once to meet them together with all
ordinary dense open sets of M.
-/
namespace UniversalDet.Search.Code.Intersection
noncomputable section
open ZFSet Iteration
variable {M P R t p x n g T : Z}

def test (M P R t p n x : Z) :=
  ∃ a ∈ M, Forcing.Trace Collects M t x a ∧
    Forcing.forces M P R p (Form.mem (0 : Fin 2) 1) ![a,n]

theorem test_code {α : Type} (p r t q n x : α) :
    Expressible (fun W v => test W (v p) (v r) (v t) (v q) (v n) (v x)) := by
  unfold test
  apply Expressible.bound
  apply Expressible.conj
  · apply Forcing.trace_code Forcing.collects_code
  have h := Forcing.forces_code (Form.mem (0 : Fin 2) 1) (some p) (some r)
    (some q) ![none,some n]
  have eq (v : Option α → Z) : v ∘ ![none,some n] = ![v none,v (some n)] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

theorem test_iff (m : ModelsZF M) (ht : t ∈ M) (hx : x ∈ M) :
    test M P R t p n x ↔
      Forcing.forces M P R p (Form.mem (0 : Fin 2) 1) ![check t x,n] := by
  constructor
  · rintro ⟨a,ha,tr,f⟩
    rwa [← (Forcing.check_iff m ht hx ha).mp tr]
  · intro f
    have ha := Forcing.check_mem m ht hx
    exact ⟨_,ha,(Forcing.check_iff m ht hx ha).mpr rfl,f⟩

def excludes (M P R T n : Z) :=
  P.sep (fun p => ∀ g, Forcing.Generic M P R g → p ∈ g → val g n ≠ T)

theorem agreeing (b : Forcing.Base M P R) (count : (M : Set Z).Countable)
    (top : Forcing.IsTop P R t) (hp : p ∈ P) (hn : n ∈ M) (hx : x ∈ M)
    (common : ∀ q ∈ P, relates R q p → ∃ g, Forcing.Generic M P R g ∧ q ∈ g ∧ val g n = T) :
    test M P R t p n x ↔ x ∈ T := by
  let v := ![check t x,n]
  let φ := Form.mem (0 : Fin 2) 1
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact Forcing.check_mem b.model (b.point top.1) hx
    · exact hn
  have eval (g) (gen : Forcing.Generic M P R g) :
      Holds (Forcing.extension M g) φ (val g ∘ v) ↔ x ∈ val g n := by
    change val g (check t x) ∈ val g n ↔ _
    rw [val_check (top.member gen)]
  rw [test_iff b.model (b.point top.1) hx,b.semantics count hp _ _ hv]
  constructor
  · intro h
    obtain ⟨g,gen,pg,rfl⟩ := common p hp (b.reflexive hp)
    exact (eval g gen).mp (h g gen pg)
  · intro h g gen pg
    by_contra bad
    obtain ⟨q,qg,f⟩ := (b.truth gen (.neg φ) v hv).mp bad
    obtain ⟨r,rg,l,k⟩ := gen.directed q qg p pg
    obtain ⟨u,hu,ru,rfl⟩ := common r (gen.cond _ rg) k
    exact b.sound hu (hu.upward _ ru _ (gen.cond _ qg) l) (.neg φ) v hv f ((eval u hu).mpr h)

theorem excludes_dense (b : Forcing.Base M P R) (count : (M : Set Z).Countable)
    (top : Forcing.IsTop P R t) (hn : n ∈ M) (o : ∀ x ∈ T, x.IsOrdinal) (new : T ∉ M) :
    Dense (fun p => p ∈ P) (relates R) (excludes M P R T n) := by
  refine ⟨fun _ h => sep_subset h,?_,?_⟩
  · intro p hp
    by_contra! no
    have common (q) (hq : q ∈ P) (l : relates R q p) :
        ∃ g, Forcing.Generic M P R g ∧ q ∈ g ∧ val g n = T := by
      by_contra! bad
      exact no q (mem_sep.mpr ⟨hq,bad⟩) l
    obtain ⟨g,_,_,h⟩ := common p hp (b.reflexive hp)
    have hr := (congrArg ZFSet.rank h).symm.trans_le (val_rank g n)
    have bound : T ⊆ n.rank.toZFSet := by
      intro x hx
      have h' := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((rank_lt_of_mem hx).trans_le hr)
      rwa [(o _ hx).toZFSet_rank_eq] at h'
    have hm := b.model.rankOrdinal hn
    have eq : T = n.rank.toZFSet.sep (test M P R t p n) := by
      ext x
      rw [mem_sep]
      exact ⟨fun hx => ⟨bound hx,(agreeing b count top hp hn
        (b.model.trans _ hm (bound hx)) common).mpr hx⟩,fun hx =>
          (agreeing b count top hp hn (b.model.trans _ hm hx.1) common).mp hx.2⟩
    apply new
    rw [eq]
    have hv : InModel M ![P,R,t,p,n] := by
      intro i; fin_cases i
      · exact b.order.conditions
      · exact b.order.order
      · exact b.point top.1
      · exact b.point hp
      · exact hn
    exact (test_code (α := Option (Fin 5)) (some 0) (some 1) (some 2) (some 3) (some 4) none).sep
      b.model hm ![P,R,t,p,n] hv
  · intro p hp q hq l
    exact mem_sep.mpr ⟨hq,fun g gen qg =>
      (mem_sep.mp hp).2 g gen (gen.upward _ qg _ (sep_subset hp) l)⟩

theorem old (b : Forcing.Base M P R) (count : (M : Set Z).Countable)
    (top : Forcing.IsTop P R t) (o : ∀ x ∈ T, x.IsOrdinal)
    (all : ∀ g, Forcing.Generic M P R g → T ∈ Forcing.extension M g) : T ∈ M := by
  by_contra bad
  let family := ZFSet.range (fun n : M => excludes M P R T n.val)
  have enumerated : ((M ∪ family : Z) : Set Z).Countable := by
    apply (count.union (count.image (excludes M P R T))).mono
    intro D hD
    rcases mem_union.mp hD with h|h
    · exact Or.inl h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    exact Or.inr ⟨n.val,n.property,rfl⟩
  obtain ⟨g,k,_⟩ := Forcing.through enumerated ⟨_,mem_union.mpr (.inl b.model.empty)⟩
    (C := fun p => p ∈ P) (le := relates R)
    (fun _ h => b.point h) (fun _ h => b.reflexive h) (fun _ _ _ _ _ _ => b.chain) top.1
  have gen : Forcing.Generic M P R g := ⟨k.nonempty,k.cond,k.upward,k.directed,
    fun _ h => k.meet _ (mem_union.mpr (.inl h))⟩
  obtain ⟨n,hn,eq⟩ := (Forcing.eval_extension M g _).mp (all g gen)
  have entry : excludes M P R T n ∈ family := mem_range.mpr ⟨⟨n,hn⟩,rfl⟩
  obtain ⟨p,hp,h⟩ := k.meet _ (mem_union.mpr (.inr entry)) (excludes_dense b count top hn o bad)
  exact (mem_sep.mp h).2 g gen hp eq

end
end UniversalDet.Search.Code.Intersection
