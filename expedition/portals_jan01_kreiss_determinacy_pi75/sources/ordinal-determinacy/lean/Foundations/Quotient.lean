import Foundations.Localization
import UniversalDet.IterationValClosed

/-!
A literal quotient over an intermediate generic. The first forcing has
reverse inclusion order. The second can be any ground preorder. There is
no assumed embedding between the orders or Boolean completions.
-/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M P R Q G g T U D : Z}

def residual (Q g T : Z) := Q.sep fun p =>
  ∀ x ∈ g, ∃ r ∈ Q, (∀ z ∈ p, z ∈ r) ∧ pair x r ∈ T

theorem residual_mem (m : ModelsZF M) (hq : Q ∈ M) (hg : g ∈ M) (ht : T ∈ M) :
    residual Q g T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    ∀ x ∈ v (some 0), ∃ r ∈ v (some 1),
      (∀ z ∈ v none, z ∈ r) ∧ pair x r ∈ v (some 2)) := by firstOrder
  exact c.sep m hq ![g,Q,T] (by intro i; fin_cases i; exact hg; exact hq; exact ht)

def joint (P Q T U : Z) := Q.sep fun r =>
  ∃ p ∈ Q, ∃ x ∈ P, pair p x ∈ U ∧ (∀ z ∈ p, z ∈ r) ∧ pair x r ∈ T

theorem joint_mem (m : ModelsZF M) (hp : P ∈ M) (hq : Q ∈ M) (ht : T ∈ M) (hu : U ∈ M) :
    joint P Q T U ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ x ∈ v (some 1), pair p x ∈ v (some 2) ∧
      (∀ z ∈ p, z ∈ v none) ∧ pair x (v none) ∈ v (some 3)) := by firstOrder
  exact c.sep m hq ![Q,P,U,T] (by intro i; fin_cases i; exact hq; exact hp; exact hu; exact ht)

theorem positive_table (b : Base M P R) (gen : Generic M P R g)
    (hd : D ∈ extension M g) (hq : Q ∈ M) :
    ∃ T ∈ M, (∀ x ∈ Q, x ∈ D ↔ ∃ r ∈ g, pair x r ∈ T) ∧
      ∀ x ∈ Q, ∀ p ∈ P, ∀ q ∈ P, relates R q p → pair x p ∈ T → pair x q ∈ T := by
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hd
  obtain ⟨t,ht⟩ := gen.nonempty
  have rd := reads b gen ht hτ hq
  exact ⟨_,table_mem b (b.point (gen.cond _ ht)) hτ hq,rd.truth,rd.decreasing⟩

theorem quotient_generic (a : Base M Q (reverse Q)) (b : Base M P R)
    (full : Generic M Q (reverse Q) G) (gen : Generic M P R g)
    (ht : T ∈ M) (read : ∀ x ∈ P, x ∈ g ↔ ∃ r ∈ G, pair x r ∈ T)
    (keep : G ⊆ residual Q g T) :
    Generic (extension M g) (residual Q g T) (reverse (residual Q g T)) G := by
  refine ⟨full.nonempty,fun _ h => keep h,?_,?_,?_⟩
  · intro p hp q hq l
    exact full.upward _ hp _ (sep_subset hq) (reverse_mem.mpr
      ⟨full.cond _ hp,sep_subset hq,(reverse_mem.mp l).2.2⟩)
  · intro p hp q hq
    obtain ⟨r,hr,l,k⟩ := full.directed _ hp _ hq
    exact ⟨r,hr,reverse_mem.mpr ⟨keep hr,keep hp,(reverse_mem.mp l).2.2⟩,
      reverse_mem.mpr ⟨keep hr,keep hq,(reverse_mem.mp k).2.2⟩⟩
  intro D hd dense
  obtain ⟨U,hu,lookup,_⟩ := positive_table b gen hd a.order.conditions
  have hit : ∃ r ∈ G, r ∈ joint P Q T U := by
    apply a.meet full (joint_mem a.model b.order.conditions a.order.conditions ht hu)
    intro y hy
    obtain ⟨p,hp,l⟩ := dense.2.1 _ (keep hy)
    obtain ⟨pq,can⟩ := mem_sep.mp (dense.1 _ hp)
    obtain ⟨x,hx,e⟩ := (lookup _ pq).mp hp
    obtain ⟨r,hr,inc,k⟩ := can _ hx
    exact ⟨r,mem_sep.mpr ⟨hr,p,pq,x,gen.cond _ hx,e,inc,k⟩,
      reverse_mem.mpr ⟨hr,full.cond _ hy,fun _ u => inc _ ((reverse_mem.mp l).2.2 u)⟩⟩
  obtain ⟨r,hr,k⟩ := hit
  obtain ⟨p,hp,x,hx,e,inc,h⟩ := (mem_sep.mp k).2
  have xg := (read _ hx).mpr ⟨_,hr,h⟩
  exact ⟨p,full.upward _ hr _ hp (reverse_mem.mpr ⟨full.cond _ hr,hp,fun _ u => inc _ u⟩),
    (lookup _ hp).mpr ⟨x,xg,e⟩⟩

theorem extension_inside {V : Z} (v : ModelsZF V) (sub : M ⊆ V) (hg : g ∈ V) :
    extension M g ⊆ V := by
  intro x hx
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  exact val_mem v hg (sub hn)

theorem quotient_eq (a : Base M Q (reverse Q)) (b : Base M P R)
    (full : Generic M Q (reverse Q) G) (gen : Generic M P R g) (inside : g ∈ extension M G) :
    extension (extension M g) G = extension M G := by
  have sub := extension_inside (a.zf full) (a.ground full) inside
  have le := extension_inside (a.zf full) sub (a.generic_mem full)
  ext x
  refine ⟨fun h => le h,?_⟩
  intro hx
  obtain ⟨n,hn,rfl⟩ := (eval_extension _ _ _).mp hx
  exact (eval_extension _ _ _).mpr ⟨n,b.ground gen hn,rfl⟩

theorem quotient (a : Base M Q (reverse Q)) (b : Base M P R)
    (full : Generic M Q (reverse Q) G) (gen : Generic M P R g) (inside : g ∈ extension M G) :
    ∃ A ∈ extension M g, A ⊆ Q ∧ Generic (extension M g) A (reverse A) G ∧
      extension (extension M g) G = extension M G := by
  obtain ⟨T,ht,read,mono⟩ := positive_table a full inside b.order.conditions
  have keep : G ⊆ residual Q g T := by
    intro p hp
    refine mem_sep.mpr ⟨full.cond _ hp,?_⟩
    intro x hx
    have xp := gen.cond _ hx
    obtain ⟨q,hq,k⟩ := (read _ xp).mp hx
    obtain ⟨r,hr,rp,rq⟩ := full.directed _ hp _ hq
    exact ⟨r,full.cond _ hr,fun _ z => (reverse_mem.mp rp).2.2 z,
      mono _ xp _ (full.cond _ hq) _ (full.cond _ hr) rq k⟩
  exact ⟨_,residual_mem (b.zf gen) (b.ground gen a.order.conditions)
    (b.generic_mem gen) (b.ground gen ht),sep_subset,
    quotient_generic a b full gen ht read keep,quotient_eq a b full gen inside⟩

end
end UniversalDet.Foundations
