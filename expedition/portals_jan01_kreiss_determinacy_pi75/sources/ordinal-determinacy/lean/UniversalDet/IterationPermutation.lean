import UniversalDet.IterationDomain
import UniversalDet.IterationValClosed
import UniversalDet.IterationValuation

/-! Ground-coded automorphisms, preimages of generics, and equality
of the corresponding extensions. The order is a preorder. -/
namespace UniversalDet.Iteration
open ZFSet Search.Code
noncomputable section

variable {P R L A D G H E M V W U : Z}

/-- An automorphism of the coded order fixing every condition of L. -/
structure Permutes (P R L A : Z) : Prop where
  func : IsFunc P P A
  onto : ∀ y ∈ P, ∃ x ∈ P, pair x y ∈ A
  one : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, pair x z ∈ A → pair y z ∈ A → x = y
  respects : ∀ x ∈ P, ∀ y ∈ P, ∀ u ∈ P, ∀ v ∈ P, pair x u ∈ A → pair y v ∈ A →
    (pair x y ∈ R ↔ pair u v ∈ R)
  fixes : ∀ x ∈ L, pair x x ∈ A

def pull (P A G : Z) := P.sep fun p => ∃ q ∈ G, pair p q ∈ A
def push (P A H : Z) := P.sep fun q => ∃ p ∈ H, pair p q ∈ A

theorem pull_mem (m : ModelsZF M) (hp : P ∈ M) (ha : A ∈ M) (hg : G ∈ M) :
    pull P A G ∈ M := by
  let v : Fin 2 → Z := ![A,G]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact ha
    · exact hg
  have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ y ∈ r (some 1), pair (r none) y ∈ r (some 0)) := by firstOrder
  exact e.sep m hp v hv

theorem push_mem (m : ModelsZF M) (hp : P ∈ M) (ha : A ∈ M) (hh : H ∈ M) :
    push P A H ∈ M := by
  let v : Fin 2 → Z := ![A,H]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact ha
    · exact hh
  have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ y ∈ r (some 1), pair y (r none) ∈ r (some 0)) := by firstOrder
  exact e.sep m hp v hv

namespace Permutes
variable (a : Permutes P R L A)
include a

theorem push_pull (hg : G ⊆ P) : push P A (pull P A G) = G := by
  ext y
  constructor
  · intro h
    obtain ⟨_,x,hx,hxy⟩ := mem_sep.mp h
    obtain ⟨_,u,hu,hxu⟩ := mem_sep.mp hx
    rwa [isFunc_unique a.func hxy hxu]
  · intro hy
    obtain ⟨x,hx,hxy⟩ := a.onto y (hg hy)
    exact mem_sep.mpr ⟨hg hy,x,mem_sep.mpr ⟨hx,y,hy,hxy⟩,hxy⟩

theorem fixed {x : Z} (hx : x ∈ L) : x ∈ pull P A G ↔ x ∈ G := by
  have he := a.fixes _ hx
  constructor
  · intro hp
    obtain ⟨_,y,hy,hxy⟩ := mem_sep.mp hp
    rwa [isFunc_unique a.func he hxy]
  · intro hg
    exact mem_sep.mpr ⟨(pair_mem_prod.mp (a.func.1 he)).1,x,hg,he⟩

theorem dense (d : Dense (fun p => p ∈ P) (relates R) D) :
    Dense (fun p => p ∈ P) (relates R) (push P A D) := by
  constructor
  · exact fun _ h => (mem_sep.mp h).1
  constructor
  · intro q hq
    obtain ⟨x,hx,hxq⟩ := a.onto _ hq
    obtain ⟨y,hy,hyx⟩ := d.2.1 _ hx
    obtain ⟨p,hyp,_⟩ := a.func.2 y (d.1 _ hy)
    have hp := (pair_mem_prod.mp (a.func.1 hyp)).2
    exact ⟨p,mem_sep.mpr ⟨hp,y,hy,hyp⟩,
      (a.respects _ (d.1 _ hy) _ hx _ hp _ hq hyp hxq).mp hyx⟩
  · intro q hq p hp hpq
    obtain ⟨hq',x,hx,hxq⟩ := mem_sep.mp hq
    obtain ⟨y,hy,hyp⟩ := a.onto p hp
    exact mem_sep.mpr ⟨hp,y,d.2.2 _ hx _ hy
      ((a.respects y hy x (d.1 _ hx) _ hp _ hq' hyp hxq).mpr hpq),hyp⟩

/-- A generic over the exterior remains generic over that same
exterior after an automorphism belonging to it. -/
theorem generic (m : ModelsZF E) (hp : P ∈ E) (ha : A ∈ E)
    (g : MeetsGround E (fun p => p ∈ P) (relates R) G) :
    MeetsGround E (fun p => p ∈ P) (relates R) (pull P A G) := by
  constructor
  · obtain ⟨y,hy⟩ := g.nonempty
    obtain ⟨x,hx,hxy⟩ := a.onto y (g.cond _ hy)
    exact ⟨x,mem_sep.mpr ⟨hx,y,hy,hxy⟩⟩
  · exact fun _ h => (mem_sep.mp h).1
  · intro p h q hq hpq
    obtain ⟨hp',x,hx,hpx⟩ := mem_sep.mp h
    obtain ⟨y,hqy,_⟩ := a.func.2 _ hq
    have hy := (pair_mem_prod.mp (a.func.1 hqy)).2
    exact mem_sep.mpr ⟨hq,y,g.upward _ hx _ hy
      ((a.respects _ hp' _ hq _ (g.cond _ hx) _ hy hpx hqy).mp hpq),hqy⟩
  · intro p h q k
    obtain ⟨hp',x,hx,hpx⟩ := mem_sep.mp h
    obtain ⟨hq,y,hy,hqy⟩ := mem_sep.mp k
    obtain ⟨z,hz,hzx,hzy⟩ := g.directed _ hx _ hy
    obtain ⟨r,hr,hrz⟩ := a.onto z (g.cond _ hz)
    exact ⟨r,mem_sep.mpr ⟨hr,z,hz,hrz⟩,
      (a.respects _ hr _ hp' _ (g.cond _ hz) _ (g.cond _ hx) hrz hpx).mpr hzx,
      (a.respects _ hr _ hq _ (g.cond _ hz) _ (g.cond _ hy) hrz hqy).mpr hzy⟩
  · intro D hd d
    obtain ⟨y,hy,he⟩ := g.meet _ (push_mem m hp ha hd) (a.dense d)
    obtain ⟨_,x,hx,hxy⟩ := mem_sep.mp he
    exact ⟨x,mem_sep.mpr ⟨d.1 _ hx,y,hy,hxy⟩,hx⟩

theorem same_extension (hp : P ∈ M) (ha : A ∈ M) (sub : G ⊆ P)
    (v : Evaluates M V G) (u : Evaluates M U (pull P A G))
    (mv : ModelsZF V) (mu : ModelsZF U) (hv : M ⊆ V) (hu : M ⊆ U)
    (hg : G ∈ V) (hh : pull P A G ∈ U) : V = U := by
  apply evaluations_eq v u mv mu hv hu _ (pull_mem mv (hv hp) (hv ha) hg)
  have h := push_mem mu (hu hp) (hu ha) hh
  rwa [a.push_pull sub] at h

end Permutes
end
end UniversalDet.Iteration
