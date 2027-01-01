import Foundations.AuxiliaryGame

/-! Outside the inductive set, a single ground-model choice supplies
both a response and a letter. The latter is ignored on the other
player's turns. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def Safe (M ω K X L O P p v w x : Z) :=
  p ∉ P → pair p v ∈ L → Response K v w ∧
    ∀ y ∈ X, (p ∈ O → y = x) → ¬ Sends M ω K p v w y P

def policy : Forcing.Binary (Fin 7) := fun M t a b =>
  ∃ p ∈ t 0, ∃ v ∈ t 1, a = pair p v ∧
  ∃ w ∈ t 1, ∃ x ∈ t 2, b = pair w x ∧ Safe M (t 3) (t 1) (t 2) (t 4) (t 5) (t 6) p v w x

theorem policy_code : Forcing.Definable policy := by
  intro β i p q
  unfold policy Safe Response Sends Record Arena.Extend Succ
  firstOrder

abbrev safe (M K X U : Z) := Safe M omegaZ K X (legal M K X U)
  (Arena.owner M K .first) (openSet M K X U)

theorem Game.pick (d : Game M K X U F) (i : p ∈ Positions M K) (j : v ∈ K) :
    ∃ w ∈ K, ∃ x ∈ X, safe M K X U p v w x := by
  obtain ⟨z,hz⟩ := d.ne
  by_cases c : p ∉ openSet M K X U ∧ pair p v ∈ legal M K X U
  · by_contra e
    apply d.outside i c.1
    refine ⟨_,j,c.2,fun w hw r => ⟨?_,?_⟩⟩
    · intro o x hx
      by_contra h
      apply e
      refine ⟨_,hw,_,hx,fun _ _ => ⟨r,fun y _ t => ?_⟩⟩
      rwa [t o]
    · intro o
      by_contra h
      exact e ⟨_,hw,_,hz,fun _ _ => ⟨r,fun y hy _ t => h ⟨_,hy,t⟩⟩⟩
  exact ⟨_,d.cut.empty,_,hz,fun e r => (c ⟨e,r⟩).elim⟩

abbrev Inputs (M K : Z) := prod (Positions M K) K

def Selects (M K X U G : Z) :=
  IsFunc (Inputs M K) (prod K X) G ∧
    ∀ p ∈ Positions M K, ∀ v ∈ K, ∀ w x, pair (pair p v) (pair w x) ∈ G →
      safe M K X U p v w x

theorem Game.choose (d : Game M K X U F) : ∃ G ∈ M, Selects M K X U G := by
  have m := d.model.1
  have a := m.product d.board d.large
  have b := m.product d.large d.visible
  let t := ![Positions M K,K,X,omegaZ,legal M K X U,Arena.owner M K .first,openSet M K X U]
  have h : InModel M t := by
    intro i; fin_cases i; exact d.board; exact d.large; exact d.visible; exact m.omega_mem
    exact d.relation; exact d.owner; exact d.opened
  obtain ⟨G,g,f,l⟩ := Omega.select d.model a b (relation_mem m policy_code h a b) (by
    intro r hr
    obtain ⟨p,hp,v,hv,rfl⟩ := mem_prod.mp hr
    obtain ⟨w,hw,x,hx,s⟩ := d.pick hp hv
    have i := pair_mem_prod.mpr ⟨hw,hx⟩
    exact ⟨_,i,relation_iff.mpr ⟨hr,i,_,hp,_,hv,rfl,_,hw,_,hx,rfl,s⟩⟩)
  refine ⟨_,g,f,?_⟩
  intro p _ v _ w x r
  obtain ⟨_,_,_,_,e,_,_,_,_,q,s⟩ := (relation_iff.mp (l r)).2.2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact s

theorem select_pair (h : IsFunc A (prod B C) G) :
    ∃ (f : Letter A → Letter B) (g : Letter A → Letter C),
      ∀ r, pair r.val (pair (f r).val (g r).val) ∈ G := by
  have e (r : Letter A) : ∃ b : Letter B, ∃ c : Letter C, pair r.val (pair b.val c.val) ∈ G := by
    obtain ⟨z,k,_⟩ := h.2 _ r.property
    obtain ⟨b,i,c,j,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (h.1 k)).2
    exact ⟨⟨_,i⟩,⟨_,j⟩,k⟩
  choose f g l using e
  exact ⟨f,g,l⟩

end
end UniversalDet.Foundations.Auxiliary
