import Foundations.AuxiliaryPolicy

/-! The policy and the transition table are sets in the ground.
A transition appends a complete record to the finite history. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

theorem projection (m : ModelsZF M) (a : A ∈ M) (b : B ∈ M) (c : C ∈ M)
    (g : G ∈ M) (h : IsFunc A (prod B C) G)
    {f : Letter A → Letter B} {k : Letter A → Letter C}
    (u : ∀ r, pair r.val (pair (f r).val (k r).val) ∈ G) : letterZ k ∈ M := by
  let R : Forcing.Binary (Fin 2) := fun D t x y =>
    ∃ w ∈ t 0, ∃ z ∈ D, z = pair w y ∧ pair x z ∈ t 1
  have code : Forcing.Definable R := by intro β i x y; unfold R; firstOrder
  have e : letterZ k = Tower.relation R M ![B,G] A C := by
    ext z
    constructor
    · intro j
      obtain ⟨r,rfl⟩ := mem_range.mp j
      exact relation_iff.mpr ⟨r.property,(k r).property,_,(f r).property,_,m.ordered (m.trans _ b (f r).property)
        (m.trans _ c (k r).property),rfl,u r⟩
    intro j
    obtain ⟨x,i,y,_,rfl,_,_,_,_,rfl,l⟩ := (mem_sep.mp j).2
    exact (letterZ_at k ⟨x,i⟩ _).mpr (pair_inj.mp (isFunc_unique h (u ⟨_,i⟩) l)).2
  rw [e]
  exact relation_mem m code (by intro i; fin_cases i; exact b; exact g) a c

def update : Forcing.Binary (Fin 5) := fun M t a q =>
  ∃ p ∈ t 0, ∃ v ∈ t 1, ∃ x ∈ t 2, ∃ b ∈ M, b = pair p v ∧ a = pair b x ∧
    ∃ w ∈ t 1, ∃ y ∈ t 2, ∃ c ∈ M, c = pair w y ∧ pair b c ∈ t 3 ∧
    ∃ z ∈ t 1, Record (t 1) v w x z ∧ Arena.Extend M (t 4) (t 1) p z q

theorem update_code : Forcing.Definable update := by
  intro β i x y
  unfold update Record Arena.Extend Succ
  firstOrder

abbrev packed (b : Letter (Positions M K)) (v : Letter K) := Machine.pack b v

def note (d : Game M K X U F) (v w : Letter K) (x : Letter X) : Letter K :=
  ⟨record v.val w.val x.val,record_mem d.cut v.property w.property (d.sub x.property)⟩

def table (M K X G : Z) := Tower.relation update M ![Positions M K,K,X,G,omegaZ]
  (prod (Inputs M K) X) (Positions M K)

theorem Game.table_mem (d : Game M K X U F) (g : G ∈ M) : table M K X G ∈ M :=
  relation_mem d.model.1 update_code (by
    intro i; fin_cases i; exact d.board; exact d.large; exact d.visible; exact g; exact d.model.1.omega_mem)
    (d.model.1.product (d.model.1.product d.board d.large) d.visible) d.board

variable {ans : Letter (Inputs M K) → Letter K} {reply : Letter (Inputs M K) → Letter X}

def state (d : Game M K X U F) (l : List (Letter K)) : Letter (Positions M K) :=
  ⟨posZ l,position d.model.1 d.large l⟩

theorem Game.transition (d : Game M K X U F) (h : Selects M K X U G)
    (u : ∀ r, pair r.val (pair (ans r).val (reply r).val) ∈ G)
    (l : List (Letter K)) (v : Letter K) (x : Letter X) (t : Z) :
    let r := packed (state d l) v
    pair (pair r.val x.val) t ∈ table M K X G ↔
      posZ (l ++ [note d v (ans r) x]) = t := by
  intro r
  constructor
  · intro j
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,e,_,_,_,_,_,_,rfl,k,_,_,z,t'⟩ := relation_iff.mp j
    obtain ⟨e',rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (isFunc_unique h.1 (u r) k)
    obtain rfl := (record_iff d.cut (ans r).property (d.sub x.property)).mp z
    exact (Arena.extend_iff d.model.1 l (note d v (ans r) x)).mp t'
  rintro rfl
  exact relation_iff.mpr ⟨pair_mem_prod.mpr ⟨r.property,x.property⟩,position d.model.1 d.large _,
    _,(state d l).property,_,v.property,_,x.property,
    _,d.model.1.trans _ (d.model.1.product d.board d.large) r.property,rfl,rfl,
    _,(ans r).property,_,(reply r).property,
    _,d.model.1.ordered (d.model.1.trans _ d.large (ans r).property)
      (d.model.1.trans _ d.visible (reply r).property),rfl,u r,_,(note d v (ans r) x).property,(record_iff d.cut (ans r).property (d.sub x.property)).mpr rfl,
    (Arena.extend_iff d.model.1 l (note d v (ans r) x)).mpr rfl⟩

end
end UniversalDet.Foundations.Auxiliary
