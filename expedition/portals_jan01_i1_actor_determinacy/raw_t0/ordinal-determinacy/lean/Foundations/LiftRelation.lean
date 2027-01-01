import Foundations.LiftCapture

/-! The presentation and its membership relation as actual sets
in an enclosing model. The first argument of the relation is the
parent, the second one a potential member. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def terms (Q I J : Z) := prod (book Q I Q) J

theorem terms_mem (m : ModelsZF M) (q : Q ∈ M) (i : I ∈ Q) (h : J ∈ M) :
    terms Q I J ∈ M := by
  have s := m.trans _ q i
  have t := m.intersection q (m.power _ (m.product s q))
  have e : Q ∩ ambient M (prod I Q) = (prod I Q).powerset ∩ Q := by
    ext z
    simp only [ambient,mem_inter]
    exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,m.trans _ q a.2⟩⟩
  unfold ambient at e
  rw [e] at t
  exact m.product ((Expressible.mapping (α := Option (Fin 2)) (some 0) (some 1) none).sep
    m t ![I,Q] (by intro n; fin_cases n; exact s; exact q)) h

def Connect (Q I F G W : Z) :=
  (∀ z ∈ W, ∃ x ∈ I, ∃ y ∈ I, z = pair x y) ∧
  ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ W ↔
    ∃ a ∈ Q, ∃ b ∈ Q, pair x a ∈ F ∧ pair y b ∈ G ∧ a ∈ b

theorem connect (f g : Term Q I) : Connect Q I f.graph g.graph W ↔ W = matrix I (Member f g) := by
  have k (x) (i : x ∈ I) (y) (h : y ∈ I) :
      (∃ a ∈ Q, ∃ b ∈ Q, pair x a ∈ f.graph ∧ pair y b ∈ g.graph ∧ a ∈ b) ↔ Member f g x y := by
    constructor
    · rintro ⟨_,_,_,_,u,v,e⟩
      obtain rfl := (f.entry i).mp u
      obtain rfl := (g.entry h).mp v
      exact e
    exact fun e => ⟨_,f.maps i,_,g.maps h,f.atPoint i,g.atPoint h,e⟩
  have s {z} (h : z ∈ matrix I (Member f g)) : z ∈ prod I I := by
    unfold matrix filterPairs at h
    exact (mem_sep.mp h).1
  constructor
  · rintro ⟨p,u⟩
    ext z
    constructor
    · intro b
      obtain ⟨_,i,_,h,rfl⟩ := p _ b
      exact (matrix_iff i h).mpr ((k _ i _ h).mp ((u _ i _ h).mp b))
    intro b
    obtain ⟨_,i,_,h,rfl⟩ := mem_prod.mp (s b)
    exact (u _ i _ h).mpr ((k _ i _ h).mpr ((matrix_iff i h).mp b))
  rintro rfl
  exact ⟨fun _ h => mem_prod.mp (s h),fun _ i _ h => (matrix_iff i h).trans (k _ i _ h).symm⟩

def link : Forcing.Binary (Fin 4) := fun M v p q =>
  ∃ F ∈ v 0, ∃ a ∈ v 2, ∃ G ∈ v 0, ∃ b ∈ v 2, q = pair F a ∧ p = pair G b ∧
    ∃ W ∈ v 0, Connect (v 0) (v 1) F G W ∧ ∃ C ∈ M, pair W C ∈ v 3 ∧ pair a b ∈ C

theorem link_code : Forcing.Definable link := by
  intro β f p q
  unfold link Connect
  firstOrder

def rel (M Q I J H : Z) := Tower.relation link M ![Q,I,J,H] (terms Q I J) (terms Q I J)

theorem rel_mem (m : ModelsZF M) (q : Q ∈ M) (i : I ∈ Q) (h : J ∈ M) (g : H ∈ M) :
    rel M Q I J H ∈ M := by
  have a := terms_mem m q i h
  exact relation_mem m link_code (by
    intro n; fin_cases n; exact q; exact m.trans _ q i; exact h; exact g) a a

def Point.code (f : Point Q I J) := pair f.fn.graph f.seed

theorem Point.mem (f : Point Q I J) : f.code ∈ terms Q I J :=
  pair_mem_prod.mpr ⟨f.fn.in_book,f.inside⟩

theorem point_of (h : x ∈ terms Q I J) : ∃ f : Point Q I J, f.code = x := by
  obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp h
  exact ⟨⟨Term.from_book a,_,b⟩,rfl⟩

theorem Scale.rel_iff (d : Scale Q I R J j) (m : ModelsZF M)
    (g : graphOn (ambient Q I) j ∈ M) (f k : Point Q I J) :
    pair k.code f.code ∈ rel M Q I J (graphOn (ambient Q I) j) ↔ Lift.Belongs j f k := by
  have l := member_mem d.source.1 d.lo f.fn k.fn
  have e := (pair_graphOn (q := j)).mpr ⟨matrix_small d.dom l,rfl⟩
  constructor
  · intro b
    obtain ⟨_,_,_,_,_,_,_,_,_,_,a,c,_,_,r,_,_,u,h⟩ := relation_iff.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp c
    obtain rfl := (connect f.fn k.fn).mp r
    obtain rfl := (pair_graphOn.mp u).2
    exact h
  exact fun b => relation_iff.mpr ⟨k.mem,f.mem,_,f.fn.member,_,f.inside,_,k.fn.member,_,k.inside,
    rfl,rfl,_,l,(connect f.fn k.fn).mpr rfl,_,snd_in m.trans (m.trans _ g e),e,b⟩

end
end UniversalDet.Foundations.Lift
