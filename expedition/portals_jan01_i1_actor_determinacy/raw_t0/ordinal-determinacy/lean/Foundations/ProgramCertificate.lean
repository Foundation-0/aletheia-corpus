import Foundations.ProgramOps

/-! First-order certificates for the shift. A table lists the
values of all terms, checks the membership relation and records
the values on constant terms. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

def HasTerms (W Q I J T : Z) := ∀ p ∈ W, p ∈ T ↔
  ∃ f ∈ Q, IsFunc I Q f ∧ ∃ a ∈ J, p = pair f a

def Collapse (W Q I J G T D L : Z) :=
  IsFunc T D L ∧ (∀ y ∈ D, ∃ p ∈ T, pair p y ∈ L) ∧
  ∀ p ∈ T, ∀ x ∈ D, pair p x ∈ L → ∀ y ∈ W,
    y ∈ x ↔ ∃ q ∈ T, Lift.link W ![Q,I,J,G] p q ∧ pair q y ∈ L

def Check (W ω Q I J G D S : Z) :=
  ∃ T ∈ W, ∃ L ∈ W, HasTerms W Q I J T ∧ Collapse W Q I J G T D L ∧
    IsFunc Q D S ∧ ∀ x ∈ Q, ∀ y ∈ D, Lift.constGraph W ![Q,I,ω,L] x y → pair x y ∈ S

theorem check_code (ω q i j g d s : ι) :
    Expressible (fun W v => Check W (v ω) (v q) (v i) (v j) (v g) (v d) (v s)) := by
  unfold Check HasTerms Collapse Lift.constGraph Lift.link Lift.Connect
  firstOrder

def checks : Batch (Fin 5) 2 :=
  fun W v u => Check W (v 0) (v 1) (v 2) (v 3) (v 4) (u 0) (u 1)

theorem checks_code : Block.Code checks := fun f g =>
  check_code (f 0) (f 1) (f 2) (f 3) (f 4) (g 0) (g 1)

theorem terms_iff (m : ModelsZF P) (q : Q ∈ P) (i : I ∈ Q) (l : J ∈ P) (t : T ∈ P) :
    HasTerms P Q I J T ↔ T = Lift.terms Q I J := by
  have h (p) : p ∈ Lift.terms Q I J ↔ ∃ f ∈ Q, IsFunc I Q f ∧ ∃ a ∈ J, p = pair f a := by
    constructor
    · intro u
      obtain ⟨_,v,_,z,rfl⟩ := mem_prod.mp u
      exact ⟨_,(book_iff.mp v).1,(book_iff.mp v).2,_,z,rfl⟩
    rintro ⟨_,u,v,_,z,rfl⟩
    exact pair_mem_prod.mpr ⟨book_iff.mpr ⟨u,v⟩,z⟩
  constructor
  · intro a
    ext p
    exact ⟨fun e => (h _).mpr ((a _ (m.trans _ t e)).mp e),
      fun e => (a _ (m.trans _ (Lift.terms_mem m q i l) e)).mpr ((h _).mp e)⟩
  rintro rfl
  exact fun _ _ => h _

theorem function_graph (h : IsFunc X Y F) :
    ∃ j : Z → Z, F = graphOn X j ∧ ∀ x ∈ X, j x ∈ Y := by
  have a (x) : ∃ y, x ∈ X → pair x y ∈ F := by
    by_cases i : x ∈ X
    · obtain ⟨_,l,_⟩ := h.2 _ i
      exact ⟨_,fun _ => l⟩
    exact ⟨∅,fun l => (i l).elim⟩
  choose j e using a
  refine ⟨j,?_,fun _ i => (pair_mem_prod.mp (h.1 (e _ i))).2⟩
  ext z
  constructor
  · intro i
    obtain ⟨_,b,_,_,rfl⟩ := mem_prod.mp (h.1 i)
    exact pair_graphOn.mpr ⟨b,isFunc_unique h i (e _ b)⟩
  intro i
  obtain ⟨_,b,rfl⟩ := mem_graphOn.mp i
  exact e _ b

end
end UniversalDet.Foundations.Program
