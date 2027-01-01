import Foundations.LiftPair

/-! Interpret finite tuples of terms at a single argument. Pointwise
satisfaction is a set in the source, and choice provides a term for
each existential witness whenever one exists. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {α' β' : Type}

def eval (v : α' → Term Q I) (a : Z) : α' → Z := fun i => (v i).get a

def graphs (v : α' → Term Q I) : α' → Z := fun i => (v i).graph

def Check (T : Z → (α' → Z) → (β' → Z) → Prop) (Q : Z) (v : α' → Z) (a : Z) (w : β' → Z) :=
  ∃ B ∈ Q, ∃ u, InModel B u ∧ (∀ i, pair a (u i) ∈ v i) ∧ T Q u w

theorem check_code [Fintype α'] {T : Z → (α' → Z) → (β' → Z) → Prop} (c : Block.Code T)
    (v : α' → ι) (a : ι) (w : β' → ι) :
    Expressible (fun M r => Check T M (r ∘ v) (r a) (r ∘ w)) := by
  unfold Check
  apply Expressible.bound
  apply Block.exists_tuple (R := fun M r u =>
    (∀ i, pair (r (some a)) (u i) ∈ r (some (v i))) ∧ T M u (r ∘ some ∘ w))
  intro γ f g
  apply Expressible.conj
  · apply finite_all
    intro i
    firstOrder
  exact c g (f ∘ some ∘ w)

theorem check_iff [Fintype α'] {T : Z → (α' → Z) → (β' → Z) → Prop}
    (m : ModelsZF Q) (v : α' → Term Q I) (i : a ∈ I) (w : β' → Z) :
    Check T Q (graphs v) a w ↔ T Q (eval v a) w := by
  constructor
  · rintro ⟨_,_,u,_,b,h⟩
    have e : eval v a = u := funext fun j => ((v j).entry i).mp (b j)
    rwa [e]
  intro h
  obtain ⟨_,r,s⟩ := bounded_tuple m (v := eval v a) (fun j => (v j).maps i)
  exact ⟨_,r,_,s,fun j => (v j).atPoint i,h⟩

theorem point_mem [Fintype ι] (m : ModelsZF Q) (i : I ∈ Q)
    (p : Form ι) (v : ι → Term Q I) :
    I.sep (fun a => Holds Q p (eval v a)) ∈ Q := by
  let T := fun W (w : ι → Z) (_ : Empty → Z) => Holds W p w
  have c : Block.Code T := fun f _ => Forcing.pure_expr p f
  have e : I.sep (fun a => Holds Q p (eval v a)) =
      I.sep (fun a => Check T Q (graphs v) a Empty.elim) := by
    ext a
    simp only [mem_sep]
    exact and_congr_right fun h => (check_iff (T := T) m v h Empty.elim).symm
  rw [e]
  exact AtSeed.sep (check_code c some none Empty.elim) m i
    (v := graphs v) (fun j => (v j).member)

theorem select [Fintype ι] (m : ModelsZFC Q) (i : I ∈ Q)
    (p : Form (Option ι)) (v : ι → Term Q I) :
    ∃ f : Term Q I, ∀ a ∈ I, Holds Q p.ex (eval v a) →
      Holds Q p (bindVar (f.get a) (eval v a)) := by
  let T : Forcing.Binary ι := fun W u a z => Check (Tower.Witness p) W u a (fun _ => z)
  have c : Forcing.Definable T :=
    fun r a z => check_code (Tower.witness_code p) r a (fun _ => z)
  obtain ⟨_,b,_,g,r,k⟩ := select_on m c (v := graphs v) (fun j => (v j).member) i
  let f := Term.ofFn m.1 b g r
  refine ⟨f,?_⟩
  rintro a h ⟨z,t,u⟩
  apply (check_iff (T := Tower.Witness p) m.1 v h (fun _ => f.get a)).mp
  exact k _ _ (f.atPoint h) ⟨_,t,(check_iff (T := Tower.Witness p) m.1 v h (fun _ => z)).mpr u⟩

end
end UniversalDet.Foundations.Lift
