import Continuum.Growth
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

local notation "D₀" => space M X
local notation "P₀" => priorSet X I D₀ (takeBelow i F)

structure Process (M X R I F : Z) : Prop where
  model : ModelsZF M
  carrier : X ∈ M
  length : I ∈ M
  ord : I.IsOrdinal
  graph : F ∈ M
  typed : IsFunc I (space M X) F
  step : ∀ i ∈ I, ∀ Y, pair i Y ∈ F → Y = advance X R (priorSet X I (space M X) (takeBelow i F))

structure Generated (M X R Y : Z) : Prop where
  member : Y ∈ M
  sub : Y ⊆ X
  closed : ∀ x ∈ X, pair Y x ∈ R → x ∈ Y
  induct : ∀ Q : Z → Prop, (∀ A ∈ M, A ⊆ X → (∀ x ∈ A, Q x) →
    ∀ x ∈ X, pair A x ∈ R → Q x) → ∀ x ∈ Y, Q x

namespace Process
variable (u : Process M X R I F)
include u

theorem earlier (a' : i ∈ I) : P₀ ∈ D₀ :=
  prior_mem u.model u.carrier u.length (u.model.power _ u.carrier)
    (take_mem u.model (u.model.trans _ u.length a') u.graph)

theorem sound (Q : Z → Prop) (rule : ∀ A ∈ M, A ⊆ X → (∀ x ∈ A, Q x) →
    ∀ x ∈ X, pair A x ∈ R → Q x) (a' : i ∈ I) (v : pair i Y ∈ F) : ∀ x ∈ Y, Q x := by
  induction i using ZFSet.inductionOn generalizing Y with
  | _ i ih =>
    have b := in_space.mp (u.earlier a')
    have h (x) (s' : x ∈ priorSet X I D₀ (takeBelow i F)) : Q x := by
      obtain ⟨_,j,t',B,_,k,l⟩ := mem_sep.mp s'
      obtain ⟨r',d⟩ := take_pair.mp k
      exact ih j d t' r' x l
    rw [u.step _ a' _ v]
    intro x f'
    obtain ⟨w,j⟩ := mem_sep.mp f'
    exact j.elim (h x) (rule _ b.2 b.1 h x w)

theorem repeated (a' : i ∈ I) (v : pair i Y ∈ F) (w : pair j Y ∈ F)
    (l : j ∈ i) : Generated M X R Y := by
  have b := (pair_mem_prod.mp (u.typed.1 v)).2
  have z := in_space.mp b
  refine ⟨z.2,z.1,?_,fun Q r' => u.sound Q r' a' v⟩
  have e := u.step i a' Y v
  have t : P₀ = Y := by
    ext x
    constructor
    · intro k
      rw [e]
      exact mem_sep.mpr ⟨(mem_sep.mp k).1,.inl k⟩
    exact fun k => mem_sep.mpr ⟨z.1 k,j,(pair_mem_prod.mp (u.typed.1 w)).1,Y,b,
      take_pair.mpr ⟨w,l⟩,k⟩
  intro x hx k
  rw [t] at e
  exact e.symm ▸ (show x ∈ advance X R Y from mem_sep.mpr ⟨hx,.inr k⟩)

theorem stable (l : ¬ Limit.Packing.Lists M D₀ I) : ∃ Y, Generated M X R Y := by
  by_contra h
  have one : Collapse.One I F := by
    intro i a' j b' Y v w
    rcases (u.ord.mem a').mem_trichotomous (u.ord.mem b') with t|t|t
    · exact (h ⟨_,u.repeated b' w v t⟩).elim
    · exact t
    exact (h ⟨_,u.repeated a' v w t⟩).elim
  exact l (Collapse.reverse_list u.model u.length (u.model.power _ u.carrier) u.graph u.typed one)
end Process

theorem generate (m : ModelsZF M) (h : X ∈ M) (r' : R ∈ M) :
    ∃ Y, Generated M X R Y := by
  obtain ⟨α,a',l⟩ := Limit.Packing.larger m (m.power _ h)
  obtain ⟨F,b,f',s'⟩ := trajectory m h a' (isOrdinal_toZFSet _) r'
  exact Process.stable ⟨m,h,a',isOrdinal_toZFSet _,b,f',s'⟩ l
end
end CanonicalContinuum.Intermediate
