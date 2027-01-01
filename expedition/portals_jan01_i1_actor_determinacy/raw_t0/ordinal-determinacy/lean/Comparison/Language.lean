import Comparison.Operations
import UniversalDet.DefBinder

/-! First-order structures coded by relations on finite tuples.
A symbol is a relation together with a finite arity. Constants are
listed as a countable set of required parameters. Membership is an
available binary relation. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion OrdinalDefinition
namespace Language
variable {R S P n' k' j x y p q r l G K : Z} {α : Type} {n k : ℕ}


def tuple (v : Fin n → Z) := ZFSet.range fun i => pair (natZ i.val) (v i)

theorem tuple_at (v : Fin n → Z) (i : Fin n) : pair (natZ i.val) (v i) ∈ tuple v :=
  mem_range.mpr ⟨i,rfl⟩

theorem tuple_fn {v : Fin n → Z} (h : InModel X v) : IsFunc (natZ n) X (tuple v) := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨natZ_lt.mpr i.isLt,h i⟩
  intro i hi
  obtain ⟨j,lt,rfl⟩ := natZ_cases hi
  refine ⟨_,tuple_at v ⟨j,lt⟩,?_⟩
  intro x hx
  obtain ⟨a,e⟩ := mem_range.mp hx
  obtain ⟨t,k⟩ := pair_inj.mp e
  have eq : a = ⟨j,lt⟩ := Fin.ext (natZ_inj.mp t)
  exact k.symm.trans (congrArg v eq)

theorem tuple_in {v : Fin n → Z} (m : ModelsZF D) (hx : X ∈ D) (h : InModel X v) :
    tuple v ∈ Positions D X := Tuples.as_position m hx (tuple_fn h)

theorem tuple_hull {v : Fin n → Z}
    (closed : ∀ l : List (Letter X), posZ l ∈ H) (h : InModel X v) : tuple v ∈ H := by
  obtain ⟨l,_,e⟩ := posZ_onto (tuple_fn h)
  exact e ▸ closed l

inductive Formula (L : Z) : Type → Type 1 where
  | eq {α : Type} (i j : α) : Formula L α
  | mem {α : Type} (i j : α) : Formula L α
  | rel {α : Type} (r : Letter L) {k : ℕ} (g : Fin k → α) : Formula L α
  | neg {α : Type} (φ : Formula L α) : Formula L α
  | conj {α : Type} (φ ψ : Formula L α) : Formula L α
  | ex {α : Type} (φ : Formula L (Option α)) : Formula L α

def sat (X : Z) : {α : Type} → Formula L α → (α → Z) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .rel r g, v => tuple (v ∘ g) ∈ r.val
  | _, .neg φ, v => ¬ sat X φ v
  | _, .conj φ ψ, v => sat X φ v ∧ sat X ψ v
  | _, .ex φ, v => ∃ x ∈ X, sat X φ (bindVar x v)

def ElementaryIn (X L B : Z) :=
  B ⊆ X ∧ ∀ {α : Type} [Fintype α] (φ : Formula L α) (v : α → Z),
    InModel B v → (sat B φ v ↔ sat X φ v)

def translate (L : Z) : {α : Type} → Form α → Formula L α
  | _, .eq i j => .eq i j
  | _, .mem i j => .mem i j
  | _, .pred i => .neg (.eq i i)
  | _, .neg p => .neg (translate L p)
  | _, .conj p q => .conj (translate L p) (translate L q)
  | _, .ex p => .ex (translate L p)

theorem translated (X L : Z) (φ : Form α) (v : α → Z) :
    sat X (translate L φ) v ↔ UniversalDet.Holds X φ v := by
  unfold UniversalDet.Holds
  induction φ with
  | eq => rfl
  | mem => rfl
  | pred => simp [sat,translate,Form.sat]
  | neg p h => exact not_congr (h _)
  | conj p q a b => exact and_congr (a _) (b _)
  | ex p h => exact exists_congr fun x => and_congr_right fun _ => h (bindVar x v)

theorem ElementaryIn.hull (h : ElementaryIn X L B) (tr : X.IsTransitive) : Hull B X := by
  refine ⟨tr,h.1,?_⟩
  intro n φ v hv k
  have t := (translated B L (.ex φ) v).symm.trans
    ((h.2 (translate L (.ex φ)) v hv).trans (translated X L (.ex φ) v))
  obtain ⟨x,hx,e⟩ := t.mpr k
  exact ⟨x,hx,((translated B L φ _).symm.trans
    ((h.2 (translate L φ) _ (hv.cons hx)).trans (translated X L φ _))).mp e⟩

def Arguments (w X R b p : Z) :=
  ∃ n ∈ w, IsFunc n w b ∧ ∃ q ∈ R, IsFunc n X q ∧
    ∀ i ∈ n, ∀ j ∈ w, ∀ x ∈ X, pair i j ∈ b → pair i x ∈ q → pair j x ∈ p

theorem arguments_iff {f : α → ℕ} {v : α → Z} (h : IsFunc (natZ n) X p)
    (a : Fits f v p) (g : Fin k → α) :
    Arguments omegaZ X R (tuple (fun i => natZ (f (g i)))) p ↔ tuple (v ∘ g) ∈ R := by
  let b := fun i => natZ (f (g i))
  have e : InModel omegaZ b := fun i => natZ_in_omega _
  have t : InModel X (v ∘ g) := fun i => (pair_mem_prod.mp (h.1 (a (g i)))).2
  constructor
  · rintro ⟨r,_,d,q,hq,fn,m⟩
    obtain rfl := Iteration.equal_length d (tuple_fn e)
    have sub : tuple (v ∘ g) ⊆ q := by
      intro z hZ
      obtain ⟨i,rfl⟩ := mem_range.mp hZ
      have u := natZ_lt.mpr i.isLt
      obtain ⟨x,hx,c⟩ := (isFunc_iff.mp fn).2.2 _ u
      have k := m _ u _ (e i) _ hx (tuple_at b i) c
      have eq := (isFunc_iff.mp h).2.1 (a (g i)) k
      rw [← eq] at c
      exact c
    have eq := UniversalDet.Match.agree (tuple_fn t) fn (isFunc_iff.mp fn).2.1 sub (fun _ z => z)
    exact eq.symm ▸ hq
  · intro k'
    refine ⟨_,natZ_in_omega k,tuple_fn e,_,k',tuple_fn t,?_⟩
    intro i hi j _ x _ l u
    obtain ⟨r,lt,rfl⟩ := natZ_cases hi
    let j' : Fin k := ⟨r,lt⟩
    obtain rfl := (isFunc_iff.mp (tuple_fn e)).2.1 l (tuple_at b j')
    obtain rfl := (isFunc_iff.mp (tuple_fn t)).2.1 u (tuple_at (v ∘ g) j')
    exact a (g j')
end Language

end
end UniversalDet.TA
