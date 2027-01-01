import Continuum.FiniteAxioms
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

def candidate (V p : Z) := V.sep (Enumerates V p)

def Almost (M V : Z) := ∀ A ∈ V, ∃ B ∈ M, ∀ x ∈ A, x ∈ M → x ∈ B

theorem almost (h : Geology.Ground M V) : Almost M V := by
  intro A a
  exact ⟨_,h.1.1.rank_mem (h.ordinal (h.zfc.1.rankOrdinal a)),
    fun _ i j => rankIn_iff.mpr ⟨j,rank_lt_of_mem i⟩⟩

/-- Relativize to the class given by the finite test, with the index
still a free variable. -/
theorem relative (φ : Form ι) (i : τ) (f : ι → τ) :
    Expressible (fun V v => Holds (candidate V (v i)) φ (v ∘ f)) := by
  induction φ generalizing τ with
  | eq a b => exact Expressible.eq (f a) (f b)
  | mem a b => exact Expressible.member (f a) (f b)
  | pred a =>
    exact Block.change (Expressible.eq (f a) (f a)).neg
      (fun _ _ => ⟨fun h => (h rfl).elim,fun h => False.elim h⟩)
  | neg _ ih => exact (ih i f).neg
  | conj _ _ ih jh => exact (ih i f).conj (jh i f)
  | @ex α ψ ih =>
    let g := fun j : Option α => Option.map f j
    have r : Expressible (fun V v => ∃ x ∈ V, Enumerates V (v i) x ∧
        Holds (candidate V (v i)) ψ (bindVar x v ∘ g)) := by
      apply Expressible.bound
      apply Expressible.conj (enumerates_code (some i) none)
      apply Block.change (ih (some i) g)
      intro W v
      rw [show bindVar (v none) (v ∘ some) = v from funext fun j => by cases j <;> rfl]
      rfl
    apply Block.change r
    intro W v
    have eq (x) : bindVar x v ∘ g = bindVar x (v ∘ f) :=
      funext fun j => by cases j <;> rfl
    constructor
    · rintro ⟨x,h,u,w⟩
      exact ⟨x,mem_sep.mpr ⟨h,u⟩,eq x ▸ w⟩
    rintro ⟨x,h,u⟩
    exact ⟨x,(mem_sep.mp h).1,(mem_sep.mp h).2,(eq x).symm ▸ u⟩

def asks (φ : Form (Option ι)) : Block.Predicate Unit ι := fun V p v x =>
  Enumerates V (p ()) x ∧ Holds (candidate V (p ())) φ (bindVar x v)

theorem asks_code (φ : Form (Option ι)) : Block.Described (asks φ) := by
  intro τ f g i
  apply Expressible.conj (enumerates_code (f ()) i)
  let r : Option ι → τ := fun a => a.elim i g
  apply Block.change (relative φ (f ()) r)
  intro V v
  rw [show v ∘ r = bindVar (v i) (v ∘ g) from funext fun j => by cases j <;> rfl]
  rfl

def Collects (M V : Z) :=
  ∀ {ι : Type} [Fintype ι] (φ : Form (Option ι)), ∀ A ∈ V, ∃ B ∈ M,
    ∀ v, InModel A v → (∃ y ∈ M, Holds M φ (bindVar y v)) →
      ∃ y ∈ B, Holds M φ (bindVar y v)

theorem collects (v : ModelsZF V) (i' : p ∈ V) (e : M = candidate V p)
    (w : Almost M V) : Collects M V := by
  subst M
  intro ι _ φ A h
  obtain ⟨Y,a',c⟩ := Block.collection v h (asks_code φ) (v := fun _ => p) (fun _ => i')
  obtain ⟨B,b',k'⟩ := w _ a'
  refine ⟨B,b',?_⟩
  rintro u l ⟨x,s',t'⟩
  obtain ⟨y,y',q,r'⟩ := c u l ⟨x,(mem_sep.mp s').1,(mem_sep.mp s').2,t'⟩
  exact ⟨y,k' _ y' (mem_sep.mpr ⟨v.trans _ a' y',q⟩),r'⟩
end
end CanonicalContinuum.Validation
