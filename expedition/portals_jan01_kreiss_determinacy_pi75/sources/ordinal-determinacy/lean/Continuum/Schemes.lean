import Continuum.Satisfaction
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

theorem bound_graphs (m : Basic M) (a' : A ∈ M) {v : ι → Z} (h : InModel M v) :
    Graphs M A (fun x => bindVar x v) := by
  rintro (_|i)
  · exact m.identity a'
  exact m.constant a' (h i)

theorem separates (m : Basic M) (v : ModelsZF V) (s' : M ⊆ V) (c : Collects M V) :
    Separates M :=
  fun _ φ _ u _ i => satisfaction m v s' c φ i (bound_graphs m i u)

theorem replaces (m : Basic M) (v : ModelsZF V) (s' : M ⊆ V) (c : Collects M V) :
    Replaces M := by
  intro n φ w hw A a' d
  obtain ⟨X,h,l⟩ := graph_bound v s' (bound_graphs m a' hw)
  obtain ⟨B,b',r'⟩ := c φ X h
  have t (x) (i' : x ∈ A) (y) (j' : y ∈ M) (p : Holds M φ (bindVar y (bindVar x w))) :
      y ∈ B := by
    obtain ⟨z,k',q⟩ := r' _ (l _ i') ⟨y,j',p⟩
    have eq := (d _ i').unique (y₁ := z) ⟨m.trans _ b' k',q⟩ ⟨j',p⟩
    exact eq ▸ k'
  let u := fun a => bindVar (first a) (bindVar (second a) w)
  have g : Graphs M (prod B A) u := by
    rintro (_|_|i)
    · exact m.carry_graph (f₁ := id) b' a' (m.identity b')
    · exact m.latter b' a'
    exact m.constant (m.product b' a') (hw i)
  have p := satisfaction m v s' c φ (m.product b' a') g
  refine ⟨_,m.ops.2.2.2.2.1 _ b' _ a' _ p,?_⟩
  intro y
  have eq (x) : u (pair y x) = bindVar y (bindVar x w) := by
    unfold u; rw [first_pair,second_pair]
  constructor
  · intro k'
    obtain ⟨i',x,j',r⟩ := mem_sep.mp k'
    exact ⟨m.trans _ b' i',x,j',eq x ▸ (mem_sep.mp r).2⟩
  rintro ⟨k',x,j',r⟩
  have z := t x j' y k' r
  exact mem_sep.mpr ⟨z,x,j',mem_sep.mpr ⟨pair_mem_prod.mpr ⟨z,j'⟩,(eq x).symm ▸ r⟩⟩

theorem candidate_zfc (v : ModelsZF V) (i' : p ∈ V) (e : M = candidate V p)
    (t' : M.IsTransitive) (w : Almost M V) (q : FiniteTest M) : ModelsZFC M := by
  have m := basic t' q
  have s' : M ⊆ V := by rw [e]; unfold candidate; exact sep_subset
  have c : Collects M V := collects v i' e w
  exact ⟨⟨t',m.empty,m.pairing,m.union,m.power,m.infinity,separates m v s' c,
    replaces m v s' c⟩,m.ac⟩
end
end CanonicalContinuum.Validation
