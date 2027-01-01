import Continuum.SharedIndex
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}

def via (I J F G R : Z) (x y : Z) :=
  ∃ i ∈ I, ∃ j ∈ J, pair i j ∈ R ∧ pair i x ∈ F ∧ pair j y ∈ G

def forward (D I J F G R : Z) := filterPairs (prod D D) (via I J F G R)
def backward (D I J F G R : Z) := filterPairs (prod I J) fun i j =>
  ∃ x ∈ D, ∃ y ∈ D, pair x y ∈ R ∧ pair i x ∈ F ∧ pair j y ∈ G

theorem forward_mem (m : ModelsZF M) (d : D ∈ M) (a' : I ∈ M) (b' : J ∈ M)
    (f' : F ∈ M) (g' : G ∈ M) (h : R ∈ M) : forward D I J F G R ∈ M := by
  let w := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 5))) → Z) =>
    via (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4))
      (v (some none)) (v none)) := by unfold via; firstOrder
  have u : InModel M ![I,J,F,G,R] := by
    intro i; fin_cases i; exact a'; exact b'; exact f'; exact g'; exact h
  have t' := m.product d d
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ u φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((u.cons (m.trans _ t' r)).cons x).cons y)

theorem backward_mem (m : ModelsZF M) (d : D ∈ M) (a' : I ∈ M) (b' : J ∈ M)
    (f' : F ∈ M) (g' : G ∈ M) (h : R ∈ M) : backward D I J F G R ∈ M := by
  let w := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
    ∃ x ∈ v (w 0), ∃ y ∈ v (w 0), pair x y ∈ v (w 3) ∧
      pair (v (some none)) x ∈ v (w 1) ∧ pair (v none) y ∈ v (w 2)) := by firstOrder
  have u : InModel M ![D,F,G,R] := by intro i; fin_cases i; exact d; exact f'; exact g'; exact h
  have t' := m.product a' b'
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ u φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((u.cons (m.trans _ t' r)).cons x).cons y)

theorem rectangle (m : ModelsZF M) (n : ModelsZF N)
    (a' : I ∈ M) (b' : J ∈ M) (i' : I ∈ N) (j' : J ∈ N) (d : D ∈ M) (d' : D ∈ N)
    (i₁ : Index M N I D f₁) (i₂ : Index M N J D f₂)
    (s' : space M (prod D D) ⊆ space N (prod D D)) (h : R ∈ M) :
    R ∩ prod I J ∈ N := by
  let F := graphOn I f₁
  let G := graphOn J f₂
  let E := forward D I J F G R
  have e : E ∈ N := (in_space.mp (s' (in_space.mpr ⟨by unfold forward filterPairs; exact sep_subset,
    forward_mem m d a' b' i₁.source i₂.source h⟩))).2
  have eq : R ∩ prod I J = backward D I J F G E := by
    ext z
    constructor
    · intro k'
      obtain ⟨p,q⟩ := mem_inter.mp k'
      obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp q
      have l := i₁.into _ u
      have r := i₂.into _ v
      have f' : pair i (f₁ i) ∈ F := pair_graphOn.mpr ⟨u,rfl⟩
      have g' : pair j (f₂ j) ∈ G := pair_graphOn.mpr ⟨v,rfl⟩
      exact pair_filterPairs.mpr ⟨q,_,l,_,r,pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨l,r⟩,i,u,j,v,p,f',g'⟩,f',g'⟩
    intro k'
    have s : z ∈ prod I J := by
      unfold backward filterPairs at k'
      exact (mem_sep.mp k').1
    obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp s
    obtain ⟨_,x,_,y,_,r',t',p⟩ := pair_filterPairs.mp k'
    obtain ⟨_,a,w,b,c,l,f',g'⟩ := pair_filterPairs.mp r'
    have f := i₁.inj a w i u ((pair_graphOn.mp f').2.symm.trans (pair_graphOn.mp t').2)
    have g := i₂.inj b c j v ((pair_graphOn.mp g').2.symm.trans (pair_graphOn.mp p).2)
    exact mem_inter.mpr ⟨f ▸ g ▸ l,s⟩
  rw [eq]
  exact backward_mem n d' i' j' i₁.target i₂.target e
end
end CanonicalContinuum.Gap
