import Continuum.ListedUnion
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
open CanonicalContinuum.Intermediate
local notation "U₁" => priorSet K Λ D F

/-- Each step contains a C-member covering the earlier D-members.
The first step covers the given seed. -/
def Step (I C D X F Y : Z) := ∃ A ∈ C, (∀ x ∈ A, x ∈ Y) ∧
  (∀ i ∈ I, ∀ Z ∈ D, pair i Z ∈ F → ∀ x ∈ Z, x ∈ A) ∧
  ((¬ ∃ i ∈ I, ∃ Z ∈ D, pair i Z ∈ F) → ∀ x ∈ X, x ∈ A)

def steps (V I C D X : Z) :=
  filterPairs (prod (histories V I D) D) (Step I C D X)

theorem steps_mem (v : ModelsZF V) (l : I ∈ V) (a' : C ∈ V) (b' : D ∈ V) (u : X ∈ V) :
    steps V I C D X ∈ V := by
  let w := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 4))) → Z) =>
    Step (r (w 0)) (r (w 1)) (r (w 2)) (r (w 3)) (r (some none)) (r none)) := by
    unfold Step; firstOrder
  have m : InModel V ![I,C,D,X] := by intro n; fin_cases n; exact l; exact a'; exact b'; exact u
  have t' := v.product (histories_mem v l b') b'
  obtain ⟨φ,c⟩ := e
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

structure Chain (K I C D X F : Z) : Prop where
  typed : IsFunc I D F
  step : ∀ i ∈ I, ∀ Y, pair i Y ∈ F → Step I C D X (takeBelow i F) Y

theorem chain_exists (v : ModelsZFC V) (k' : K ∈ V) (l : Omega.Big V κ)
    (c : CofinalFamily V K Λ C) (d : CofinalFamily V K Λ D)
    (u : X ∈ listed V K Λ) :
    ∃ F ∈ V, Chain K Λ C D X F := by
  have k := l.card.1
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  have types := listed_iff (K := K) (A := X) v.1 k n
  have w := steps_mem v.1 k c.1 d.1 (types.mp u).1.2
  have total (i) (i' : i ∈ Λ) (F) (h : F ∈ V) (f' : IsFunc i D F) :
      ∃ Y ∈ D, pair F Y ∈ steps V Λ C D X := by
    have j' := in_histories ((isOrdinal_toZFSet κ).isTransitive _ i') h f'
    have useA (A) (a' : A ∈ C)
        (r' : ∀ j ∈ Λ, ∀ Z ∈ D, pair j Z ∈ F → ∀ x ∈ Z, x ∈ A)
        (t' : (¬ ∃ j ∈ Λ, ∃ Z ∈ D, pair j Z ∈ F) → ∀ x ∈ X, x ∈ A) :
        ∃ Y ∈ D, pair F Y ∈ steps V Λ C D X := by
      obtain ⟨Y,b',z'⟩ := d.2.2 _ (c.2.1 a')
      exact ⟨Y,b',pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨j',b'⟩,A,a',fun _ r => z' r,r',t'⟩⟩
    by_cases a : ∃ j ∈ Λ, ∃ Z ∈ D, pair j Z ∈ F
    · obtain ⟨j,b,Z,y',z'⟩ := a
      obtain ⟨x,p⟩ := ((listed_iff v.1 k n).mp (d.2.1 y')).2.1
      have p' := (in_space.mp (mem_sep.mp (d.2.1 y')).1).1 p
      have ne : (priorSet K Λ D F).Nonempty := ⟨x,mem_sep.mpr ⟨p',j,b,Z,y',z',p⟩⟩
      have mu := prior_mem v.1 k' k d.1 h
      have size := listed_union v k' k l.uncountable.le d.1 d.2.1 h (isFunc_unique f') u
      obtain ⟨A,e,t'⟩ := c.2.2 _ ((listed_iff v.1 k n).mpr ⟨in_space.mp mu,ne,size⟩)
      apply useA _ e _ (fun no => (no ⟨j,b,Z,y',z'⟩).elim)
      intro r i₁ W i₂ i₃ x i₄
      exact t' (mem_sep.mpr
        ⟨(in_space.mp (mem_sep.mp (d.2.1 i₂)).1).1 i₄,r,i₁,W,i₂,i₃,i₄⟩)
    obtain ⟨A,e,t'⟩ := c.2.2 _ u
    exact useA _ e (fun j b Z y z => (a ⟨j,b,Z,y,z⟩).elim) (fun _ _ r => t' r)
  obtain ⟨F,h,f',r'⟩ := history v k _ d.1 _ w total
  exact ⟨F,h,f',fun _ i' _ y' => (pair_filterPairs.mp (r' _ i' _ y')).2⟩
end
end CanonicalContinuum.Gap
