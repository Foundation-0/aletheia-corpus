import Continuum.ListedFamily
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

/-- Fill missing rows by a fixed listed set. Every proper history
therefore includes that set when all filled rows are combined. -/
def Filled (D F X i y : Z) := (∃ A ∈ D, pair i A ∈ F ∧ y ∈ A) ∨
  (y ∈ X ∧ ¬ ∃ A ∈ D, pair i A ∈ F)

def filled (I K D F X : Z) := filterPairs (prod I K) (Filled D F X)

theorem filled_mem (v : ModelsZF V) (k' : K ∈ V) (l : I ∈ V)
    (d : D ∈ V) (h : F ∈ V) (u : X ∈ V) : filled I K D F X ∈ V := by
  have e : Expressible (fun _ (w : Option (Option (Option (Fin 3))) → Z) =>
    Filled (w (some (some (some 0)))) (w (some (some (some 1))))
      (w (some (some (some 2)))) (w (some none)) (w none)) := by unfold Filled; firstOrder
  have m : InModel V ![D,F,X] := by intro n; fin_cases n; exact d; exact h; exact u
  have t' := v.product l k'
  obtain ⟨φ,c⟩ := e
  apply v.filter t' _ _ m φ
  exact fun _ x _ y _ r => c _ v.trans (fun _ => False) _ (((m.cons (v.trans _ t' r)).cons x).cons y)

theorem fill_row (d : D ⊆ listed V K I) (f' : UniqueValues F)
    (u : X ∈ listed V K I) (i : Z) :
    ∃ f ∈ V, RowList I K (filled I K D F X) i f := by
  have w : ∃ A ∈ listed V K I, ∀ y, Filled D F X i y → y ∈ A := by
    by_cases a' : ∃ A ∈ D, pair i A ∈ F
    · obtain ⟨A,b',c⟩ := a'
      refine ⟨_,d b',?_⟩
      rintro y (⟨B,_,z',r'⟩|⟨_,n⟩)
      · exact f' z' c ▸ r'
      exact (n ⟨A,b',c⟩).elim
    refine ⟨_,u,?_⟩
    rintro y (⟨A,b',c,_⟩|l)
    · exact (a' ⟨A,b',c⟩).elim
    exact l.1
  obtain ⟨A,a',b'⟩ := w
  obtain ⟨s',f,t',r',c⟩ := mem_sep.mp a'
  refine ⟨f,t',⟨?_,r'.2⟩,fun _ _ i' => c _ (b' _ (pair_filterPairs.mp i').2)⟩
  intro z i'
  obtain ⟨x,p,y,q,rfl⟩ := mem_prod.mp (r'.1 i')
  exact pair_mem_prod.mpr ⟨p,(in_space.mp s').1 q⟩

theorem seconds (v : ModelsZF V) (k' : K ∈ V) (l : I ∈ V)
    (d : D ∈ V) (sub' : D ⊆ prod I K)
    (w : ∀ x ∈ A, ∃ i ∈ I, pair i x ∈ D) : Lists V D A := by
  let E := (prod D K).sep fun z => ∃ p ∈ D, ∃ i ∈ I, ∃ x ∈ K, z = pair p x ∧ p = pair i x
  have e : Expressible (fun _ (r : Option (Fin 3) → Z) =>
    ∃ p ∈ r (some 0), ∃ i ∈ r (some 1), ∃ x ∈ r (some 2),
      r none = pair p x ∧ p = pair i x) := by firstOrder
  have h : E ∈ V := e.sep v (v.product d k') ![D,I,K] (by
    intro n; fin_cases n; exact d; exact l; exact k')
  refine ⟨E,h,?_,?_⟩
  · intro p x y s' t'
    obtain ⟨_,_,_,_,_,_,_,j',b'⟩ := mem_sep.mp s'
    obtain ⟨_,_,_,_,_,_,_,j,c'⟩ := mem_sep.mp t'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    exact (pair_inj.mp (b'.symm.trans c')).2
  intro x hx
  obtain ⟨i,a,hp⟩ := w _ hx
  have x' := (pair_mem_prod.mp (sub' hp)).2
  exact ⟨_,hp,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,x'⟩,_,hp,i,a,x,x',rfl,rfl⟩⟩

theorem listed_union (v : ModelsZFC V) (k' : K ∈ V) (l : Λ ∈ V)
    (b' : Ordinal.omega0 ≤ κ) (d : D ∈ V) (s' : D ⊆ listed V K Λ)
    (h : F ∈ V) (f' : UniqueValues F) (u : X ∈ listed V K Λ) :
    Lists V Λ (priorSet K Λ D F) := by
  have g' := (in_space.mp (prior_mem v.1 k' l d h)).2
  have a' := filled_mem v.1 k' l d h (in_space.mp (mem_sep.mp u).1).2
  have sub' : filled Λ K D F X ⊆ prod Λ K := by unfold filled filterPairs; exact sep_subset
  apply (enumerate_rows v l k' a' b' sub' (fun i _ => fill_row s' f' u i)).chain _ v.1 l a' g'
  apply seconds v.1 k' l a' sub'
  intro x j'
  obtain ⟨c,i,z',A,r',t',w⟩ := mem_sep.mp j'
  exact ⟨i,z',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z',c⟩,.inl ⟨A,r',t',w⟩⟩⟩
end
end CanonicalContinuum.Gap
