import Continuum.SortedRows
namespace CanonicalContinuum.Stationary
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
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

theorem wider (p : Sorted X D F) (o : D.IsOrdinal) (s : D ⊆ K) :
    Sorted X K F := by
  refine ⟨⟨fun _ i => prod_sub (fun _ j => j) s (p.1.1 i),p.1.2⟩,?_⟩
  intro x h a _ z b _
  have r := (pair_mem_prod.mp (p.1.1 z)).2
  refine ⟨fun i => (p.2 x h a r z b (o.isTransitive _ r i)).mp i,?_⟩
  rintro ⟨y,i,j,u⟩
  exact (p.2 x h a r z b (pair_mem_prod.mp (p.1.1 u)).2).mpr ⟨y,i,j,u⟩

def rankedRows (M K I H : Z) := filterPairs (prod (prod I K) K) fun p y =>
  ∃ i ∈ I, ∃ a ∈ K, p = pair i a ∧ AtIndex M K H a y i

theorem ranked_mem (m : ModelsZF M) (k : K ∈ M) (l : I ∈ M) (h : H ∈ M) :
    rankedRows M K I H ∈ M := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun M (r : Option (Option (Option (Fin 3))) → Z) =>
    ∃ i ∈ r (w 0), ∃ a ∈ r (w 1), r (some none) = pair i a ∧
      AtIndex M (r (w 1)) (r (w 2)) a (r none) i) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply at_code
  have v : InModel M ![I,K,H] := by intro i; fin_cases i; exact l; exact k; exact h
  have t' := m.product (m.product l k) k
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

theorem ranked_iff (k : i ∈ I) (w : a ∈ K) (u : y ∈ K) :
    pair (pair i a) y ∈ rankedRows M K I H ↔ AtIndex M K H a y i := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,e,q⟩ := pair_filterPairs.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact q
  exact fun q => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨k,w⟩,u⟩,
    i,k,a,w,rfl,q⟩

theorem appears (m : ModelsZFC M) (k : Λ ∈ M) (l : Δ ∈ M)
    (n : Next M η α) (s' : α < κ) (h : H ∈ Thin M Δ Λ Λ) (u : a ∈ Λ) (r : pair a y ∈ H) :
    ∃ i ∈ A₀, pair (pair i a) y ∈ rankedRows M Λ A₀ H := by
  have b := (in_space.mp (mem_sep.mp h).1).2
  have j := (pair_mem_prod.mp ((in_space.mp (mem_sep.mp h).1).1 r)).2
  have v := slot_mem m.1 k b (m.1.trans _ k u)
  have z : slot Λ H a ⊆ Λ := sep_subset
  have p := ((thin_iff m.1 l k k ⟨_,u⟩).mp h).2 _ u
  obtain ⟨f,q,t⟩ := sorted_index m.1 l n m (fun _ i => i) v z p
  have e := q.into y (mem_sep.mpr ⟨j,r⟩)
  refine ⟨_,e,(ranked_iff e u j).mpr ((at_iff v).mpr ⟨_,q.source,?_,?_⟩)⟩
  · exact wider t (isOrdinal_toZFSet _) (sub s'.le)
  exact pair_graphOn.mpr ⟨mem_sep.mpr ⟨j,r⟩,rfl⟩

theorem thin_colors (m : ModelsZFC M) (l : Omega.Big M κ) (k : Δ ∈ M)
    (n : Next M η α) (s' : α < κ) (h : H ∈ Thin M Δ Λ Λ)
    (u : Omega.Unbounded Λ (colors M Λ H)) :
    ∃ i ∈ A₀, Omega.Unbounded Λ (colors M Λ (Width.slice Λ Λ (rankedRows M Λ A₀ H) i)) := by
  apply unbounded_column m l s' (ranked_mem m.1 l.card.1 n.mem (in_space.mp (mem_sep.mp h).1).2)
  intro x t
  obtain ⟨y,w,e,q⟩ := u _ t
  refine ⟨y,w,e,?_⟩
  intro C c z
  obtain ⟨a,p,r,j,b⟩ := (mem_sep.mp q).2 _ c z
  obtain ⟨i,i',f⟩ := appears m l.card.1 k n s' h p b
  exact ⟨i,i',a,p,r,j,f⟩
end
end CanonicalContinuum.Stationary
