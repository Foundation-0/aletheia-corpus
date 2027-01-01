import Continuum.RankedMatrix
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

def Row (M K H i R : Z) :=
  Relation R K ∧ ∀ a ∈ K, ∀ y ∈ K, pair a y ∈ R ↔ AtIndex M K H a y i

theorem row_code (k h i r : ι) :
    Expressible (fun M v => Row M (v k) (v h) (v i) (v r)) := by
  unfold Row Relation
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.link _ _ _) (at_code _ _ _ _ _)

theorem spec (j : i ∈ I) : Row M K H i (Width.slice K K (rankedRows M K I H) i) := by
  refine ⟨relation_iff.mpr (by unfold Width.slice filterPairs; exact sep_subset),?_⟩
  intro a u y v
  rw [Width.slice,pair_filterPairs,ranked_iff j u v,and_iff_right (pair_mem_prod.mpr ⟨u,v⟩)]

theorem row_exists (m : ModelsZF M) (k : K ∈ M) (h : H ∈ M) (j : i ∈ K) :
    ∃ R ∈ M, Row M K H i R :=
  ⟨_,slice_mem m k k (ranked_mem m k k h) (m.trans _ k j),spec j⟩

theorem Row.single (t : Row M Λ H i R) (m : ModelsZFC M) (k : Λ ∈ M)
    (h : H ∈ M) : UniqueValues R := by
  intro a x y p q
  obtain ⟨a',x'⟩ := pair_mem_prod.mp (relation_iff.mp t.1 p)
  have y' := (pair_mem_prod.mp (relation_iff.mp t.1 q)).2
  obtain ⟨f,u,r⟩ := sorted m (slot_mem m.1 k h (m.1.trans _ k a')) (show slot Λ H a ⊆ Λ from sep_subset)
  obtain ⟨b,v⟩ := (indexed_iff m k h a' u r).mp ((t.2 _ a' _ x').mp p)
  obtain ⟨d,w⟩ := (indexed_iff m k h a' u r).mp ((t.2 _ a' _ y').mp q)
  exact u.inj _ b _ d (v.symm.trans w)

theorem Row.other (t : Row M Λ H i R) (m : ModelsZFC M) (n : ModelsZFC N)
    (k : Λ ∈ M) (l : Λ ∈ N) (h : H ∈ M) (z : H ∈ N) :
    Row N Λ H i R := by
  refine ⟨t.1,?_⟩
  intro a w y e
  obtain ⟨f,u,r⟩ := sorted m (slot_mem m.1 k h (m.1.trans _ k w)) (show slot Λ H a ⊆ Λ from sep_subset)
  exact (t.2 _ w _ e).trans ((indexed_iff m k h w u r).trans (indexed_iff n l z w u r).symm)

theorem Row.internal (t : Row M K H i R) (m : ModelsZF M)
    (k : K ∈ M) (h : H ∈ M) (j : i ∈ K) : R ∈ M := by
  obtain ⟨F,u,s⟩ := row_exists m k h j
  have eq : R = F := by
    ext x
    by_cases b : x ∈ prod K K
    · obtain ⟨a,w,y,z,rfl⟩ := mem_prod.mp b
      exact (t.2 _ w _ z).trans (s.2 _ w _ z).symm
    exact iff_of_false (fun p => b (relation_iff.mp t.1 p)) (fun p => b (relation_iff.mp s.1 p))
  exact eq.symm ▸ u

theorem full_row (f : Full M V) (k : K ∈ M) (h : H ∈ M) :
    Row M K H i R ↔ Row V K H i R := by
  have z (a) (w : a ∈ K) (y : Z) : AtIndex M K H a y i ↔ AtIndex V K H a y i := by
    have j := slot_mem f.base k h (f.base.trans _ k w)
    rw [at_iff j,at_iff (f.sub j)]
    exact ⟨fun ⟨F,u,r⟩ => ⟨F,f.sub u,r⟩,fun ⟨F,u,r⟩ => ⟨F,f.graph j k u r.1.1,r⟩⟩
  exact ⟨fun r => ⟨r.1,fun _ w _ p => (r.2 _ w _ p).trans (z _ w _)⟩,
    fun r => ⟨r.1,fun _ w _ p => (r.2 _ w _ p).trans (z _ w _).symm⟩⟩
end
end CanonicalContinuum.Stationary
