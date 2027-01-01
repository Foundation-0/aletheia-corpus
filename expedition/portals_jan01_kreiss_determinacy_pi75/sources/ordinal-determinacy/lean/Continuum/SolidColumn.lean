import Continuum.Colors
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

theorem column_exists (m : ModelsZFC M) (l : Omega.Big M κ) (a' : α < κ)
    (h : F ∈ M) (u : y ∈ Λ) (s' : Spread M Λ A₀ F y) :
    ∃ i ∈ A₀, Solid M omegaZ Λ F i y := by
  by_contra no
  have k := l.card.1
  have a := l.low m.1 a'
  let B := Omega.subsets M κ
  let E := avoid M Λ A₀ F B y
  have b : B ∈ M := l.subsets_mem m.1
  have e : E ∈ M := avoid_mem m.1 k a h b (m.1.trans _ k u)
  have co (i) (j : i ∈ A₀) : ∃ C ∈ B, pair i C ∈ E := by
    have w : ¬ Solid M omegaZ Λ F i y := fun p => no ⟨_,j,p⟩
    unfold Solid at w
    push Not at w
    obtain ⟨C,v,r,z⟩ := w
    have p : C ∈ B := in_space.mpr ⟨fun _ i => r.1 _ i,v⟩
    exact ⟨C,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,p⟩,r,z⟩⟩
  obtain ⟨G,g,fn,d⟩ := Omega.select m a b e co
  have t : Omega.Clubs M κ A₀ G := by
    refine ⟨a,g,fn,?_⟩
    intro i _ C p
    have j := (in_space.mp (pair_mem_prod.mp (fn.1 p)).2).2
    exact (Omega.closed_iff j).mp (pair_filterPairs.mp (d p)).2.1
  have c := (t.diagonal m l).inter (l.tail m.1 a') m l
  obtain ⟨i,i',x,x',w,v,q⟩ := s' _ c.mem ((Omega.closed_iff c.mem).mpr c)
  obtain ⟨C,p,r⟩ := (isFunc_iff.mp fn).2.2 _ i'
  have j := (in_space.mp p).2
  obtain ⟨z,y'⟩ := mem_inter.mp w
  have it := ((isOrdinal_toZFSet κ).mem x').isTransitive _ (mem_sep.mp y').2 i'
  exact (pair_filterPairs.mp (d r)).2.2 ⟨x,x',(mem_sep.mp z).2 _ it i' C j r,v,q⟩

def stops (M K I F : Z) := filterPairs (prod I K) fun i t =>
  ∀ y ∈ K, t ∈ y → ¬ Solid M omegaZ K F i y

theorem stops_mem (m : ModelsZF M) (k : K ∈ M) (l : I ∈ M) (h : F ∈ M) :
    stops M K I F ∈ M := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun M (r : Option (Option (Option (Fin 3))) → Z) =>
    ∀ y ∈ r (w 1), r none ∈ y → ¬ Solid M (r (w 0)) (r (w 1)) (r (w 2)) (r (some none)) y) := by
    apply Expressible.boundedAll
    apply Expressible.impl (Expressible.member _ _) (solid_code _ _ _ _ _).neg
  have v : InModel M ![omegaZ,K,F] := by intro i; fin_cases i; exact m.omega_mem; exact k; exact h
  have t' := m.product l k
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

theorem unbounded_column (m : ModelsZFC M) (l : Omega.Big M κ) (a' : α < κ)
    (h : F ∈ M) (s' : ∀ t ∈ Λ, ∃ y ∈ Λ, t ∈ y ∧ Spread M Λ A₀ F y) :
    ∃ i ∈ A₀, Omega.Unbounded Λ (colors M Λ (Width.slice Λ Λ F i)) := by
  by_contra no
  have k := l.card.1
  have a := l.low m.1 a'
  have co (i) (j : i ∈ A₀) : ∃ t ∈ Λ, pair i t ∈ stops M Λ A₀ F := by
    have p : ¬ Omega.Unbounded Λ (colors M Λ (Width.slice Λ Λ F i)) :=
      fun r => no ⟨_,j,r⟩
    unfold Omega.Unbounded at p
    push Not at p
    obtain ⟨t,v,w⟩ := p
    exact ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,v⟩,
      fun _ r e q => w _ r e (mem_sep.mpr ⟨r,(solid_iff r).mp q⟩)⟩⟩
  obtain ⟨t,i,r⟩ := Gap.bounded m l a (small_ordinal m.1 k a') (stops_mem m.1 k a h) co
  obtain ⟨y,u,p,f'⟩ := s' _ i
  obtain ⟨j,w,z⟩ := column_exists m l a' h u f'
  obtain ⟨x,e,q⟩ := r _ w
  exact (pair_filterPairs.mp q).2 _ u (((isOrdinal_toZFSet κ).mem u).isTransitive _ p e) z
end
end CanonicalContinuum.Stationary
