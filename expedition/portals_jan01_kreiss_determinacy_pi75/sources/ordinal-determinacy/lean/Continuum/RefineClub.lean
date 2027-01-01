import Continuum.LongClub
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

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

theorem Tall.up (l : Tall M K μ) (r : Minor M V μ) (k : μ.toZFSet ∈ M) :
    Tall V K μ := by
  obtain ⟨_,P,R,G,b,g,rfl,p⟩ := r
  refine ⟨b.ground g l.mem,l.ord,l.limit,l.uncountable,?_⟩
  intro X h s' w
  obtain ⟨Y,y,q,t,z⟩ := cover b g k l.uncountable p _ l.mem X h s' w
  obtain ⟨a,u,v⟩ := l.bound _ y t z
  exact ⟨a,u,fun _ i => v (q i)⟩

theorem Tall.down (l : Tall V K μ) (s : M ⊆ V) (k : K ∈ M) : Tall M K μ :=
  ⟨k,l.ord,l.limit,l.uncountable,fun _ i p w => l.bound _ (s i) p (small_up s w)⟩

def ahead (K C : Z) := filterPairs (prod K K) fun x y => x ∈ y ∧ y ∈ C

theorem ahead_mem (m : ModelsZF M) (k : K ∈ M) (h : C ∈ M) : ahead K C ∈ M := by
  have e : Expressible (fun _ (w : Option (Option (Option (Fin 1))) → Z) =>
      w (some none) ∈ w none ∧ w none ∈ w (some (some (some 0)))) := by firstOrder
  have t' := m.product k k
  have v : InModel M (fun _ : Fin 1 => C) := fun _ => h
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

def above (K H : Z) := filterPairs (prod K K) fun x y =>
  x ∈ y ∧ ∀ z ∈ K, pair x z ∈ H → z ∈ y

theorem above_mem (m : ModelsZF M) (k : K ∈ M) (h : H ∈ M) : above K H ∈ M := by
  have e : Expressible (fun _ (w : Option (Option (Option (Fin 2))) → Z) =>
    w (some none) ∈ w none ∧ ∀ z ∈ w (some (some (some 0))),
      pair (w (some none)) z ∈ w (some (some (some 1))) → z ∈ w none) := by firstOrder
  have t' := m.product k k
  have v : InModel M ![K,H] := by intro i; fin_cases i; exact k; exact h
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

theorem Tall.refine (l : Tall M K μ) (r : Minor M V μ) (h : C ∈ V) (c : Omega.Closed K C) :
    ∃ D ∈ M, Omega.Closed K D ∧ D ⊆ C := by
  have v := r.ground.zfc
  have k := r.ground.sub l.mem
  have e := ahead_mem v.1 k h
  have co (x) (i : x ∈ K) : ∃ y ∈ K, pair x y ∈ ahead K C := by
    obtain ⟨y,j,u⟩ := c.2.1 x i
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,u⟩⟩
  obtain ⟨F,f',fn,s'⟩ := Omega.select v k k e co
  obtain ⟨H,u,p,_,q⟩ := r.uniform _ l.mem _ l.mem _ f' fn.1 (isFunc_unique fn)
  have m := r.1.1
  have g := above_mem m l.mem u
  have next (x) (i : x ∈ K) : ∃ y ∈ K, pair x y ∈ above K H := by
    have z := slot_mem m l.mem u (m.trans _ l.mem i)
    obtain ⟨y,j,t⟩ := l.bound _ z sep_subset (q _ i)
    obtain ⟨a,b,d⟩ := (isFunc_iff.mp fn).2.2 _ i
    have w := t (mem_sep.mpr ⟨b,p d⟩)
    have z' := (l.ord.mem j).mem_trans (pair_filterPairs.mp (s' d)).2.1 w
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,z',
      fun _ a b => t (mem_sep.mpr ⟨a,b⟩)⟩⟩
  refine ⟨_,cluster_mem m l.mem g,l.club r.1 g next
    (fun _ _ _ _ w => (pair_filterPairs.mp w).2.1),?_⟩
  intro a a'
  obtain ⟨j,b,d⟩ := mem_sep.mp a'
  apply c.2.2 a j b
  intro x i
  obtain ⟨y,y',z,z',t,w⟩ := d _ i
  obtain ⟨s,s₁,s₂⟩ := (isFunc_iff.mp fn).2.2 _ (l.ord.mem_trans y' j)
  have b' := (pair_filterPairs.mp (s' s₂)).2
  have q' := (l.ord.mem j).mem_trans ((pair_filterPairs.mp w).2.2 _ s₁ (p s₂)) z'
  exact ⟨s,q',((l.ord.mem j).mem q').mem_trans t b'.1,b'.2⟩
end
end CanonicalContinuum.Stationary
