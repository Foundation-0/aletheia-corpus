import Continuum.Paint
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

structure Tall (M K : Z) (μ : UniversalDet.Ord) : Prop where
  mem : K ∈ M
  ord : K.IsOrdinal
  limit : Limit.NoLast K
  uncountable : Ordinal.omega0 < μ
  bound : ∀ X ∈ M, X ⊆ K → Short M μ X → ∃ t ∈ K, X ⊆ t

theorem regular_tall (m : ModelsZFC M) (l : Omega.Big M κ) : Tall M Λ κ := by
  refine ⟨l.card.1,isOrdinal_toZFSet _,(Limit.noLast_iff _).mpr (l.limit m.1),l.uncountable,?_⟩
  intro X h s' w
  obtain ⟨α,t,F,u,fn,c⟩ := w
  have v : IsFunc α.toZFSet Λ F :=
    ⟨fun _ i => prod_sub (fun _ j => j) s' (fn.1 i),fn.2⟩
  obtain ⟨β,p,q⟩ := l.reg _ t _ u v
  have e := (l.limit m.1).succ_lt p
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr e,?_⟩
  intro x i
  obtain ⟨j,j',r⟩ := c _ i
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
  rcases ((isOrdinal_toZFSet κ).mem (s' i)).mem_trichotomous (isOrdinal_toZFSet β) with z|z|z
  · exact .inr z
  · exact .inl z
  exact (mem_irrefl _ (q _ j' _ r z)).elim

def Hits (R a : Z) := Limit.NoLast a ∧
  ∀ x ∈ a, ∃ y ∈ a, ∃ z ∈ a, x ∈ y ∧ pair y z ∈ R

def cluster (K R : Z) := K.sep (Hits R)

theorem cluster_mem (m : ModelsZF M) (k : K ∈ M) (r : R ∈ M) : cluster K R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) => Hits (v (some 0)) (v none)) := by
    unfold Hits Limit.NoLast; firstOrder
  exact e.sep m k (fun _ => R) (fun _ => r)

theorem Tall.walk (l : Tall M K μ) (m : ModelsZFC M) (r : R ∈ M)
    (next : ∀ x ∈ K, ∃ y ∈ K, pair x y ∈ R)
    (inc : ∀ x ∈ K, ∀ y ∈ K, pair x y ∈ R → x ∈ y) (i' : i ∈ K) :
    ∃ a ∈ K, i ∈ a ∧ Hits R a := by
  obtain ⟨f,hf,first,step⟩ := dc_zfc m _ l.mem _ r next ⟨i,i'⟩
  have lt (n : ℕ) := inc _ (f n).property _ (f (n+1)).property (step n)
  let X := K.sep fun y => ∃ j ∈ omegaZ, pair j y ∈ playZ f
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ j ∈ v (some 0), pair j (v none) ∈ v (some 1)) := by firstOrder
  have h : X ∈ M := e.sep m.1 l.mem ![omegaZ,playZ f] (by
    intro a; fin_cases a; exact m.1.omega_mem; exact hf)
  have size : Short M μ X := by
    refine ⟨_,l.uncountable,playZ f,hf,⟨?_,(play_isFunc f).2⟩,fun _ j => (mem_sep.mp j).2⟩
    intro z v
    obtain ⟨a,u,y,t,rfl⟩ := mem_prod.mp ((play_isFunc f).1 v)
    exact pair_mem_prod.mpr ⟨u,mem_sep.mpr ⟨t,a,u,v⟩⟩
  obtain ⟨b,j,u⟩ := l.bound X h sep_subset size
  let S : Set Z := {a | a ∈ K ∧ ∀ n : ℕ, (f n).val ∈ a}
  have q (n : ℕ) : (f n).val ∈ b :=
    u (mem_sep.mpr ⟨(f n).property,_,natZ_in_omega n,(seqZ_apply _ n _).mpr rfl⟩)
  obtain ⟨a,⟨p,w⟩,no⟩ := ZFSet.mem_wf.has_min S ⟨b,j,q⟩
  have high (x) (v : x ∈ a) : ∃ n, x ∈ (f n).val := by
    by_contra bad
    apply no x ⟨l.ord.mem_trans v p,?_⟩ v
    intro n
    rcases (l.ord.mem (f (n+1)).property).mem_trichotomous ((l.ord.mem p).mem v) with y|y|y
    · exact ((l.ord.mem p).mem v).isTransitive _ y (lt n)
    · exact y ▸ lt n
    exact (bad ⟨_,y⟩).elim
  refine ⟨a,p,show i ∈ a from (show (f 0).val = i from congrArg Subtype.val first) ▸ w 0,⟨⟨_,w 0,rfl⟩,?_⟩,?_⟩
  · intro x v
    obtain ⟨n,q⟩ := high _ v
    exact ⟨_,w n,q⟩
  intro x v
  obtain ⟨n,q⟩ := high _ v
  exact ⟨_,w n,_,w (n+1),q,step n⟩

theorem Tall.club (l : Tall M K μ) (m : ModelsZFC M) (r : R ∈ M)
    (next : ∀ x ∈ K, ∃ y ∈ K, pair x y ∈ R)
    (inc : ∀ x ∈ K, ∀ y ∈ K, pair x y ∈ R → x ∈ y) : Omega.Closed K (cluster K R) := by
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro i a'
    obtain ⟨t,p,q,u⟩ := l.walk m r next inc a'
    exact ⟨_,p,q,mem_sep.mpr ⟨p,u⟩⟩
  intro a u h c
  refine mem_sep.mpr ⟨u,h,?_⟩
  intro x v
  obtain ⟨t,p,q,y⟩ := c _ v
  obtain ⟨b,i,z,j,k⟩ := (mem_sep.mp y).2.2 _ q
  exact ⟨b,(l.ord.mem u).mem_trans i p,z,(l.ord.mem u).mem_trans j p,k⟩
end
end CanonicalContinuum.Stationary
