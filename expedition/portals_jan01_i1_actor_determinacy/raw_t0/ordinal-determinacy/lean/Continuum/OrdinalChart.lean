import Continuum.Psi
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

def Cartesian (M K X : Z) := ∀ z ∈ M, z ∈ X ↔ ∃ a ∈ K, ∃ b ∈ K, z = pair a b

def Numbering (M K X D F : Z) :=
  Listing.OrdinalTest D ∧ IsFunc D X F ∧ (∀ i ∈ D, ∃ A ∈ M, Listing.Unused X i F A ∧
    ∃ x ∈ A, Best K A x ∧ pair i x ∈ F) ∧ Iteration.Covers D X F

def Chart (M K F : Z) :=
  ∃ X ∈ M, Cartesian M K X ∧ ∃ D ∈ M, (∀ i ∈ D, i ∈ K) ∧ Numbering M K X D F

theorem cartesian_iff (m : ModelsZF M) (k : K ∈ M) (x : X ∈ M) :
    Cartesian M K X ↔ X = prod K K := by
  constructor
  · intro h
    ext z
    exact ⟨fun y => mem_prod.mpr ((h z (m.trans _ x y)).mp y),
      fun y => (h z (m.trans _ (m.product k k) y)).mpr (mem_prod.mp y)⟩
  rintro rfl _ _
  exact mem_prod

theorem numbering_iff : Numbering M K (prod K K) D F ↔ Recovery.ListSquare M K D F := by
  constructor
  · rintro ⟨a,b,v,t⟩
    refine ⟨⟨a,b,fun i j => ?_⟩,t⟩
    obtain ⟨A,u,w,x,s,h,e⟩ := v i j
    exact ⟨A,u,w,x,s,pair_filterPairs.mpr ⟨pair_mem_prod.mpr
      ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ i => w.1 _ i),u⟩,w.1 _ s⟩,h⟩,e⟩
  rintro ⟨⟨a,b,v⟩,t⟩
  refine ⟨a,b,fun i j => ?_,t⟩
  obtain ⟨A,u,w,x,s,h,e⟩ := v i j
  exact ⟨A,u,w,x,s,(pair_filterPairs.mp h).2,e⟩

set_option maxHeartbeats 600000 in
theorem chart_code (k f : ι) : Expressible (fun M v => Chart M (v k) (v f)) := by
  unfold Chart Cartesian Numbering Listing.OrdinalTest Listing.Unused Best
    Limit.Packing.Row Limit.Packing.Below Limit.Packing.Le Iteration.Covers
  firstOrder

theorem chart_iff (m : ModelsZF M) (k : K ∈ M) :
    Chart M K F ↔ ∃ D ∈ M, D ⊆ K ∧ Recovery.ListSquare M K D F := by
  constructor
  · rintro ⟨X,v,u,D,z,t,g⟩
    obtain rfl := (cartesian_iff m k v).mp u
    exact ⟨_,z,fun _ i => t _ i,numbering_iff.mp g⟩
  rintro ⟨D,z,t,g⟩
  exact ⟨_,m.product k k,(cartesian_iff m k (m.product k k)).mpr rfl,_,z,
    fun _ i => t i,numbering_iff.mpr g⟩

theorem chart_exists (m : ModelsZF M) (b : CardinalIn M κ) (l : Ω₀ ≤ κ) :
    ∃ F ∈ M, Chart M Λ F := by
  have o := isOrdinal_toZFSet κ
  obtain ⟨D,d,F,f,p⟩ := Recovery.canonical_list m b.1 o
  refine ⟨_,f,(chart_iff m b.1).mpr ⟨_,d,?_,p⟩⟩
  rcases (Listing.ordinal_iff.mp p.1.1).mem_trichotomous o with t|t|t
  · exact o.isTransitive _ t
  · exact t ▸ (fun _ i => i)
  have a (i j x : Z) (e : pair i x ∈ F) (r : pair j x ∈ F) := Recovery.reverse_unique p e r
  obtain ⟨y,y',r⟩ := bounded o p.1 t a
  obtain ⟨η,v,rfl⟩ := Ordinal.mem_toZFSet_iff.mp y'
  rw [← Ordinal.toZFSet_add_one] at r
  have h := (b.limit m l).succ_lt v
  have z := low m b.1 h
  have w := reverse_list m b.1 (m.product z z) f a r
  obtain ⟨α,i,T,u,j,c⟩ := packs m b l _ h _ h
  have e : Lists M α.toZFSet (prod (η+1).toZFSet (η+1).toZFSet) := ⟨T,u,j,c⟩
  exact ((e.chain w m (low m b.1 i) (m.product z z) b.1).contra m b i).elim

theorem chart_agree (m : ModelsZF M) (n : ModelsZF N) (k : K ∈ M) (l : K ∈ N)
    (p : Chart M K F) (q : Chart N K G) : F = G := by
  obtain ⟨_,_,_,r⟩ := (chart_iff m k).mp p
  obtain ⟨_,_,_,s⟩ := (chart_iff n l).mp q
  exact ZFSet.ext fun _ => ⟨fun i => Recovery.unique_list r s i,fun i => Recovery.unique_list s r i⟩

end
end CanonicalContinuum.Referee
