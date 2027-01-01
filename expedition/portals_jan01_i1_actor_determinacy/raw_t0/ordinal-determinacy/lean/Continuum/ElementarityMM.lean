import Continuum.InternalMM
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

def OnOrder (M P R : Z) (α : UniversalDet.Ord) :=
  SSP M P R α →
    ∀ D ∈ M, D ⊆ prod α.toZFSet P → DenseRows α.toZFSet P R D →
    ∀ F ∈ M, F ⊆ prod α.toZFSet (prod α.toZFSet P) →
    (∀ G, Forcing.Generic M P R G → ∀ j ∈ α.toZFSet,
      Stationary (extension M G) α (readBits α.toZFSet G (row α.toZFSet P F j))) →
    ∃ H ∈ M, FilterOn P R H ∧ HitAll α.toZFSet H D ∧
      ∀ j ∈ α.toZFSet, Stationary M α (readBits α.toZFSet H (row α.toZFSet P F j))

theorem instance_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable) (i : Λ ∈ M)
    (p : P ∈ M) (r : R ∈ M) :
    Instance M omegaZ Λ P R ↔ (Base M P R → P.Nonempty → OnOrder M P R α) := by
  constructor
  · intro e b w s D d u k F f t y
    obtain ⟨q,a⟩ := w
    obtain ⟨H,h,v⟩ := e ((Validation.ordered_iff p r).mpr b.order) ⟨q,a,rfl⟩
      ((safe_iff b cnt i).mpr s) D d (fun _ z => mem_prod.mp (u z)) k F f
      ((table_iff m i p).mpr t) ((positive_names b cnt i f).mpr y)
    exact ⟨H,h,(meets_all_iff m i p).mp v⟩
  rintro e z ⟨q,a,_⟩ s D d u k F f t y
  have b : Base M P R := ⟨m,(Validation.ordered_iff p r).mp z⟩
  obtain ⟨H,h,v⟩ := e b ⟨q,a⟩ ((safe_iff b cnt i).mp s) D d (fun _ x => mem_prod.mpr (u _ x))
    k F f ((table_iff m i p).mp t) ((positive_names b cnt i f).mp y)
  exact ⟨H,h,(meets_all_iff m i p).mpr v⟩

theorem internal_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable) (i : Λ ∈ M) :
    Internal M omegaZ Λ ↔ MMPlusPlus M α := by
  constructor
  · rintro ⟨n,u⟩
    exact ⟨(Rows.next_iff i).mp n,fun P R b =>
      (instance_iff m cnt i b.order.conditions b.order.order).mp
        (u P b.order.conditions R b.order.order) b⟩
  rintro ⟨n,u⟩
  exact ⟨(Rows.next_iff i).mpr n,fun P p R r => (instance_iff m cnt i p r).mpr (u P R)⟩

/-- An internal forcing statement for a transitive model of arbitrary size. -/
def RankMM (V : Z) := ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ Internal V omegaZ α.toZFSet

theorem rank_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable) (a : Next M Ordinal.omega0 α) :
    RankMM M ↔ MMPlusPlus M α := by
  constructor
  · rintro ⟨β,k,h⟩
    have v := (internal_iff m cnt k).mp h
    rwa [Rows.next_unique a v.1]
  exact fun e => ⟨α,a.mem,(internal_iff m cnt a.mem).mpr e⟩

theorem down (e : Limit.Map M V σ) (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (a : Next M Ordinal.omega0 α) : MMPlusPlus M α ↔ RankMM V := by
  have f := Long.next_map e m.omega_mem a
  have eq : Limit.up σ Ordinal.omega0 = Ordinal.omega0 :=
    Ordinal.toZFSet_injective ((e.ord m.omega_mem).symm.trans e.fix)
  rw [eq] at f
  have p : Internal M omegaZ Λ ↔ Internal V (σ omegaZ) (σ Λ) :=
    e.finite (internal_code (0 : Fin 2) 1) (v := ![omegaZ,Λ]) (by
      intro i; fin_cases i; exact m.omega_mem; exact a.mem)
  rw [e.fix,e.ord a.mem,internal_iff m cnt a.mem] at p
  refine ⟨fun h => ⟨_,f.mem,p.mp h⟩,?_⟩
  rintro ⟨β,k,h⟩
  have n : Next V Ordinal.omega0 β := (Rows.next_iff k).mp h.1
  rw [Rows.next_unique n f] at h
  exact p.mpr h

end
end CanonicalContinuum.Reflection
