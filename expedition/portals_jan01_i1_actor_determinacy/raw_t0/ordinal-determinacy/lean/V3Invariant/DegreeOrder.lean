import V3Invariant.FilterLattice
import V3Invariant.Cofinite
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

/-- Printed test with all the actual grounds. -/
def GroundLE (M V x y : Z) :=
  ∀ U, Geology.Ground U V → M ⊆ U → y ∈ U → x ∈ U

def Block (M V K x : Z) :=
  (space V K).sep fun y=>GroundLE M V x y ∧ GroundLE M V y x

def ClassOf (M V K D : Z) := ∃ x ∈ space V K, D = Block M V K x

def Ordered (M V D E : Z) := ∀ x ∈ D, ∀ y ∈ E, GroundLE M V x y

theorem block_eq (v : Geology.Ground M V) : Block M V K x = Rebuild.degree M V K x := by
  unfold Block Rebuild.degree
  simp only [Intermediate.below_grounds v, GroundLE]

theorem class_iff (v : Geology.Ground M V) : ClassOf M V K D ↔ Degree M V K D := by
  unfold ClassOf Degree
  simp only [block_eq v]

theorem order_iff (v : Geology.Ground M V) : Ordered M V C D ↔ RevOrder M V D C :=
  ⟨fun h _ j _ i=>(Intermediate.below_grounds v).mpr (h _ i _ j),
    fun h _ i _ j=>(Intermediate.below_grounds v).mp (h _ j _ i)⟩

theorem base_ground (d : Arena M I R κ) (g : Generic M P₀ S₀ G) :
    Geology.Ground M V₀ := ⟨d.zfc,_,_,_,d.forcing d.toBoard.all.1,g,rfl⟩

/-- A genuine internal bijection onto the quotient by mutual comparison. -/
theorem quotient (d : Setting M I R κ) (g : Generic M P₀ S₀ G) :
    ∃ L ∈ V₀, (∀ F, F ∈ L ↔ AllFilters V₀ I R F) ∧
    ∃ Q ∈ V₀, (∀ D, D ∈ Q ↔ ClassOf M V₀ Λ D) ∧
    ∃ f, graphOn L f ∈ V₀ ∧ (∀ F ∈ L, f F ∈ Q) ∧
      (∀ D ∈ Q, ∃! F, F ∈ L ∧ f F = D) ∧
      ∀ F ∈ L, ∀ H ∈ L, Ordered M V₀ (f F) (f H) ↔ H ⊆ F := by
  have v := base_ground d.toArena g
  have a := Data.order_data d g
  have z := Data.transport d g
  obtain ⟨Q,q,e⟩ := Data.degree_set d g
  let f := Rebuild.fiber (space V₀ Λ) (lattice M I R) (membershipIndex M I R Λ G)
  have m := v.zfc.1
  have b := m.power _ (v.sub d.levels)
  have l := v.sub d.lattice_mem
  have t := Data.index_mem d g
  have y : graphOn (filters V₀ I R) f ∈ V₀ :=
    graph_mem m (filters_mem a) (by unfold f Rebuild.fiber; model)
  refine ⟨_,filters_mem a,fun _=>filters_iff a,_,q,fun _=>(e _).trans (class_iff v).symm,
    f,y,fun _ i=>(e _).mpr (z.points _ ((filters_iff a).mp i)),?_,?_⟩
  · intro D i
    obtain ⟨F,k,rfl⟩ := z.onto _ ((e _).mp i)
    refine ⟨_,⟨(filters_iff a).mpr k,rfl⟩,?_⟩
    rintro H ⟨b,w⟩
    have p := (filters_iff a).mp b
    have r := (z.order _ k _ k).mpr (fun _ j=>j)
    change f H = f F at w
    refine le_antisymm ((z.order _ p _ k).mp ?_) ((z.order _ k _ p).mp ?_)
    · change RevOrder M V₀ (f H) (f F)
      rw [w]; exact r
    change RevOrder M V₀ (f F) (f H)
    rw [w]; exact r
  intro F i H j
  exact (order_iff v).trans (z.order _ ((filters_iff a).mp j) _ ((filters_iff a).mp i))

theorem fundamental (d : Setting M I R κ) (g : Generic M P₀ S₀ G) :
    (∀ J, Region V₀ I R J →
      Geology.Ground M (intermediateModel M I R Λ J G) ∧
        Geology.Ground (intermediateModel M I R Λ J G) V₀) ∧
    (∀ X ∈ V₀, (∀ W ∈ X, AllFilters V₀ I R W) → X ∈ M) ∧
    ∃ F ∈ M, Approx.Surjects Λ (tags M I Λ) F ∧
      (∀ W, AllFilters V₀ I R W → representative M I Λ F G W ∈ V₀ ∧
        representative M I Λ F G W ⊆ Λ ∧
        ∀ J, Region V₀ I R J → (representative M I Λ F G W ∈ intermediateModel M I R Λ J G ↔ J ∈ W)) ∧
      (∀ W X, AllFilters V₀ I R W → AllFilters V₀ I R X →
        (GroundLE M V₀ (representative M I Λ F G W) (representative M I Λ F G X) ↔ X ⊆ W)) ∧
      (∀ x ∈ V₀, x ⊆ Λ → ∃! W, AllFilters V₀ I R W ∧
        GroundLE M V₀ x (representative M I Λ F G W) ∧ GroundLE M V₀ (representative M I Λ F G W) x) := by
  refine ⟨fun _ h=>Intermediate.projected d.zfc d.toBoard ((d.same_regions g).mp h) g,
    fun _=>d.no_new_families g,?_⟩
  simpa only [Intermediate.below_grounds (base_ground d.toArena g),GroundLE] using d.degrees g

end
end V3Invariant.Degrees
