import V3Invariant.Classes
import V3Invariant.Fusion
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

local notation "g₀" => realized I κ.toZFSet G
local notation "T₀" => tags M I κ.toZFSet
local notation "Y₀" => space M (prod I κ.toZFSet)
local notation "C₀" => classes M I κ.toZFSet W (realized I κ.toZFSet G)

local notation "R₀" => Rows M I κ.toZFSet W (realized I κ.toZFSet G)

def FromOrder (I R K x : Z) := x = I ∨ x = R ∨ x = K

/-- Full §23.2. The degree order quantifies over all actual grounds.
The bijection and both copies are sets of the actual extension. -/
theorem degrees (m : ModelsZFC M) (o : GroundOrder M I R) (n : I.Nonempty)
    (a : ∀ {i j}, pair i j ∈ R → pair j i ∈ R → i = j)
    (k : Omega.Big M κ)
    (pow : ∀ α < κ, ∃ β < κ, ∃ f ∈ M, Approx.Surjects β.toZFSet (α.toZFSet.powerset ∩ M) f)
    (s : ∃ α < κ, ∃ f ∈ M, Approx.Surjects α.toZFSet I f) :
    Base M P₀ S₀ ∧ Def M (FromOrder I R Λ) P₀ ∧ Def M (FromOrder I R Λ) S₀ ∧
      (∀ α < κ, OrdinalClosed M P₀ S₀ α) ∧
      (∀ B ∈ P₀, ∃ f, Cone.Iso M P₀ S₀ B f) ∧
      ∀ G, Generic M P₀ S₀ G →
        Cone.Decides M P₀ S₀ Y₀ (G : Z) ∧
        (∀ α < κ, ∀ h ∈ extension M G, IsFunc α.toZFSet M h → h ∈ M) ∧
        (∃ L ∈ extension M G, (∀ F, F ∈ L ↔ AllFilters (extension M G) I R F) ∧
          ∃ Q ∈ extension M G, (∀ D, D ∈ Q ↔ ClassOf M (extension M G) Λ D) ∧
          ∃ f, graphOn L f ∈ extension M G ∧ (∀ F ∈ L, f F ∈ Q) ∧
            (∀ D ∈ Q, ∃! F, F ∈ L ∧ f F = D) ∧
            ∀ F ∈ L, ∀ H ∈ L, Ordered M (extension M G) (f F) (f H) ↔ H ⊆ F) ∧
        ∃ Q ∈ extension M G, ∃ E ∈ extension M G, E ⊆ prod Q Q ∧
          Presents (ClassOf M (extension M G) Λ) (Ordered M (extension M G)) Q E ∧
          ∃ X Y, Def (extension M G) (fun x=>x = Q ∨ x = E) X ∧
            Def (extension M G) (fun x=>x = Q ∨ x = E) Y ∧
            ∃ f, graphOn I f ∈ extension M G ∧ (∀ i ∈ I, f i ∈ X) ∧
              (∀ p ∈ X, ∃! i, i ∈ I ∧ p = f i) ∧
              ∀ i ∈ I, ∀ j ∈ I, pair i j ∈ R ↔ pair (f i) (f j) ∈ Y := by
  have d : Setting M I R κ := ⟨arena_of_order m o n a k,pow,s⟩
  have p : Def M (FromOrder I R Λ) P₀ := recipe d.toBoard
    (parameter o.conditions (.inl rfl)) (parameter o.order (.inr (.inl rfl)))
    (parameter d.levels (.inr (.inr rfl)))
  refine ⟨d.forcing o.conditions,p,p.incl m.1,fun _ i=>d.ordinal_closed i,
    fun _ i=>Cone.isomorphic d.toArena i,?_⟩
  intro G g
  obtain ⟨Q,q,E,e,u,h⟩ := presentation d g
  obtain ⟨X,Y,b,c,_,z⟩ := intrinsic d g
    (parameter (T:=fun x=>x = Q ∨ x = E) q (.inl rfl)) (parameter e (.inr rfl)) h
  exact ⟨Cone.decides d.toArena g,fun _ i _ j=>d.old_lists i g j,quotient d g,
    Q,q,E,e,u,h,X,Y,b,c,z⟩

theorem sequence_order (d : Arena M I R κ) (g : Generic M P₀ S₀ G)
    (f : AllFilters M I R W) (w : AllFilters M I R X) :
    GroundLE M V₀ (sequence M I Λ W g₀) (sequence M I Λ X g₀) ↔ X ⊆ W := by
  have e := base_ground d g
  rw [GroundLE,← Intermediate.below_grounds e]
  have l {H : Z} (a : AllFilters M I R H) :=
    (rows_from_classes d g a.1 a.2).trans (sequence_from d)
  have r (H : Z) := (sequence_to (W:=H) (G:=G) d).trans (classes_from_rows d)
  refine ⟨fun h=>(d.reverse_order g f.2 f.1 w.2 w.1).mp
    (((r W).below V₀).trans (h.trans ((l w).below V₀))),?_⟩
  exact fun s=>((r X).trans ((d.coarsen g f.2 f.1 w.2 s).trans (l f))).below V₀

theorem definability {π : Z → Prop} (d : Setting M I R κ) (g : Generic M P₀ S₀ G)
    (h : Definition.Class V₀ π M) (k : Def V₀ π Λ) :
    Def V₀ π (testOrder M V₀ Λ) ∧
    (∀ x ∈ space V₀ Λ, ∀ y ∈ space V₀ Λ,
      pair x y ∈ testOrder M V₀ Λ ↔ GroundLE M V₀ x y) ∧
    ∃ X Y, Def V₀ π X ∧ Def V₀ π Y ∧
      ∃ f, graphOn I f ∈ V₀ ∧ (∀ i ∈ I, f i ∈ X) ∧
        (∀ p ∈ X, ∃! i, i ∈ I ∧ p = f i) ∧
        ∀ i ∈ I, ∀ j ∈ I, pair i j ∈ R ↔ pair (f i) (f j) ∈ Y := by
  obtain ⟨X,b,c,p⟩ := Definition.points d g h k
  obtain ⟨Y,_,l,_,v⟩ := Data.reconstruct d g
  obtain rfl : X = Y := ZFSet.ext fun i=>(p i).trans (l i).symm
  exact ⟨Definition.table d g h k,fun _ i _ j=>(testOrder_iff i j).trans
    (Intermediate.below_grounds (base_ground d.toArena g)),_,_,b,c,v⟩

end
end V3Invariant.Degrees
