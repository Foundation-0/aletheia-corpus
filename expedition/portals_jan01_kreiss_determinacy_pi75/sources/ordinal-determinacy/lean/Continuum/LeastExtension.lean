import Continuum.TruthValues
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}
local notation "X₀" => events M P R
local notation "L₀" => space M X₀
local notation "Q₀" => negative P R U
local notation "R₀" => inclusion Q₀
local notation "H₀" => hits Q₀ G
local notation "Z₀" => prod X₀ signs
local notation "Y₀" => readBits K G T
local notation "T₀" => rules N M P R K T Y₀

/-- Existence and minimality among arbitrary transitive ZF sets.
The producing generic can be taken to be a subset of the ground power set of P. -/
structure GeneratedModel (M V x W : Z) : Prop where
  ground : Ground M W
  sub : W ⊆ V
  member : x ∈ W
  least : ∀ N, ModelsZF N → M ⊆ N → x ∈ N → W ⊆ N

theorem Algebra.least (d : Algebra M P R K T U) (m : ModelsZFC M)
    (g : Generic M P R G) : GeneratedModel M (extension M G) Y₀ (extension M H₀) := by
  have b' := d.base
  have v := b'.zf g
  have l := b'.ground g
  have w := hits_mem v (l d.neg_base.order.conditions) (b'.generic_mem g)
  refine ⟨⟨m,_,_,_,d.neg_base,d.generic g,rfl⟩,evaluations_subset (eval_extension _ _) v l w,
    d.reads g,?_⟩
  exact fun _ n s' h => evaluations_subset (eval_extension _ _) n s' (d.hits_in g n s' h)

theorem least_extension (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (k' : K ∈ M) (v : x ∈ extension M G) (l : x ⊆ K) :
    ∃ Q S H, Base M Q S ∧ Generic M Q S H ∧ H ⊆ space M P ∧
      GeneratedModel M (extension M G) x (extension M H) := by
  obtain ⟨T,a',d,rfl⟩ := (nice_iff o g k' l).mp v
  obtain ⟨U,j'⟩ := exists_algebra o k' (mem_inter.mp a').2 d
  exact ⟨_,_,_,j'.neg_base,j'.generic g,fun _ i' =>
    (mem_sep.mp (j'.neg_event (hit_iff.mp i').1)).1,j'.least m g⟩

theorem GeneratedModel.degree (w : GeneratedModel M V y W) : Below M V x y ↔ x ∈ W :=
  ⟨fun h => h W w.ground.zfc w.ground.sub w.sub w.member,
    fun h N n s' _ k' => w.least N n.1 s' k' h⟩

theorem GeneratedModel.unique (w : GeneratedModel M V y W) (n : GeneratedModel M V y N) :
    W = N :=
  ZFSet.ext (fun _ => ⟨fun i' => w.least N n.ground.zfc.1 n.ground.sub n.member i',
    fun j' => n.least W w.ground.zfc.1 w.ground.sub w.member j'⟩)

theorem degree_membership (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (k' : K ∈ M) (v : y ∈ extension M G) (l : y ⊆ K) :
    ∃! W, GeneratedModel M (extension M G) y W ∧
      ∀ x, Below M (extension M G) x y ↔ x ∈ W := by
  obtain ⟨_,_,_,_,_,_,w⟩ := least_extension m o g k' v l
  exact ⟨_,⟨w,fun _ => w.degree⟩,fun _ n => n.1.unique w⟩
end
end CanonicalContinuum.Intermediate
