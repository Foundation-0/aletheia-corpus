import Continuum.RecoverOrder
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet
local notation "P₀" => poset M I R K₀ I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G
local notation "A₀" => space V₀ K₀
local notation "L₀" => lattice M I R
local notation "F₀" => space M (prod I K₀)

def tableSet (M K P S : Z) :=
  (space M (prod K P)).sep fun T =>
    ∀ x ∈ K, ∀ p ∈ P, ∀ q ∈ P, relates S q p → pair x p ∈ T → pair x q ∈ T

def IndexTest (K P S F U G x J : Z) :=
  ∃ T ∈ U, (∀ i ∈ K, (i ∈ x ↔ ∃ p ∈ G, pair i p ∈ T)) ∧
    ∃ p ∈ G, testCut P S K T F K J p

def membershipIndex (M I R K G : Z) :=
  filterPairs (prod (space (extension M G) K) (lattice M I R))
    (IndexTest K (poset M I R K I) (inclusion (poset M I R K I)) (space M (prod I K))
      (tableSet M K (poset M I R K I) (inclusion (poset M I R K I))) G)

theorem tableSet_mem {P S : Z} (o : Base M P S) (k : K ∈ M) : tableSet M K P S ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∀ x ∈ v (some 0), ∀ p ∈ v (some 1), ∀ q ∈ v (some 1),
        relates (v (some 2)) q p → pair x p ∈ v none → pair x q ∈ v none) := by
    unfold relates
    firstOrder
  exact e.sep o.model (o.model.power _ (o.model.product k o.order.conditions)) ![K,P,S] (by
    intro i; fin_cases i; exact k; exact o.order.conditions; exact o.order.order)

namespace Data
variable (d : Setting M I R κ) (g : Generic M (poset M I R κ.toZFSet I)
  (inclusion (poset M I R κ.toZFSet I)) G)
include d g

theorem order_data : OrderData V₀ I R := by
  have b := d.forcing d.toBoard.all.1
  have s := b.ground g
  have o := d.base.order
  exact ⟨⟨b.zf g,s o.conditions,s o.order,o.domain,o.refl,o.trans⟩,d.antisymm⟩

theorem index_iff (x' : x ∈ A₀) (j : Region M I R J) :
    pair x J ∈ membershipIndex M I R K₀ G ↔ x ∈ intermediateModel M I R K₀ J G := by
  have o := d.forcing d.toBoard.all.1
  obtain ⟨a,v⟩ := in_space.mp x'
  rw [membershipIndex,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨x',d.lattice_iff.mpr j⟩)]
  constructor
  · rintro ⟨T,t,w,p,hp,l⟩
    obtain ⟨k,h⟩ := mem_sep.mp t
    have down : Down K₀ S₀ T := fun i k => h _ i _ (o.right k) _ (o.left k) k
    have eq : x = readBits K₀ G T := by
      ext i
      rw [readBits,mem_sep]
      exact ⟨fun b => ⟨a b,(w _ (a b)).mp b⟩,fun b => (w _ b.1).mpr b.2⟩
    rw [eq]
    refine ((d.restricts j).membership g d.levels (in_space.mp k).2 down).mpr ⟨p,hp,?_⟩
    intro i hi r s u z e
    exact l i hi r (o.left u) s (o.left z) u z (same_iff.mpr e)
  intro y
  obtain ⟨T,k,h,rfl⟩ := (nice_iff o g d.levels a).mp v
  obtain ⟨p,hp,l⟩ := ((d.restricts j).membership g d.levels (mem_inter.mp k).2 h).mp y
  exact ⟨T,mem_sep.mpr ⟨k,fun _ x _ _ _ _ u => h x u⟩,
    fun _ i => mem_sep.trans (and_iff_right i),p,hp,
    fun _ i _ _ _ _ u z e => l _ i _ _ u z (same_iff.mp e)⟩

set_option maxHeartbeats 800000 in
theorem index_mem : membershipIndex M I R K₀ G ∈ V₀ := by
  have o := d.forcing d.toBoard.all.1
  have m := o.zf g
  have s := o.ground g
  have y := m.product (m.power _ (s d.levels)) (s d.lattice_mem)
  let k := fun i : Fin 6 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 6))) → Z) =>
      IndexTest (v (k 0)) (v (k 1)) (v (k 2)) (v (k 3)) (v (k 4)) (v (k 5))
        (v (some none)) (v none)) := by
    unfold IndexTest testCut sameCut NoBit relates
    firstOrder
  obtain ⟨φ,t⟩ := e
  have p : InModel V₀ ![K₀,P₀,S₀,F₀,tableSet M K₀ P₀ S₀,G] := by
    intro j; fin_cases j
    · exact s d.levels
    · exact s o.order.conditions
    · exact s o.order.order
    · exact s d.frame.matrices
    · exact s (tableSet_mem o d.levels)
    · exact o.generic_mem g
  apply m.filter y _ _ p φ
  exact fun _ i _ j _ l => t _ m.trans (fun _ => False) _ (((p.cons (m.trans _ y l)).cons i).cons j)

end Data
end
end CanonicalContinuum.Rebuild
