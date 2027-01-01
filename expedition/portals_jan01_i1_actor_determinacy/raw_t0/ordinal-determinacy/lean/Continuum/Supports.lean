import Continuum.DecideAll
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

def lattice (M I R : Z) :=
  (space M I).sep fun J => ∀ i ∈ J, ∀ j ∈ I, relates R j i → j ∈ J

def sameCut (F K J r s : Z) :=
  ∀ x ∈ F, (∃ y ∈ r, ∀ j ∈ J, ∀ a ∈ K, pair j a ∈ x ↔ pair j a ∈ y) ↔
    (∃ y ∈ s, ∀ j ∈ J, ∀ a ∈ K, pair j a ∈ x ↔ pair j a ∈ y)

def testCut (P S X T F K J p : Z) :=
  ∀ x ∈ X, ∀ r ∈ P, ∀ s ∈ P, relates S r p → relates S s p → sameCut F K J r s →
    pair x r ∈ T → NoBit P S T x s → False

def approvals (M I R K X T : Z) :=
  (prod (lattice M I R) (poset M I R K I)).sep fun z =>
    ∃ J ∈ lattice M I R, ∃ p ∈ poset M I R K I, z = pair J p ∧
      testCut (poset M I R K I) (inclusion (poset M I R K I)) X T (space M (prod I K)) K J p

def support (M I R K X T p : Z) :=
  (lattice M I R).sep fun J => pair J p ∈ approvals M I R K X T

theorem same_iff : sameCut (space M (prod I K)) K J r s ↔ cut M I K J r = cut M I K J s := by
  have a (x y : Z) : Matrix.Agree (prod J K) x y ↔
      ∀ j ∈ J, ∀ u ∈ K, pair j u ∈ x ↔ pair j u ∈ y := by
    refine ⟨fun h _ j _ u => h _ (pair_mem_prod.mpr ⟨j,u⟩),?_⟩
    intro h i hi
    obtain ⟨j,hj,u,hu,rfl⟩ := mem_prod.mp hi
    exact h _ hj _ hu
  unfold sameCut
  simp_rw [← a]
  constructor
  · intro h
    ext x
    exact mem_projectBody.trans ((and_congr_right (h x)).trans mem_projectBody.symm)
  intro h x hx
  have l : x ∈ cut M I K J r ↔ x ∈ cut M I K J s := by rw [h]
  exact (mem_projectBody.trans (and_iff_right hx)).symm.trans
    (l.trans (mem_projectBody.trans (and_iff_right hx)))

namespace Arena
variable (d : Arena M I R κ)
include d

theorem lattice_iff : J ∈ lattice M I R ↔ Region M I R J := by
  rw [lattice,mem_sep,in_space]
  exact ⟨fun ⟨⟨u,v⟩,f⟩ => ⟨v,u,fun i l => f _ i _ (d.base.left l) l⟩,
    fun ⟨v,u,f⟩ => ⟨⟨u,v⟩,fun _ i _ _ l => f i l⟩⟩

theorem lattice_mem : lattice M I R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v none, ∀ j ∈ v (some 0), relates (v (some 1)) j i → j ∈ v none) := by
    unfold relates
    firstOrder
  have m := d.base.model
  exact e.sep m (m.power _ d.toBoard.all.1) ![I,R] (by
    intro i; fin_cases i; exact d.toBoard.all.1; exact d.base.order.order)

theorem approved : pair J p ∈ approvals M I R λ₀ X T ↔
    J ∈ lattice M I R ∧ p ∈ P₀ ∧ ConsistentAt P₀ S₀ X T p (cut M I λ₀ J) := by
  have f := d.forcing d.toBoard.all.1
  constructor
  · intro h
    obtain ⟨_,_,k,_,u,e,v⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨k,u,fun x hx r s l j eq =>
      v x hx r (f.left l) s (f.left j) l j (same_iff.mpr eq)⟩
  rintro ⟨k,u,v⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨k,u⟩,_,k,_,u,rfl,fun _ a _ _ _ _ l j eq =>
    v _ a _ _ l j (same_iff.mp eq)⟩

theorem approvals_mem (a : X ∈ M) (h : T ∈ M) : approvals M I R λ₀ X T ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ J ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair J p ∧
        testCut (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5))
          (v (some 6)) J p) := by
    unfold testCut sameCut NoBit relates
    firstOrder
  have b := d.forcing d.toBoard.all.1
  exact e.sep d.base.model (d.base.model.product d.lattice_mem b.order.conditions)
    ![lattice M I R,P₀,S₀,X,T,F₀,λ₀] (by
      intro i; fin_cases i
      · exact d.lattice_mem
      · exact b.order.conditions
      · exact b.order.order
      · exact a
      · exact h
      · exact d.frame.matrices
      · exact d.levels)

theorem support_iff (a : p ∈ P₀) : J ∈ support M I R λ₀ X T p ↔
    Region M I R J ∧ ConsistentAt P₀ S₀ X T p (cut M I λ₀ J) := by
  rw [support,mem_sep,d.approved,d.lattice_iff]
  tauto

theorem support_mem (a : X ∈ M) (h : T ∈ M) (w : p ∈ P₀) : support M I R λ₀ X T p ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  exact e.sep d.base.model d.lattice_mem ![p,approvals M I R λ₀ X T] (by
    intro i; fin_cases i; exact (d.forcing d.toBoard.all.1).point w; exact d.approvals_mem a h)

end Arena

end
end CanonicalContinuum.Coding
