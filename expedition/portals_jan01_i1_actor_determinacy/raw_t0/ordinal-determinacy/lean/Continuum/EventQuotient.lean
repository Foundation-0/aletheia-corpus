import Continuum.QuotientForcing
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


def kernel (P R U p : Z) := opp P R (⋃₀ (away U R p))
def Smallest (Q p A : Z) := p ∈ A ∧ ∀ B ∈ Q, p ∈ B → ∀ q ∈ A, q ∈ B

namespace Algebra
variable (d : Algebra M P R K T U)
include d

theorem min_sub (i' : A ∈ Q₀) (v : p ∈ A) : kernel P R U p ⊆ A := by
  obtain ⟨_,B,b',rfl⟩ := d.neg_iff.mp i'
  have k' : B ∈ away U R p := mem_sep.mpr ⟨b',(mem_sep.mp v).2⟩
  intro q j'
  unfold kernel opp at j'
  have r' := mem_sep.mp j'
  refine mem_sep.mpr ⟨r'.1,?_⟩
  rintro ⟨r,t',l⟩
  exact r'.2 ⟨r,mem_sUnion.mpr ⟨B,k',t'⟩,l⟩

theorem smallest (i' : p ∈ P) (v : A ∈ Q₀) :
    Smallest Q₀ p A ↔ A = kernel P R U p := by
  have l := d.avoid i'
  constructor
  · rintro ⟨a',h⟩
    exact ZFSet.ext fun _ => ⟨h _ l.1 l.2 _,fun j' => d.min_sub v a' j'⟩
  rintro rfl
  exact ⟨l.2,fun _ h k _ j' => d.min_sub h k j'⟩

theorem kernel_graph : graphOn P (kernel P R U) ∈ M := by
  have eq : graphOn P (kernel P R U) = (prod P Q₀).sep fun z =>
      ∃ p ∈ P, ∃ A ∈ Q₀, z = pair p A ∧ Smallest Q₀ p A := by
    ext z
    constructor
    · intro h
      obtain ⟨p,i',rfl⟩ := mem_graphOn.mp h
      have k' : kernel P R U p ∈ Q₀ := (d.avoid i').1
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i',k'⟩,p,i',_,k',rfl,(d.smallest i' k').mpr rfl⟩
    intro h
    obtain ⟨_,p,i',A,k',rfl,t'⟩ := mem_sep.mp h
    exact pair_graphOn.mpr ⟨i',(d.smallest i' k').mp t'⟩
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), ∃ A ∈ v (some 1), v none = pair p A ∧
      Smallest (v (some 1)) p A) := by unfold Smallest; firstOrder
  rw [eq]
  have u := d.base.order.conditions
  have v := d.neg_base.order.conditions
  exact e.sep d.base.model (d.base.model.product u v) ![P,Q₀] (by intro n; fin_cases n; exact u; exact v)

theorem quotient (g : Generic M P R G) :
    QuotientData M P R G Q₀ R₀ H₀ (kernel P R U) := by
  refine ⟨d.base,d.neg_base,g,d.generic g,
    hits_mem (d.base.zf g) (d.base.ground g d.neg_base.order.conditions) (d.base.generic_mem g),
    d.kernel_graph,?_,?_⟩
  · intro p i'
    have l := d.avoid (g.cond _ i')
    exact hit_iff.mpr ⟨l.1,p,i',l.2⟩
  intro p _ A w
  obtain ⟨i',_,v⟩ := below_iff.mp w
  obtain ⟨q,k',u⟩ := d.find_below i' v
  exact ⟨q,u,below_iff.mpr ⟨(d.avoid (d.base.left u)).1,i',d.min_sub i' k'⟩⟩
end Algebra

theorem GeneratedModel.is_ground (w : GeneratedModel M V x W) (h : Ground M V)
    (k' : K ∈ M) (l : x ⊆ K) : Ground W V := by
  obtain ⟨m,P,R,G,o,g,rfl⟩ := h
  obtain ⟨T,a',d,rfl⟩ := (nice_iff o g k' l).mp (w.sub w.member)
  obtain ⟨U,j'⟩ := exists_algebra o k' (mem_inter.mp a').2 d
  rw [w.unique (j'.least m g)]
  exact (j'.quotient g).ground m
end
end CanonicalContinuum.Intermediate
