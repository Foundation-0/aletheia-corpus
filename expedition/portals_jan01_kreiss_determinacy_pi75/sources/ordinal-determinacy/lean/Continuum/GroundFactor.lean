import Continuum.Capture
import Continuum.Anchor
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

/-- Downward factorization through every intermediate transitive ZFC model,
with no external countability requirement. -/
theorem factor (h : Ground M V) (a' : ModelsZFC A) (u : M ⊆ A) (s' : A ⊆ V) :
    Ground M A := by
  obtain ⟨m,P,R,G,b',g,rfl⟩ := h
  let X := space M P
  have l : X ∈ M := m.1.power _ b'.order.conditions
  have v := a'.1.power _ (u l)
  have ne : (space A X).Nonempty := ⟨_,empty_space a'.1 _⟩
  obtain ⟨δ,d⟩ := Collapse.size_exists a' v ne
  obtain ⟨F,k',p',_⟩ := d.bijection a' v ne
  have t' := incidence_mem a'.1 d.mem (u l) k'
  have i' := Successor.old_ordinal b' (s' d.mem)
  obtain ⟨_,_,H,o,j',_,w⟩ := least_extension m b' g (m.1.product i' l) (s' t')
    (by unfold incidence; exact sep_subset)
  have n := w.ground.zfc
  have y' := w.ground.sub
  have ord (α : UniversalDet.Ord) (q' : α.toZFSet ∈ A) : α.toZFSet ∈ M :=
    Successor.old_ordinal b' (s' q')
  have all (K) (e : K ∈ M) (x) (z' : x ∈ A) (r' : x ⊆ K) : x ∈ extension M H := by
    obtain ⟨_,_,J,b₁,g₁,r₁,w₁⟩ := least_extension m b' g e (s' z') r'
    have v₁ := w₁.least _ a'.1 u z' (b₁.generic_mem g₁)
    have k₁ := retrieve n.1 (y' i') (y' l) p' w.member v₁ r₁
    exact evaluations_subset (eval_extension M J) n.1 y' k₁ w₁.member
  have sub := by_subsets a' n (fun _ r => y' (ord _ r)) (fun α i =>
    all _ (m.1.product (ord α i) (ord α i)))
  exact ⟨m,_,_,H,o,j',ZFSet.ext fun _ => ⟨fun h => sub h,fun h => w.least _ a'.1 u t' h⟩⟩

theorem downward (V : Z) : Downward V :=
  fun _ _ h a' l => factor h a'.1 l a'.sub

theorem projection_ground {π : Z → Z} (e : Exact M P R Q S π) (g : Generic M P R G) (m : ModelsZFC M)
    {N : Z} (l : ModelsZFC N) (s' : M ⊆ N) (u : N ⊆ extension M (project Q S G π)) :
    Ground M N :=
  factor ⟨m,Q,S,_,e.target,e.generic g,rfl⟩ l s' u
end
end CanonicalContinuum.Intermediate
