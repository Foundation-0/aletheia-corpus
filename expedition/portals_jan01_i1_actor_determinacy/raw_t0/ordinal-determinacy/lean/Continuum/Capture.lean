import Continuum.LeastExtension
import Foundations.HullRecover
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations

/-- A code for a transitive set needs only pairs of ordinals. -/
theorem by_subsets (a' : ModelsZFC A) (n : ModelsZFC N)
    (ord : ∀ α : UniversalDet.Ord, α.toZFSet ∈ A → α.toZFSet ∈ N)
    (sub : ∀ α : UniversalDet.Ord, α.toZFSet ∈ A → ∀ X ∈ A,
      X ⊆ prod α.toZFSet α.toZFSet → X ∈ N) : A ⊆ N := by
  intro x k'
  obtain ⟨D,h,i',t',_⟩ := Definition.hull a'.1 k' a'.1.trans k'
  have w : D.Nonempty := ⟨x,i'⟩
  obtain ⟨α,l⟩ := Collapse.size_exists a' h w
  obtain ⟨F,u,v,_⟩ := l.bijection a' h w
  have c : Definable Hull.Trace := by intro β v i j; unfold Hull.Trace; firstOrder
  have j' : Hull.code A α.toZFSet D F ∈ A :=
    Tower.relation_mem a'.1 c (v := ![D,F]) (by intro i; fin_cases i; exact h; exact u) l.mem l.mem
  have r' := sub α l.mem _ j' (by unfold Hull.code Tower.relation; exact sep_subset)
  obtain ⟨_,_,f'⟩ := Lift.collapse n (ord _ l.mem) r' (Hull.trace_founded v.1)
  exact n.1.trans _ f'.target (Hull.decoded t' v f' ▸ i')

def incidence (I X F : Z) :=
  (prod I X).sep fun z => ∃ i ∈ I, ∃ x ∈ X, z = pair i x ∧ ∃ y, pair i y ∈ F ∧ x ∈ y

theorem incidence_mem (m : ModelsZF M) (a' : I ∈ M) (b' : X ∈ M) (h : F ∈ M) :
    incidence I X F ∈ M := by
  have e : Expressible (fun M (w : Option (Fin 3) → Z) =>
      ∃ i ∈ w (some 0), ∃ x ∈ w (some 1), w none = pair i x ∧
        ∃ y ∈ M, pair i y ∈ w (some 2) ∧ x ∈ y) := by firstOrder
  have l : incidence I X F = (prod I X).sep (fun z =>
      ∃ i ∈ I, ∃ x ∈ X, z = pair i x ∧ ∃ y ∈ M, pair i y ∈ F ∧ x ∈ y) := by
    ext z
    rw [incidence,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    exact ⟨fun ⟨i,k,x,t,r,y,j,v⟩ => ⟨i,k,x,t,r,y,snd_in m.trans (m.trans _ h j),j,v⟩,
      fun ⟨i,k,x,t,r,y,_,j,v⟩ => ⟨i,k,x,t,r,y,j,v⟩⟩
  rw [l]
  exact e.sep m (m.product a' b') ![I,X,F] (by intro i; fin_cases i; exact a'; exact b'; exact h)

theorem retrieve (n : ModelsZF N) (a' : I ∈ N) (b' : X ∈ N) (v : Approx.Surjects I (space A X) F)
    (u : incidence I X F ∈ N) (k' : Y ∈ A) (s' : Y ⊆ X) : Y ∈ N := by
  obtain ⟨i,h,j'⟩ := v.2 _ (in_space.mpr ⟨s',k'⟩)
  have e : Y = X.sep fun x => pair i x ∈ incidence I X F := by
    ext x
    rw [mem_sep]
    refine ⟨fun l => ⟨s' l,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,s' l⟩,i,h,x,s' l,rfl,Y,j',l⟩⟩,?_⟩
    rintro ⟨_,p⟩
    obtain ⟨_,i',_,x',_,t',y,r',l⟩ := mem_sep.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t'
    exact isFunc_unique v.1 r' j' ▸ l
  have w : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  rw [e]
  exact w.sep n b' ![i,incidence I X F] (by intro j; fin_cases j; exact n.trans _ a' h; exact u)
end
end CanonicalContinuum.Intermediate
