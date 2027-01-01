import Continuum.Answer
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

def Minor (M V : Z) (κ : UniversalDet.Ord) :=
  ModelsZFC M ∧ ∃ P R G, Base M P R ∧ Generic M P R G ∧ V = extension M G ∧ Short M κ P

theorem Minor.ground (m : Minor M V κ) : Geology.Ground M V := by
  obtain ⟨v,P,R,G,b,g,r,_⟩ := m
  exact ⟨v,P,R,G,b,g,r⟩

def Named (M V J : Z) := ∃ p ∈ J, ∀ x, Enumerates V p x ↔ x ∈ M

theorem shared (v : ModelsZFC V) (l : Omega.Big V κ)
    (a' : A ∈ V) (b' : B ∈ V) (n : B.Nonempty)
    (j' : J ∈ V) (t' : Lists V Λ J) (x' : X ∈ Thin V Λ A B) :
    ∃ H ∈ Thin V Λ A B, X ⊆ H ∧
      ∀ M, Minor M V κ → Named M V J → A ∈ M → B ∈ M → H ∈ M := by
  obtain ⟨H,h,s',w⟩ := common v l a' b' n (Φ := Enumerates) (fun i j => enumerates_code i j) j' t' x'
  refine ⟨H,h,s',?_⟩
  rintro M ⟨m,P,R,G,b,g,rfl,q⟩ ⟨p,u,z⟩ a c
  exact from_ground m b g l q a c n u (fun x _ => z x) h w

theorem two_list (v : ModelsZF V) (l : Ordinal.omega0 ≤ κ) (a' : x ∈ V) (b' : y ∈ V) :
    Lists V Λ {x,y} := by
  have n : natZ 0 ≠ natZ 1 := fun h => Nat.zero_ne_one (natZ_inj.mp h)
  refine ⟨_,v.pair _ (v.ordered (natZ_mem v 0) a') _ (v.ordered (natZ_mem v 1) b'),?_,?_⟩
  · intro t i j p q
    rcases mem_pair.mp p with p|p <;> rcases mem_pair.mp q with q|q
    · exact (pair_inj.mp (p.trans q.symm)).2
    · exact (n ((pair_inj.mp p).1.symm.trans (pair_inj.mp q).1)).elim
    · exact (n ((pair_inj.mp q).1.symm.trans (pair_inj.mp p).1)).elim
    exact (pair_inj.mp (p.trans q.symm)).2
  intro t p
  rcases mem_pair.mp p with rfl|rfl
  · exact ⟨_,sub l (natZ_in_omega 0),mem_pair.mpr (.inl rfl)⟩
  exact ⟨_,sub l (natZ_in_omega 1),mem_pair.mpr (.inr rfl)⟩

theorem two (v : ModelsZFC V) (l : Omega.Big V κ)
    (m : Minor M V κ) (r : Minor N V κ) (a : A ∈ M) (b : B ∈ M)
    (u : A ∈ N) (w : B ∈ N) (n : B.Nonempty) (x' : X ∈ Thin V Λ A B) :
    ∃ H ∈ Thin V Λ A B, X ⊆ H ∧ H ∈ M ∧ H ∈ N := by
  obtain ⟨p,h,f⟩ := present m.ground
  obtain ⟨q,i,e⟩ := present r.ground
  obtain ⟨H,j,s',c⟩ := shared v l (m.ground.sub a) (m.ground.sub b) n
    (v.1.pair _ h _ i) (two_list v.1 l.uncountable.le h i) x'
  exact ⟨H,j,s',c M m ⟨p,mem_pair.mpr (.inl rfl),f⟩ a b,
    c N r ⟨q,mem_pair.mpr (.inr rfl),e⟩ u w⟩
end
end CanonicalContinuum.Width
