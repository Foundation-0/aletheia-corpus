import Continuum.Projection

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}

/-- A nice name is a ground table of positive decisions, evaluated by a hit. -/
def readBits (K G T : Z) := K.sep fun x => ∃ p ∈ G, pair x p ∈ T

theorem read_mem (m : ModelsZF M) (k : K ∈ M) (g : G ∈ M) (h : T ∈ M) :
    readBits K G T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ p ∈ v (some 0), pair (v none) p ∈ v (some 1)) := by firstOrder
  exact c.sep m k ![G,T] (by intro i; fin_cases i; exact g; exact h)

def Down (K R T : Z) :=
  ∀ {x p q}, x ∈ K → relates R q p → pair x p ∈ T → pair x q ∈ T

theorem nice_iff (b : Base M P R) (g : Generic M P R G) (k : K ∈ M) (sub : x ⊆ K) :
    x ∈ extension M G ↔
      ∃ T ∈ (prod K P).powerset ∩ M, Down K R T ∧ x = readBits K G T := by
  constructor
  · intro hx
    obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hx
    obtain ⟨t,ht⟩ := g.nonempty
    have a := reads b g ht hτ k
    refine ⟨_,mem_inter.mpr ⟨mem_powerset.mpr sep_subset,
      table_mem b (b.point (g.cond _ ht)) hτ k⟩,?_,?_⟩
    · exact fun {_ _ _} i h => a.decreasing _ i _ (b.right h) _ (b.left h) h
    · ext z
      rw [readBits,mem_sep]
      exact ⟨fun h => ⟨sub h,(a.truth _ (sub h)).mp h⟩,fun ⟨i,h⟩ => (a.truth _ i).mpr h⟩
  · rintro ⟨T,h,_,rfl⟩
    exact read_mem (b.zf g) (b.ground g k) (b.generic_mem g) (b.ground g (mem_inter.mp h).2)

namespace Exact
variable (e : Exact M P R Q S π)
include e

theorem inside (g : Generic M P R G) : project Q S G π ∈ extension M G := by
  have m := e.source.zf g
  have sub := e.source.ground g
  have a := sub e.target.order.conditions
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 1), pair p q ∈ v (some 2) ∧
        pair q (v none) ∈ v (some 3)) := by firstOrder
  have eq : project Q S G π = Q.sep fun z =>
      ∃ p ∈ G, ∃ q ∈ Q, pair p q ∈ graphOn P π ∧ pair q z ∈ S := by
    ext z
    rw [project,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨p,h,l⟩
      have hp := g.cond _ h
      exact ⟨p,h,_,e.maps _ hp,pair_graphOn.mpr ⟨hp,rfl⟩,l⟩
    · rintro ⟨p,h,q,_,i,l⟩
      exact ⟨p,h,(pair_graphOn.mp i).2 ▸ l⟩
  rw [eq]
  exact c.sep m a ![G,Q,graphOn P π,S] (by
    intro i; fin_cases i
    · exact e.source.generic_mem g
    · exact a
    · exact sub e.graph
    · exact sub e.target.order.order)

theorem intermediate (g : Generic M P R G) (ac : ChoiceIn M) :
    ModelsZFC (extension M (project Q S G π)) ∧
    M ⊆ extension M (project Q S G π) ∧ extension M (project Q S G π) ⊆ extension M G ∧
    ∀ W, ModelsZF W → M ⊆ W → project Q S G π ∈ W → extension M (project Q S G π) ⊆ W :=
  ⟨e.target.zfc (e.generic g) ac,e.target.ground (e.generic g),
   evaluations_subset (eval_extension _ _) (e.source.zf g) (e.source.ground g) (e.inside g),
   fun _ => evaluations_subset (eval_extension _ _)⟩

/-- Pull back a projected table to the full order. -/
def pullBits (P K T : Z) (π : Z → Z) :=
  (prod K P).sep fun z => ∃ x ∈ K, ∃ p ∈ P, z = pair x p ∧ pair x (π p) ∈ T

omit e in
theorem pull_iff : pair x p ∈ pullBits P K T π ↔ x ∈ K ∧ p ∈ P ∧ pair x (π p) ∈ T := by
  rw [pullBits,mem_sep]
  constructor
  · rintro ⟨_,y,hy,q,hq,k,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact ⟨hy,hq,h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨pair_mem_prod.mpr ⟨i,j⟩,_,i,_,j,rfl,h⟩

theorem pull_mem (k : K ∈ M) (h : T ∈ M) : pullBits P K T π ∈ M := by
  have b := e.source
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ x ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair x p ∧
        ∃ q ∈ v (some 2), pair p q ∈ v (some 3) ∧ pair x q ∈ v (some 4)) := by firstOrder
  have eq : pullBits P K T π = (prod K P).sep fun z =>
      ∃ x ∈ K, ∃ p ∈ P, z = pair x p ∧
        ∃ q ∈ Q, pair p q ∈ graphOn P π ∧ pair x q ∈ T := by
    ext z
    rw [pullBits,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨x,i,p,j,rfl,l⟩
      exact ⟨x,i,p,j,rfl,_,e.maps _ j,pair_graphOn.mpr ⟨j,rfl⟩,l⟩
    · rintro ⟨x,i,p,j,rfl,q,_,u,v⟩
      exact ⟨x,i,p,j,rfl,(pair_graphOn.mp u).2 ▸ v⟩
  rw [eq]
  exact c.sep b.model (b.model.product k b.order.conditions) ![K,P,Q,graphOn P π,T]
    (by intro i; fin_cases i; exact k; exact b.order.conditions; exact e.target.order.conditions;
        exact e.graph; exact h)

theorem pull_down (d : Down K S T) : Down K R (pullBits P K T π) := by
  intro x p q hx le h
  exact pull_iff.mpr ⟨hx,e.source.left le,d hx (e.mono le) (pull_iff.mp h).2.2⟩

theorem pull_read (d : Down K S T) (g : Generic M P R G) :
    readBits K G (pullBits P K T π) = readBits K (project Q S G π) T := by
  ext x
  rw [readBits,readBits,mem_sep,mem_sep]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨p,h,i⟩
    exact ⟨_,e.image g h,(pull_iff.mp i).2.2⟩
  · rintro ⟨q,h,i⟩
    obtain ⟨_,p,hp,l⟩ := mem_sep.mp h
    exact ⟨_,hp,pull_iff.mpr ⟨hx,g.cond _ hp,d hx l i⟩⟩
end Exact

end
end CanonicalContinuum
