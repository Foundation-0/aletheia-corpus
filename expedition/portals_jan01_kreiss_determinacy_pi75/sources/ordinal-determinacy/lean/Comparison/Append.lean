import Comparison.Drive

/-! Append a fresh coordinate. Intersect the full set of extensions
with a given admissibility graph. This admits all possible witnesses. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

variable {m₀ : ℕ}

def appendAt (n t x : Z) := insert (pair n x) t

theorem appended (h : IsFunc (natZ m₀) Y t) (hx : x ∈ Y) :
    IsFunc (natZ (m₀+1)) Y (appendAt (natZ m₀) t x) ∧ Prolong t (appendAt (natZ m₀) t x) := by
  have miss {b : Z} (e : pair (natZ m₀) b ∈ t) := mem_irrefl _ (pair_mem_prod.mp (h.1 e)).1
  have fresh : pair (natZ m₀) x ∈ appendAt (natZ m₀) t x := mem_insert _ _
  refine ⟨⟨?_,?_⟩,⟨fun _ e => mem_insert_of_mem _ e,fun e => miss (e.symm ▸ fresh)⟩⟩
  · intro z hz
    rcases mem_insert_iff.mp hz with rfl|e
    · exact pair_mem_prod.mpr ⟨natZ_lt.mpr (Nat.lt_succ_self _),hx⟩
    · obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h.1 e)
      exact pair_mem_prod.mpr ⟨by rw [natZ_step]; exact mem_insert_of_mem _ hi,hy⟩
  · intro i hi
    rw [natZ_step,mem_insert_iff] at hi
    rcases hi with rfl|hi
    · exact ⟨_,fresh,fun _ e => (pair_inj.mp ((mem_insert_iff.mp e).resolve_right miss)).2⟩
    · obtain ⟨v,a,b⟩ := h.2 _ hi
      refine ⟨v,mem_insert_of_mem _ a,?_⟩
      intro y e
      rcases mem_insert_iff.mp e with e|e
      · exact (mem_irrefl _ ((pair_inj.mp e).1 ▸ hi)).elim
      · exact b y e

theorem as_position (m : ModelsZF D) (hy : Y ∈ D) (h : IsFunc (natZ m₀) Y t) :
    t ∈ Positions D Y := by
  obtain ⟨l,_,rfl⟩ := posZ_onto h
  exact position m hy _

def links (D I Y U : Z) := growLinks I (Positions D Y) (moves D I Y U)

theorem links_mem (c : Arena D I Y U) : links D I Y U ∈ D :=
  (link_mem c.zf (moves_mem c) c.index (positions_in c.zf c.domain)).2

theorem links_iff : pair R S ∈ links D I Y U ↔
    (R ∈ moves D I Y U ∧ S ∈ moves D I Y U) ∧ Grow I (Positions D Y) R S := by
  rw [links,growLinks,pair_filterPairs,pair_mem_prod]

def nextSet (I P Y k R L : Z) := filterPairs (prod I P) fun i t =>
  pair i t ∈ L ∧ IsFunc k Y t ∧ ∃ s ∈ P, pair i s ∈ R ∧ Prolong s t

theorem next_mem (c : Arena D I Y U) (hk : k ∈ D) (hr : R ∈ D) (hl : L ∈ D) :
    nextSet I (Positions D Y) Y k R L ∈ D := by
  have a : Definable (α := Fin 5) (fun _ v i t =>
      pair i t ∈ v 4 ∧ IsFunc (v 2) (v 1) t ∧ ∃ s ∈ v 0, pair i s ∈ v 3 ∧ Prolong s t) := by
    intro β g x y; unfold Prolong Sub; firstOrder
  have h := positions_in c.zf c.domain
  have v : InModel D ![Positions D Y,Y,k,R,L] := by
    intro i; fin_cases i; exact h; exact c.domain; exact hk; exact hr; exact hl
  exact internal_pairs c.zf (c.zf.product c.index h) (@a) v

theorem extend_all (c : Arena D I Y U) (hr : R ∈ moves D I Y U)
    (ar : Arity I Y (Positions D Y) (natZ m₀) R) (hl : L ∈ D) (ha : A ∈ U)
    (ok : ∀ i ∈ A, ∃ s ∈ Positions D Y, pair i s ∈ R ∧
      ∃ x ∈ Y, pair i (appendAt (natZ m₀) s x) ∈ L) :
    ∃ S, pair R S ∈ links D I Y U ∧ S ⊆ L ∧
      Arity I Y (Positions D Y) (natZ (m₀+1)) S := by
  let P := Positions D Y
  let S := nextSet I P Y (natZ (m₀+1)) R L
  have h : Arity I Y P (natZ (m₀+1)) S := by
    intro z hz
    unfold S nextSet filterPairs at hz
    obtain ⟨k,i,t,rfl,_,fn,_⟩ := mem_sep.mp hz
    exact ⟨_,(pair_mem_prod.mp k).1,_,(pair_mem_prod.mp k).2,rfl,fn⟩
  have e : S ∈ moves D I Y U := by
    apply form c (next_mem c (natZ_mem c.zf _) (data hr).1 hl) (natZ_in_omega (m₀+1)) h ha
    intro i hi
    obtain ⟨s,hs,t,x,hx,b⟩ := ok _ hi
    obtain ⟨fn,p⟩ := appended (ar.fn t) hx
    have f := as_position c.zf c.domain fn
    exact ⟨_,f,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(c.measure.parts ha).2 hi,f⟩,
      b,fn,_,hs,t,p⟩⟩
  refine ⟨S,links_iff.mpr ⟨⟨hr,e⟩,?_⟩,?_,h⟩
  · intro i _ t _ a
    unfold S nextSet at a
    exact (pair_filterPairs.mp a).2.2.2
  · intro z hz
    unfold S nextSet filterPairs at hz
    obtain ⟨_,_,_,rfl,k,_⟩ := mem_sep.mp hz
    exact k

theorem advance (c : Arena D I Y U) (hr : R ∈ moves D I Y U) :
    ∃ S, pair R S ∈ links D I Y U := by
  obtain ⟨k,hk,a⟩ := arity hr
  obtain ⟨n,rfl⟩ := omegaZ_cases hk
  obtain ⟨x,hx⟩ := c.letters
  have h := c.zf.product c.index (positions_in c.zf c.domain)
  obtain ⟨_,e,_⟩ := extend_all c hr a h (mass c hr) (by
    intro i hi
    obtain ⟨k,t,ht,b⟩ := mem_sep.mp hi
    exact ⟨_,ht,b,_,hx,pair_mem_prod.mpr ⟨k,as_position c.zf c.domain ((appended (a.fn b) hx).1)⟩⟩)
  exact ⟨_,e⟩

end Tuples

end
end UniversalDet.TA
