import VerificationMaster.Probe

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

inductive Kind | lt | ge | diff
def Kind.test (r : Kind) (u v : Z) : Prop :=
  match r with
  | .lt => u ∈ v
  | .ge => u ∉ v
  | .diff => u ≠ v
def Rows (r : Kind) (I J P Q F G Y a : Z) :=
  ∃ s ∈ P, ∃ t ∈ Q, Restricts I a s ∧ Restricts J a t ∧
    ∃ u ∈ Y, ∃ v ∈ Y, pair s u ∈ F ∧ pair t v ∈ G ∧ r.test u v

def boardTest (r : Kind) (L : Z) (f g : Probe M Y δ) :=
  (CountableIn M L).sep (Rows r f.support g.support (CountableIn M f.support)
    (CountableIn M g.support) f.graph g.graph Y)

theorem restrict_iff : Sieve.intersect x I A ↔ Restricts I x A := by
  exact ⟨fun h => ⟨fun _ u => ((h _).mp u).symm,fun _ a b => (h _).mpr ⟨a,b⟩⟩,
    fun h _ => ⟨fun u => (h.1 _ u).symm,fun ⟨a,b⟩ => h.2 _ a b⟩⟩

theorem rows_iff {r : Kind} :
    (∃ a b u v, Sieve.intersect x f.support a ∧ Sieve.intersect x g.support b ∧
      Sieve.atGraph f.graph a u ∧ Sieve.atGraph g.graph b v ∧ r.test u v) ↔
    Rows r f.support g.support (CountableIn M f.support) (CountableIn M g.support) f.graph g.graph Y x := by
  constructor
  · rintro ⟨a,b,u,v,c,d,p,q,k⟩
    have l := pair_mem_prod.mp (f.fn.1 (at_iff.mp p))
    have n := pair_mem_prod.mp (g.fn.1 (at_iff.mp q))
    exact ⟨_,l.1,_,n.1,restrict_iff.mp c,restrict_iff.mp d,_,l.2,_,n.2,at_iff.mp p,at_iff.mp q,k⟩
  rintro ⟨a,_,b,_,c,d,u,_,v,_,p,q,k⟩
  exact ⟨a,b,u,v,restrict_iff.mpr c,restrict_iff.mpr d,at_iff.mpr p,at_iff.mpr q,k⟩

theorem rows_code {ι : Type} (r : Kind) (i j p q f g y a : ι) :
    Expressible (fun _ v => Rows r (v i) (v j) (v p) (v q) (v f) (v g) (v y) (v a)) := by
  cases r <;> unfold Rows Restricts Kind.test <;> firstOrder

theorem board_mem (m : ModelsZF M) (r : Kind) (l : L ∈ M) (a : Y ∈ M)
    (hf : f.Visible M) (hg : g.Visible M) : boardTest r L f g ∈ M := by
  apply (rows_code (ι := Option (Fin 7)) r (some 0) (some 1) (some 2) (some 3)
    (some 4) (some 5) (some 6) none).sep m (countable_in m l)
    ![f.support,g.support,CountableIn M f.support,CountableIn M g.support,f.graph,g.graph,Y]
  intro i; fin_cases i
  · exact f.inside
  · exact g.inside
  · exact countable_in m f.inside
  · exact countable_in m g.inside
  · exact hf
  · exact hg
  · exact a

end
end VerificationMaster.GH
