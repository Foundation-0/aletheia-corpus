import Goldberg.LexSquare

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

def boxName (D P z : Z) := pair (ev P (arg D z)) (ev P (param D z))
def boxes (D I P : Z) := graphOn (Cantor D) fun z =>
  score D (prod I I) (lexEdges I) (boxName D P z)
def area (D I : Z) := lengthOf D (prod I I) (lexEdges I)

theorem box_typed (m : ModelsZF D) (p : RealCover D I P) (j : z ∈ Cantor D) :
    boxName D P z ∈ prod I I :=
  pair_mem_prod.mpr ⟨value p.2.1 (col_mem m 1 j),value p.2.1 (col_mem m 2 j)⟩

theorem box_name (m : ModelsZF D) (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    boxName D P (CodesAD.link D (natZ 0) x y) = pair (ev P x) (ev P y) := by
  obtain ⟨_,_,s,t⟩ := CodesAD.links m 0 a b
  rw [boxName,arg,param,s,t]

theorem names_cover (m : ModelsZF D) (p : RealCover D I P) (u : z ∈ prod I I) :
    ∃ x ∈ Cantor D, boxName D P x = z := by
  obtain ⟨a,t,b,j,rfl⟩ := mem_prod.mp u
  obtain ⟨x,h,rfl⟩ := im_iff.mp (p.2.2 t)
  obtain ⟨y,g,rfl⟩ := im_iff.mp (p.2.2 j)
  exact ⟨_,(CodesAD.links m 0 h g).1,box_name m h g⟩

theorem box_order (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (p : RankedCover D I P) :
    RankedCover D (area D I) (boxes D I P) := by
  have r := lex_ordered m i o
  have y := score_fn m r.domain r.edges
  have e := p.1.1
  have f := (arg_cont (A₀ := fun _ => True) m).1
  have g := (param_cont (A₀ := fun _ => True) m).1
  have h : boxes D I P ∈ D := by
    apply graph_mem m (cantor_mem m)
    apply y.use (g := fun z : Unit → Z => boxName D P (z ()))
    unfold boxName
    model
  refine ⟨⟨h,graph_fn (fun _ a => r.value (box_typed m p.1 a)),?_⟩,?_⟩
  · intro t l
    obtain ⟨z,u,rfl⟩ := im_iff.mp l
    obtain ⟨x,b,rfl⟩ := names_cover m p.1 u
    exact im_iff.mpr ⟨x,b,ev_graph b⟩
  apply crossed m
  have a := arg_cont (A₀ := fun _ => True) m
  have b := param_cont (A₀ := fun _ => True) m
  have lt := Cross.pull m p.2 (top m) (a.col_k m 1) (b.col_k m 1)
  have eq := rank_eq m p.2 o p.1.2.1 (top m) (a.col_k m 1) (b.col_k m 1)
  have rt := Cross.pull m p.2 (top m) (a.col_k m 2) (b.col_k m 2)
  apply DecideOn.iff (lt.or m (eq.and m rt))
  intro z j t
  have u := a.2.1 _ j t
  have v := b.2.1 _ j t
  have l := box_typed m p.1 u
  have k := box_typed m p.1 v
  rw [boxes,ev_graph u,ev_graph v,r.exact_lt k l,lex_step k l]
  simp only [Later,boxName,arg,param,left_pair,right_pair]

end
end VerificationMaster.Goldberg
