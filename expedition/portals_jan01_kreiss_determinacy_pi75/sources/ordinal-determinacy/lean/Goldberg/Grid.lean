import Goldberg.NumberPairs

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

def draw (D I Q z : Z) := (prod I I).sep fun p =>
  score D (prod I I) (lexEdges I) p ∈ ev Q z

def grid (D I Q : Z) := graphOn (Cantor D) (draw D I Q)

theorem draw_fn (m : ModelsZF D) (i : I ∈ D) (q : Q ∈ D) : Fn D (draw D I Q) := by
  have d := m.product i i
  have y := score_fn m d (lex_old m i)
  unfold draw
  model

theorem lex_unique (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal)
    (u : x ∈ prod I I) (v : y ∈ prod I I)
    (e : score D (prod I I) (lexEdges I) x = score D (prod I I) (lexEdges I) y) : x = y := by
  have r := lex_ordered m i o
  rcases lex_total o u v with h|h|h
  · have z := r.lower u v ((lex_step u v).mpr h)
    rw [e] at z
    exact (mem_irrefl _ z).elim
  · exact h
  have z := r.lower v u ((lex_step v u).mpr h)
  rw [e] at z
  exact (mem_irrefl _ z).elim

theorem grid_cover (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal)
    (q : Cuts.CodesCuts D (area D I) Q) :
    RealCover D (powers D (prod I I)) (grid D I Q) := by
  have t := draw_fn m i q.1
  refine ⟨graph_mem m (cantor_mem m) t,graph_fn (fun _ x =>
    mem_powers.mpr ⟨t.val (mem_powers.mp x).1,sep_subset⟩),?_⟩
  intro B b
  obtain ⟨k,s⟩ := mem_powers.mp b
  have r := lex_ordered m i o
  have j : im B (score D (prod I I) (lexEdges I)) ∈ powers D (area D I) := by
    refine mem_powers.mpr ⟨im_mem m k (score_fn m r.domain r.edges),?_⟩
    intro z a
    obtain ⟨p,u,rfl⟩ := im_iff.mp a
    exact r.value (s u)
  obtain ⟨x,a,e⟩ := im_iff.mp (q.2.2 j)
  apply im_iff.mpr
  refine ⟨x,a,?_⟩
  rw [grid,ev_graph a]
  ext z
  rw [draw,mem_sep,e,im_iff]
  constructor
  · rintro ⟨l,y,u,h⟩
    exact lex_unique m i o (s u) l h ▸ u
  exact fun u => ⟨s u,_,u,rfl⟩

def Displays (D I P G : Z) :=
  RealCover D (powers D (prod I I)) G ∧
  ∀ {A : Z → Prop} {f g h : Z → Z}, Positive D A → ContinuousAt D A f →
    ContinuousAt D A g → ContinuousAt D A h →
    DecideOn D A fun z => pair (ev P (f z)) (ev P (g z)) ∈ ev G (h z)

theorem display (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (p : RankedCover D I P) :
    ∃ G, Displays D I P G := by
  have r := lex_ordered m i o
  obtain ⟨_,_,_,q,b⟩ := decodable m dc ad r.old r.ordinal (box_order m i o p)
  refine ⟨_,grid_cover m i o q,?_⟩
  intro A f g h l u v w
  apply DecideOn.iff (Cross.pull m b l (u.linked m v 0) w)
  intro z j t
  have a := u.2.1 _ j t
  have e := v.2.1 _ j t
  have k := (CodesAD.links m 0 a e).1
  have y := box_typed m p.1 k
  rw [boxes,ev_graph k,grid,ev_graph (w.2.1 _ j t),draw,mem_sep,← box_name m a e]
  exact (and_iff_right y).symm

end
end VerificationMaster.Goldberg
