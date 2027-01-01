import Literature.Reach
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD


def terminals (D P e : Z) := if col D (natZ 0) e = natZ 0 then
  ({ev P (col D (natZ 2) e)} : Z) else ∅

def edges (D P e : Z) :=
  let n := col D (natZ 0) e
  let s := col D (natZ 1) e
  let u := col D (natZ 2) e
  (Cantor D).sep fun y =>
    (n = natZ 0 ∧ y = s) ∨
    (n = natZ 1 ∧ ∃ x ∈ responses D .first s, side .first x = y) ∨
    (∃ v ∈ Cantor D, ((n = natZ 2 ∧ ev P v ∈ ev P u) ∨ n = natZ 3) ∧
      ∃ x ∈ responses D .second s, side .first x = link D (natZ 2) s v ∧ side .second x = y)

theorem terminals_fn (m : ModelsZF D) (hp : P ∈ D) : Fn D (terminals D P) := by
  have e := m.empty
  have a := natZ_mem m 0
  have c0 := col_fn m a
  have c2 := col_fn m (natZ_mem m 2)
  unfold terminals
  generalize col D (natZ 0) = g at c0 ⊢
  generalize col D (natZ 2) = h at c2 ⊢
  uniform

theorem next_fn (m : ModelsZF D) (hp : P ∈ D) : Fn D (edges D P) := by
  have c := cantor_mem m
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have l := natZ_mem m 2
  have t := natZ_mem m 3
  have c0 := col_fn m a
  have c1 := col_fn m b
  have c2 := col_fn m l
  have s := side_fn m .first
  have u := side_fn m .second
  have r := responses_fn m .first
  have q := responses_fn m .second
  let g := fun z => triple D (natZ 2) (left z) (right z)
  have j : Fn D g := triple_fn m l
  have eq : link D (natZ 2) = fun x y => g (pair x y) := rfl
  unfold edges
  rw [eq]
  generalize col D (natZ 0) = g0 at c0 ⊢
  generalize col D (natZ 1) = g1 at c1 ⊢
  generalize col D (natZ 2) = g2 at c2 ⊢
  generalize responses D Seat.first = r1 at r ⊢
  generalize responses D Seat.second = r2 at q ⊢
  generalize side Seat.first = s1 at s ⊢
  generalize side Seat.second = s2 at u ⊢
  dsimp only
  model

def read (D I P : Z) := decode D I (graphOn (Cantor D) (terminals D P))
  (graphOn (Cantor D) (edges D P))

theorem read_fn (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) : Fn D (read D I P) :=
  decode_fn m o (graph_mem m (cantor_mem m) (terminals_fn m hp))
    (graph_mem m (cantor_mem m) (next_fn m hp))

theorem read_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I) (h : x ∈ Cantor D) :
    i ∈ read D I P x ↔ i ∈ terminals D P x ∨ ∃ y ∈ edges D P x, i ∈ read D I P y := by
  unfold read
  rw [decode_iff m o (graph_mem m (cantor_mem m) (terminals_fn m hp))
    (graph_mem m (cantor_mem m) (next_fn m hp)) hi h,ev_graph h,ev_graph h]


end CodesAD

end
end UniversalDet.Literature
