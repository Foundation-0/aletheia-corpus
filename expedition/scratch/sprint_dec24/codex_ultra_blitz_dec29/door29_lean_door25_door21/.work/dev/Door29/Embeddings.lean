import Door29.Lattice

namespace Door21.Roots
open Frame

/-- Doubled Euclidean vectors, hence the factor four in the Gram matrix.
C gives the rows of the evaluating frame in simple-coroot coordinates. -/
abbrev Represents (n : Nat) (A S Y F C : Rows) : Prop :=
  (∀ M ∈ [A,S,Y,F,C], M.length = n) ∧
  (∀ M ∈ [A,F,C], ∀ v ∈ M, v.length = n) ∧
  (∀ M ∈ [S,Y], ∀ v ∈ M, v.length = 8) ∧
  (∀ i : Fin n, ∀ j : Fin 8,
    combine (fun k : Fin n => fun l : Fin 8 => (S[k.val]?.getD [])[l.val]?.getD 0)
      (rows n C i) j = (Y[i.val]?.getD [])[j.val]?.getD 0) ∧
  (∀ i j : Fin n,
    (List.zipWith Int.mul (S[i.val]?.getD []) (S[j.val]?.getD [])).sum =
      4 * rows n A i j ∧
    (List.zipWith Int.mul (Y[i.val]?.getD []) (S[j.val]?.getD [])).sum =
      4 * rows n F i j ∧
    combine (rows n A) (rows n C i) j = rows n F i j)


def simplesE6 : Rows := [
    [0, 2, -2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, -2, 0, 0],
    [0, 0, 2, -2, 0, 0, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0],
    [1, -1, -1, -1, 1, 1, -1, 1],
    [0, 0, 0, 0, 0, 0, 2, -2]]
def axesE6 : Rows := [
    [2, 0, 0, 0, 0, -2, 0, 0],
    [0, 2, 0, 0, 0, -2, 0, 0],
    [0, 0, 2, 0, 0, -2, 0, 0],
    [0, 0, 0, 2, 0, -2, 0, 0],
    [0, 0, 0, 0, 2, -2, 0, 0],
    [1, 1, 1, 1, 1, -5, 1, -1]]
def pairingsE6 : Rows := [
    [0, 1, 0, 0, 0, 0],
    [1, 1, 0, 0, -1, 0],
    [-1, 1, 1, 0, -1, 0],
    [0, 1, -1, 1, -1, 0],
    [0, 2, 0, -1, 0, 0],
    [0, 3, 0, 0, -2, 1]]
def preimageE6 : Rows := [
    [1, 2, 2, 3, 2, 1],
    [1, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 0, 0],
    [0, 1, 0, 1, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [1, 3, 2, 3, 1, 1]]

theorem embeddingE6 :
    Represents 6 cartanE6 simplesE6 axesE6 pairingsE6 preimageE6 := by
  decide +kernel

def simplesE7 : Rows := [
    [0, 0, 0, 0, 0, 0, 2, -2],
    [1, -1, -1, -1, -1, 1, 1, 1],
    [0, 0, 0, 0, 0, 2, -2, 0],
    [0, 0, 0, 0, 2, -2, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0],
    [0, 0, 2, -2, 0, 0, 0, 0],
    [0, 2, -2, 0, 0, 0, 0, 0]]
def axesE7 : Rows := [
    [1, -1, -1, -1, -1, -1, -1, 5],
    [-1, 1, -1, -1, -1, -1, -1, 5],
    [-1, -1, 1, -1, -1, -1, -1, 5],
    [-1, -1, -1, 1, -1, -1, -1, 5],
    [-1, -1, -1, -1, 1, -1, -1, 5],
    [-1, -1, -1, -1, -1, 1, -1, 5],
    [-1, -1, -1, -1, -1, -1, 1, 5]]
def pairingsE7 : Rows := [
    [-3, 2, 0, 0, 0, 0, 0],
    [-3, 1, 0, 0, 0, 0, 1],
    [-3, 1, 0, 0, 0, 1, -1],
    [-3, 1, 0, 0, 1, -1, 0],
    [-3, 1, 0, 1, -1, 0, 0],
    [-3, 2, 1, -1, 0, 0, 0],
    [-2, 2, -1, 0, 0, 0, 0]]
def preimageE7 : Rows := [
    [-2, 1, -1, 0, 0, 0, 0],
    [-3, -1, -3, -3, -2, -1, 0],
    [-3, -1, -3, -3, -2, -1, -1],
    [-3, -1, -3, -3, -2, -2, -1],
    [-3, -1, -3, -3, -3, -2, -1],
    [-3, -1, -3, -4, -3, -2, -1],
    [-3, -1, -4, -4, -3, -2, -1]]

theorem embeddingE7 :
    Represents 7 cartanE7 simplesE7 axesE7 pairingsE7 preimageE7 := by
  decide +kernel

def simplesE8 : Rows := [
    [1, -1, -1, -1, -1, -1, -1, -1],
    [0, 0, 0, 0, 0, 0, 2, -2],
    [0, 0, 0, 0, 0, 0, 2, 2],
    [0, 0, 0, 0, 0, 2, -2, 0],
    [0, 0, 0, 0, 2, -2, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0],
    [0, 0, 2, -2, 0, 0, 0, 0],
    [0, 2, -2, 0, 0, 0, 0, 0]]
def axesE8 : Rows := [
    [4, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 4]]
def pairingsE8 : Rows := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0, 2],
    [-1, 0, 0, 0, 0, 0, 2, -2],
    [-1, 0, 0, 0, 0, 2, -2, 0],
    [-1, 0, 0, 0, 2, -2, 0, 0],
    [-1, 0, 0, 2, -2, 0, 0, 0],
    [-1, 2, 2, -2, 0, 0, 0, 0],
    [-1, -2, 2, 0, 0, 0, 0, 0]]
def preimageE8 : Rows := [
    [4, 5, 7, 10, 8, 6, 4, 2],
    [0, 1, 1, 2, 2, 2, 2, 2],
    [0, 1, 1, 2, 2, 2, 2, 0],
    [0, 1, 1, 2, 2, 2, 0, 0],
    [0, 1, 1, 2, 2, 0, 0, 0],
    [0, 1, 1, 2, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0]]

theorem embeddingE8 :
    Represents 8 cartanE8 simplesE8 axesE8 pairingsE8 preimageE8 := by
  decide +kernel

end Door21.Roots
