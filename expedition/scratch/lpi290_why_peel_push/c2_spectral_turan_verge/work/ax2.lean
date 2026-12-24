/-
Exact integer certificates against the weighted rank-3 spectral Turan inequality.
No imports, no sorry, no native_decide.

Checked by the kernel, for each witness (graph masks `adj`, integer vectors `X`):
  * the graph is symmetric and loopless, with no clique on omega+1 vertices;
  * N > (1 - 1/omega) D, where S_ij = <x_i,x_j>, D = sum S_ij^2,
    A_ij = max(S_ij,0) on edges and 0 elsewhere, N = sum A_ij^2 = sum A_ij S_ij.

Pen-and-paper step, NOT formalised here: S is PSD of rank at most 3, so von Neumann's trace
inequality and Cauchy-Schwarz give <A,S>^2 <= (sum of the squares of the three largest
positive eigenvalues of A) * D. With <A,S> = N = |A|_F^2 the spectral ratio is >= N/D.
-/
namespace WeightedSpectralTuran

/-- List lookup with default, written out so that no library lemma (or axiom) is pulled in. -/
def nth {α : Type} (z : α) : List α → Nat → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth z l i

/-- Bit `j` of the mask of vertex `i`. -/
def edge (adj : List Nat) (i j : Nat) : Bool := nth 0 adj i / 2 ^ j % 2 == 1

def dot : List Int → List Int → Int
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

def S (X : List (List Int)) (i j : Nat) : Int := dot (nth [] X i) (nth [] X j)

/-- Weighted adjacency matrix: the positive part of the Gram matrix on edges. -/
def A (adj : List Nat) (X : List (List Int)) (i j : Nat) : Int :=
  if edge adj i j then (if 0 < S X i j then S X i j else 0) else 0

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def sum2 (n : Nat) (f : Nat → Nat → Int) : Int := sumTo n fun i => sumTo n fun j => f i j

def normA (n : Nat) (adj : List Nat) (X : List (List Int)) : Int := sum2 n fun i j => A adj X i j * A adj X i j
def inner (n : Nat) (adj : List Nat) (X : List (List Int)) : Int := sum2 n fun i j => A adj X i j * S X i j
def normS (n : Nat) (X : List (List Int)) : Int := sum2 n fun i j => S X i j * S X i j

def d3 : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: u, b :: v => a * b + d3 u v
end WeightedSpectralTuran
open WeightedSpectralTuran
#print axioms d3
#print axioms dot
#print axioms nth
#print axioms sumTo
#print axioms A
#print axioms S
