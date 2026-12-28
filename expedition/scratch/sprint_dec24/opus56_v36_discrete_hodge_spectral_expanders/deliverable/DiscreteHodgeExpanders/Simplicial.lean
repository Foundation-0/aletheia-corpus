import DiscreteHodgeExpanders.Hodge

/-!
# Oriented simplicial complexes of dimension two

Vertices are `Fin n`. An edge is stored with its smaller endpoint first and a
triangle `a < b < c` is stored through its edges `ab`, `bc`, `ac`. This is the
standard orientation induced by the vertex order.
-/

namespace DiscreteHodgeExpanders

/-- A finite oriented simplicial complex with `n` vertices, `m` edges, `p` triangles. -/
structure Complex2 (n m p : Nat) where
  src : Fin m → Fin n
  tgt : Fin m → Fin n
  ab : Fin p → Fin m
  bc : Fin p → Fin m
  ac : Fin p → Fin m
  ordered : ∀ e, src e < tgt e
  edge_inj : ∀ e e', src e = src e' → tgt e = tgt e' → e = e'
  face_a : ∀ t, src (ab t) = src (ac t)
  face_b : ∀ t, tgt (ab t) = src (bc t)
  face_c : ∀ t, tgt (bc t) = tgt (ac t)
  face_inj : ∀ t t', ab t = ab t' → bc t = bc t' → t = t'

namespace Complex2
variable {n m p : Nat} (K : Complex2 n m p)

/-- Vertex-edge coboundary matrix. -/
def d0 : Mat m n := fun e v => delta (K.tgt e) v - delta (K.src e) v
/-- Edge-triangle coboundary matrix. -/
def d1 : Mat p m := fun t e => delta (K.ab t) e + delta (K.bc t) e - delta (K.ac t) e

/-- The gradient is the difference of the endpoint values. -/
theorem d0_apply (f : Vec n) (e : Fin m) : mv K.d0 f e = f (K.tgt e) - f (K.src e) := by
  simp only [mv, d0]
  rw [fsum_congr (g := fun v => delta (K.tgt e) v * f v - delta (K.src e) v * f v),
    fsum_sub, fsum_delta, fsum_delta]
  intro v; grind

/-- The curl is the oriented sum around a triangle. -/
theorem d1_apply (w : Vec m) (t : Fin p) :
    mv K.d1 w t = w (K.ab t) + w (K.bc t) - w (K.ac t) := by
  simp only [mv, d1]
  rw [fsum_congr (g := fun e => (delta (K.ab t) e * w e + delta (K.bc t) e * w e)
      - delta (K.ac t) e * w e), fsum_sub, fsum_add, fsum_delta, fsum_delta, fsum_delta]
  intro v; grind

/-- The chain identity `d₁ ∘ d₀ = 0`. -/
theorem d1_d0 (f : Vec n) : mv K.d1 (mv K.d0 f) = 0 := by
  funext t
  rw [d1_apply, d0_apply, d0_apply, d0_apply, K.face_a, K.face_b, K.face_c, vzero_apply]
  grind

/-- The cochain complex of a simplicial complex. -/
def cochain : Cochain n m p := ⟨K.d0, K.d1, K.d1_d0⟩

/-- The adjoint gradient is inflow minus outflow at a vertex. -/
theorem gradT_apply (w : Vec m) (v : Fin n) :
    K.cochain.gradT w v
      = fsum (fun e => delta (K.tgt e) v * w e) - fsum (fun e => delta (K.src e) v * w e) := by
  rw [← fsum_sub]; exact fsum_congr (fun e => by simp only [tr, cochain, d0]; grind)

/-- Total divergence vanishes on every complex. -/
theorem total_gradT (w : Vec m) : fsum (K.cochain.gradT w) = 0 := by
  rw [← ip_one, ← Cochain.grad_adjoint]
  have : K.cochain.grad one = 0 := by
    funext e; exact (K.d0_apply one e).trans (by simp only [one, vzero_apply]; grind)
  rw [this, ip_zero_left]

end Complex2

/-! ## Vector and matrix literals -/

/-- Entry of a list, with default zero. -/
def nth : List Rat → Nat → Rat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => nth l k

/-- Row of a list of lists, empty by default. -/
def row : List (List Rat) → Nat → List Rat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, k + 1 => row l k

/-- Vector literal. -/
def vec {n : Nat} (l : List Rat) : Vec n := fun i => nth l i.val

/-- Matrix literal with integer entries over a common denominator. -/
def mat {m n : Nat} (den : Rat) (l : List (List Rat)) : Mat m n :=
  fun i j => nth (row l i.val) j.val / den

/-- Total lookup in a list of indices. -/
def look {n : Nat} [NeZero n] : List (Fin n) → Nat → Fin n
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => look l k

end DiscreteHodgeExpanders
