import DiscreteHodgeExpanders.Simplicial

/-!
# Betti numbers and exact decompositions of small complexes

Every kernel dimension below comes from three matrix identities that the kernel
of Lean evaluates. By `hasDim_unique` no other value is possible.
-/

namespace DiscreteHodgeExpanders

/-- Betti number in degree 0, as the dimension of harmonic 0-cochains. -/
def Betti0 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun f => mv K.cochain.L0 f = 0) k
/-- Betti number in degree 1, as the dimension of harmonic 1-cochains. -/
def Betti1 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun w => mv K.cochain.L1 w = 0) k
/-- Betti number in degree 2, as the dimension of harmonic 2-cochains. -/
def Betti2 {n m p : Nat} (K : Complex2 n m p) (k : Nat) : Prop :=
  HasDim (fun g => mv K.cochain.L2 g = 0) k

/-- An explicit Hodge-Helmholtz decomposition together with its three energies. -/
def Splits {n m p : Nat} (K : Complex2 n m p) (w : Vec m) (f : Vec n) (g : Vec p) (h : Vec m)
    (a b c : Rat) : Prop :=
  mv K.cochain.L1 h = 0 ∧ w = K.cochain.grad f + K.cochain.curlT g + h ∧
    ip (K.cochain.grad f) (K.cochain.grad f) = a ∧
    ip (K.cochain.curlT g) (K.cochain.curlT g) = b ∧ ip h h = c

theorem Splits.energy {n m p : Nat} {K : Complex2 n m p} {w : Vec m} {f : Vec n} {g : Vec p}
    {h : Vec m} {a b c : Rat} (s : Splits K w f g h a b c) : ip w w = a + b + c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := s
  rw [h2, K.cochain.hodge_pythagoras f g h1, h3, h4, h5]

/-- A filled triangle. -/
def filledTriangle : Complex2 3 3 1 where
  src e := look [0, 1, 0] e.val
  tgt e := look [1, 2, 2] e.val
  ab t := look [0] t.val
  bc t := look [1] t.val
  ac t := look [2] t.val
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem filledTriangle_betti0 : Betti0 filledTriangle 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1]]))
    (C := (mat 3 [[1, 1, 1]]))
    (K := (mat 9 [[5, 2, 2], [2, 5, 2], [2, 2, 5]]))
    (by decide +kernel)

theorem filledTriangle_betti1 : Betti1 filledTriangle 0 :=
  KernelCert.hasDim (B := (mat 1 [[], [], []]))
    (C := (mat 1 []))
    (K := (mat 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]))
    (by decide +kernel)

theorem filledTriangle_betti2 : Betti2 filledTriangle 0 :=
  KernelCert.hasDim (B := (mat 1 [[]]))
    (C := (mat 1 []))
    (K := (mat 3 [[1]]))
    (by decide +kernel)

theorem filledTriangle_split : Splits filledTriangle (vec [6, 0, 0]) (vec [0, 4, 2]) (vec [2])
    (vec [0, 0, 0]) (24) (12) (0) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The 4-cycle without faces. -/
def hollowSquare : Complex2 4 4 0 where
  src e := look [0, 1, 2, 0] e.val
  tgt e := look [1, 2, 3, 3] e.val
  ab t := t.elim0
  bc t := t.elim0
  ac t := t.elim0
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem hollowSquare_betti0 : Betti0 hollowSquare 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1], [1]]))
    (C := (mat 4 [[1, 1, 1, 1]]))
    (K := (mat 16 [[9, 3, 1, 3], [3, 9, 3, 1], [1, 3, 9, 3], [3, 1, 3, 9]]))
    (by decide +kernel)

theorem hollowSquare_betti1 : Betti1 hollowSquare 1 :=
  KernelCert.hasDim (B := (mat 1 [[-1], [-1], [-1], [1]]))
    (C := (mat 4 [[-1, -1, -1, 1]]))
    (K := (mat 16 [[9, 3, 1, -3], [3, 9, 3, -1], [1, 3, 9, -3], [-3, -1, -3, 9]]))
    (by decide +kernel)

theorem hollowSquare_betti2 : Betti2 hollowSquare 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => funext (fun i => i.elim0),
    fun _ _ => ⟨0, funext (fun i => i.elim0)⟩⟩

theorem hollowSquare_split : Splits hollowSquare (vec [4, 0, 0, 0]) (vec [0, 3, 2, 1]) (vec [])
    (vec [1, 1, 1, -1]) (12) (0) (4) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The 5-cycle without faces. -/
def hollowPentagon : Complex2 5 5 0 where
  src e := look [0, 1, 2, 3, 0] e.val
  tgt e := look [1, 2, 3, 4, 4] e.val
  ab t := t.elim0
  bc t := t.elim0
  ac t := t.elim0
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem hollowPentagon_betti0 : Betti0 hollowPentagon 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1], [1], [1]]))
    (C := (mat 5 [[1, 1, 1, 1, 1]]))
    (K := (mat 5 [[3, 1, 0, 0, 1], [1, 3, 1, 0, 0], [0, 1, 3, 1, 0], [0, 0, 1, 3, 1], [1, 0, 0, 1, 3]]))
    (by decide +kernel)

theorem hollowPentagon_betti1 : Betti1 hollowPentagon 1 :=
  KernelCert.hasDim (B := (mat 1 [[-1], [-1], [-1], [-1], [1]]))
    (C := (mat 5 [[-1, -1, -1, -1, 1]]))
    (K := (mat 5 [[3, 1, 0, 0, -1], [1, 3, 1, 0, 0], [0, 1, 3, 1, 0], [0, 0, 1, 3, -1], [-1, 0, 0, -1, 3]]))
    (by decide +kernel)

theorem hollowPentagon_betti2 : Betti2 hollowPentagon 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => funext (fun i => i.elim0),
    fun _ _ => ⟨0, funext (fun i => i.elim0)⟩⟩

theorem hollowPentagon_split : Splits hollowPentagon (vec [5, 0, 0, 0, 0]) (vec [0, 4, 3, 2, 1]) (vec [])
    (vec [1, 1, 1, 1, -1]) (20) (0) (5) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The boundary of a tetrahedron. -/
def sphere : Complex2 4 6 4 where
  src e := look [0, 0, 0, 1, 1, 2] e.val
  tgt e := look [1, 2, 3, 2, 3, 3] e.val
  ab t := look [0, 0, 1, 3] t.val
  bc t := look [3, 4, 5, 5] t.val
  ac t := look [1, 2, 2, 4] t.val
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem sphere_betti0 : Betti0 sphere 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1], [1]]))
    (C := (mat 4 [[1, 1, 1, 1]]))
    (K := (mat 16 [[7, 3, 3, 3], [3, 7, 3, 3], [3, 3, 7, 3], [3, 3, 3, 7]]))
    (by decide +kernel)

theorem sphere_betti1 : Betti1 sphere 0 :=
  KernelCert.hasDim (B := (mat 1 [[], [], [], [], [], []]))
    (C := (mat 1 []))
    (K := (mat 4 [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]))
    (by decide +kernel)

theorem sphere_betti2 : Betti2 sphere 1 :=
  KernelCert.hasDim (B := (mat 1 [[-1], [1], [-1], [1]]))
    (C := (mat 4 [[-1, 1, -1, 1]]))
    (K := (mat 16 [[7, -3, 3, -3], [-3, 7, -3, 3], [3, -3, 7, -3], [-3, 3, -3, 7]]))
    (by decide +kernel)

theorem sphere_split : Splits sphere (vec [4, 0, 0, 0, 0, 0]) (vec [0, 2, 1, 1]) (vec [1, 1, 0, 0])
    (vec [0, 0, 0, 0, 0, 0]) (8) (8) (0) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The tetrahedron boundary with one face removed. -/
def disk : Complex2 4 6 3 where
  src e := look [0, 0, 0, 1, 1, 2] e.val
  tgt e := look [1, 2, 3, 2, 3, 3] e.val
  ab t := look [0, 0, 1] t.val
  bc t := look [3, 4, 5] t.val
  ac t := look [1, 2, 2] t.val
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem disk_betti0 : Betti0 disk 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1], [1]]))
    (C := (mat 4 [[1, 1, 1, 1]]))
    (K := (mat 16 [[7, 3, 3, 3], [3, 7, 3, 3], [3, 3, 7, 3], [3, 3, 3, 7]]))
    (by decide +kernel)

theorem disk_betti1 : Betti1 disk 0 :=
  KernelCert.hasDim (B := (mat 1 [[], [], [], [], [], []]))
    (C := (mat 1 []))
    (K := (mat 4 [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 2, -1, 1], [0, 0, 0, -1, 2, -1], [0, 0, 0, 1, -1, 2]]))
    (by decide +kernel)

theorem disk_betti2 : Betti2 disk 0 :=
  KernelCert.hasDim (B := (mat 1 [[], [], []]))
    (C := (mat 1 []))
    (K := (mat 4 [[2, -1, 1], [-1, 2, -1], [1, -1, 2]]))
    (by decide +kernel)

theorem disk_split : Splits disk (vec [0, 0, 0, 0, 0, 12]) (vec [0, 0, -3, 3]) (vec [3, -3, 6])
    (vec [0, 0, 0, 0, 0, 0]) (72) (72) (0) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The tetrahedron boundary with two faces removed. -/
def annulus : Complex2 4 6 2 where
  src e := look [0, 0, 0, 1, 1, 2] e.val
  tgt e := look [1, 2, 3, 2, 3, 3] e.val
  ab t := look [0, 0] t.val
  bc t := look [3, 4] t.val
  ac t := look [1, 2] t.val
  ordered := by decide
  edge_inj := by decide
  face_a := by decide
  face_b := by decide
  face_c := by decide
  face_inj := by decide

theorem annulus_betti0 : Betti0 annulus 1 :=
  KernelCert.hasDim (B := (mat 1 [[1], [1], [1], [1]]))
    (C := (mat 4 [[1, 1, 1, 1]]))
    (K := (mat 16 [[7, 3, 3, 3], [3, 7, 3, 3], [3, 3, 7, 3], [3, 3, 3, 7]]))
    (by decide +kernel)

theorem annulus_betti1 : Betti1 annulus 1 :=
  KernelCert.hasDim (B := (mat 1 [[0], [1], [-1], [1], [-1], [2]]))
    (C := (mat 8 [[0, 1, -1, 1, -1, 2]]))
    (K := (mat 32 [[8, 0, 0, 0, 0, 0], [0, 13, -5, 1, -1, 6], [0, -5, 13, -1, 1, -6], [0, 1, -1, 13, -5, 6], [0, -1, 1, -5, 13, -6], [0, 6, -6, 6, -6, 20]]))
    (by decide +kernel)

theorem annulus_betti2 : Betti2 annulus 0 :=
  KernelCert.hasDim (B := (mat 1 [[], []]))
    (C := (mat 1 []))
    (K := (mat 8 [[3, -1], [-1, 3]]))
    (by decide +kernel)

theorem annulus_split : Splits annulus (vec [0, 8, 0, 0, 0, 0]) (vec [0, 2, 4, 2]) (vec [-3, 1])
    (vec [0, 1, -1, 1, -1, 2]) (32) (24) (8) :=
  ⟨funext (by decide +kernel), funext (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- The unit circulation on the hollow square is a nonzero harmonic flow orthogonal to
every gradient. -/
theorem hollowSquare_circulation :
    mv hollowSquare.cochain.L1 (vec [1, 1, 1, -1]) = 0 ∧ (vec [1, 1, 1, -1] : Vec 4) ≠ 0 ∧
      ∀ f, ip (hollowSquare.cochain.grad f) (vec [1, 1, 1, -1]) = 0 :=
  ⟨hollowSquare_split.1, fun e => absurd (congrFun e 0) (by decide +kernel),
    fun f => Cochain.grad_perp_harmonic _ f hollowSquare_split.1⟩

/-- The unit circulation on the hollow pentagon has the same properties. -/
theorem hollowPentagon_circulation :
    mv hollowPentagon.cochain.L1 (vec [1, 1, 1, 1, -1]) = 0 ∧
      (vec [1, 1, 1, 1, -1] : Vec 5) ≠ 0 ∧
      ∀ f, ip (hollowPentagon.cochain.grad f) (vec [1, 1, 1, 1, -1]) = 0 :=
  ⟨hollowPentagon_split.1, fun e => absurd (congrFun e 0) (by decide +kernel),
    fun f => Cochain.grad_perp_harmonic _ f hollowPentagon_split.1⟩

/-- A filled triangle carries no nonzero harmonic flow. -/
theorem filledTriangle_no_harmonic {w : Vec 3} (h : mv filledTriangle.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero filledTriangle_betti1 h

/-- The tetrahedron boundary carries no nonzero harmonic flow. -/
theorem sphere_no_harmonic {w : Vec 6} (h : mv sphere.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero sphere_betti1 h

/-- Removing one face still leaves no nonzero harmonic flow. -/
theorem disk_no_harmonic {w : Vec 6} (h : mv disk.cochain.L1 w = 0) : w = 0 :=
  hasDim_zero disk_betti1 h

/-- The first Betti number of the once punctured tetrahedron is not one. -/
theorem disk_betti1_ne_one : ¬ Betti1 disk 1 := fun h => by
  have := hasDim_unique disk_betti1 h
  omega

end DiscreteHodgeExpanders
