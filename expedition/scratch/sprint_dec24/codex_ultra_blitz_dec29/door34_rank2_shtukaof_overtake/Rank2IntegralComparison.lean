import Init

/-! Rank two. All action identities are denominator-free.
sand g X is det(g) times conjugation when g is invertible.
Columns use xx, x⊗y + y⊗x, yy for invariants and xx, xy, yy for coinvariants.
-/
namespace Door34

structure M where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

structure V where
  u : Int
  v : Int
  w : Int
deriving DecidableEq

def plus (x y : M) : M := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩
def times (r : Int) (x : M) : M := ⟨r*x.a, r*x.b, r*x.c, r*x.d⟩
def prod (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def tr (x : M) := x.a + x.d
def det (x : M) := x.a*x.d - x.b*x.c
def adj (x : M) : M := ⟨x.d, -x.b, -x.c, x.a⟩
def eye : M := ⟨1,0,0,1⟩
def sand (g x : M) := prod (prod g x) (adj g)
def tp (x y : M) := tr (prod x y)

def sym (g : M) (x : V) : V :=
  ⟨g.a*g.a*x.u + g.a*g.b*x.v + g.b*g.b*x.w,
   2*g.a*g.c*x.u + (g.a*g.d + g.b*g.c)*x.v + 2*g.b*g.d*x.w,
   g.c*g.c*x.u + g.c*g.d*x.v + g.d*g.d*x.w⟩
def dp (g : M) (x : V) : V :=
  ⟨g.a*g.a*x.u + 2*g.a*g.b*x.v + g.b*g.b*x.w,
   g.a*g.c*x.u + (g.a*g.d + g.b*g.c)*x.v + g.b*g.d*x.w,
   g.c*g.c*x.u + 2*g.c*g.d*x.v + g.d*g.d*x.w⟩

def forgetDP (x : V) : V := ⟨x.u,2*x.v,x.w⟩
def normSq (x : V) : V := ⟨2*x.u,x.v,2*x.w⟩
def twice (x : V) : V := ⟨2*x.u,2*x.v,2*x.w⟩
def theta (x : V) : M := ⟨-x.v,x.u,-x.w,x.v⟩
def ordinary (x : V) := theta (normSq x)
def extract (x : M) : V := ⟨x.b,x.d,-x.c⟩
def quotientVec (x : M) : V := ⟨x.b,x.d-x.a,-x.c⟩
def pairing (s z : V) := s.v*z.v - s.u*z.w - s.w*z.u

theorem sym_comp (g h : M) (x : V) : sym (prod g h) x = sym g (sym h x) := by
  simp only [prod, sym, V.mk.injEq] <;> grind

theorem dp_comp (g h : M) (x : V) : dp (prod g h) x = dp g (dp h x) := by
  simp only [prod, dp, V.mk.injEq] <;> grind

theorem inverse_numerators (g : M) :
    prod g (adj g) = times (det g) eye ∧ prod (adj g) g = times (det g) eye := by
  simp only [prod, adj, times, eye, det, M.mk.injEq] <;> grind

theorem sand_comp (g h x : M) : sand (prod g h) x = sand g (sand h x) := by
  simp only [sand, prod, adj, M.mk.injEq] <;> grind

theorem norm_forget (x : V) :
    normSq (forgetDP x) = twice x ∧ forgetDP (normSq x) = twice x :=
  ⟨rfl,rfl⟩

theorem dp_into_sym (g : M) (x : V) :
    forgetDP (dp g x) = sym g (forgetDP x) := by
  simp only [forgetDP, dp, sym, V.mk.injEq] <;> grind

theorem sym_into_dp (g : M) (x : V) :
    normSq (sym g x) = dp g (normSq x) := by
  simp only [normSq, dp, sym, V.mk.injEq] <;> grind

theorem theta_trace (x : V) : tr (theta x) = 0 := by
  simp only [theta, tr] <;> omega

theorem theta_left (x : V) : extract (theta x) = x := by
  cases x
  simp only [theta, extract, V.mk.injEq] <;> omega

theorem theta_right (x : M) (h : tr x = 0) : theta (extract x) = x := by
  cases x
  simp only [tr, theta, extract, M.mk.injEq] at h ⊢
  omega

theorem theta_ad (g : M) (x : V) : sand g (theta x) = theta (dp g x) := by
  simp only [sand, prod, adj, theta, dp, M.mk.injEq] <;> grind

theorem ordinary_ad (g : M) (x : V) : sand g (ordinary x) = ordinary (sym g x) := by
  unfold ordinary
  rw [theta_ad, sym_into_dp]

theorem quotient_ad (g x : M) : quotientVec (sand g x) = sym g (quotientVec x) := by
  simp only [sand, prod, adj, quotientVec, sym, V.mk.injEq] <;> grind

theorem quotient_kernel (x : M) :
    quotientVec x = ⟨0,0,0⟩ ↔ x = times x.a eye := by
  cases x
  simp only [quotientVec, times, eye, M.mk.injEq, V.mk.injEq] <;> grind

theorem quotient_section (z : V) : quotientVec ⟨0,z.u,-z.w,z.v⟩ = z := by
  cases z
  simp only [quotientVec, V.mk.injEq] <;> omega

theorem quotient_theta (z : V) : quotientVec (theta z) = forgetDP z := by
  simp only [quotientVec, theta, forgetDP, V.mk.injEq] <;> omega

theorem tr_sand (g x : M) : tr (sand g x) = det g * tr x := by
  simp only [tr, sand, prod, adj, det] <;> grind

theorem pair_sand (g x y : M) :
    tp (sand g x) (sand g y) = det g * det g * tp x y := by
  simp only [tp, tr, sand, prod, adj, det] <;> grind

theorem mixed_perfect (x : M) (z : V) : tp x (theta z) = pairing (quotientVec x) z := by
  simp only [tp, tr, prod, theta, pairing, quotientVec] <;> grind

theorem restricted_trace (x z : V) :
    tp (theta x) (theta z) = 2*x.v*z.v - x.u*z.w - x.w*z.u := by
  rw [mixed_perfect, quotient_theta] <;> rfl

theorem mixed_dual_basis (x : V) :
    (⟨pairing x ⟨0,0,-1⟩, pairing x ⟨0,1,0⟩, pairing x ⟨-1,0,0⟩⟩ : V) = x := by
  cases x
  simp only [pairing, V.mk.injEq] <;> grind

theorem trace_dual_basis (x : M) :
    (⟨tp x ⟨1,0,0,0⟩, tp x ⟨0,0,1,0⟩, tp x ⟨0,1,0,0⟩, tp x ⟨0,0,0,1⟩⟩ : M) = x := by
  cases x
  simp only [tp, tr, prod, M.mk.injEq] <;> grind

/- A scalar and a three-vector use the four fields in order. -/
def joinV (t : Int) (x : V) : M := ⟨t,x.u,x.v,x.w⟩
def tailV (z : M) : V := ⟨z.b,z.c,z.d⟩
def splitIn (z : M) := plus (times z.a eye) (theta (tailV z))
def narrow (x : M) := joinV (tr x) (quotientVec x)
def wide (x : M) := joinV (tr x) (normSq (quotientVec x))
def scaleTail (f : V → V) (r : Int) (z : M) := joinV (r*z.a) (f (tailV z))

theorem split_ad (g z : M) :
    sand g (splitIn z) = splitIn (scaleTail (dp g) (det g) z) := by
  simp only [splitIn, scaleTail, joinV, tailV, plus, times, eye, theta,
    sand, prod, adj, dp, det, M.mk.injEq] <;> grind

theorem narrow_ad (g x : M) :
    narrow (sand g x) = scaleTail (sym g) (det g) (narrow x) := by
  unfold narrow
  rw [tr_sand, quotient_ad] <;> rfl

theorem wide_ad (g x : M) :
    wide (sand g x) = scaleTail (dp g) (det g) (wide x) := by
  unfold wide
  rw [tr_sand, quotient_ad, sym_into_dp] <;> rfl

theorem wide_matrix (x : M) :
    theta (tailV (wide x)) = plus (times 2 x) (times (-tr x) eye) := by
  simp only [wide, theta, tailV, joinV, normSq, quotientVec, tr, plus, times, eye,
    M.mk.injEq] <;> grind

theorem double_trace (x y : M) :
    2 * tp x y = tr x * tr y + pairing (tailV (narrow x)) (tailV (wide y)) := by
  simp only [tp, tr, prod, pairing, tailV, narrow, wide, joinV, normSq, quotientVec] <;> grind

theorem split_wide (x : M) : splitIn (wide x) = times 2 x := by
  simp only [splitIn, wide, joinV, tailV, tr, normSq, quotientVec, plus, times, eye,
    theta, M.mk.injEq] <;> grind

theorem wide_split (x : M) : wide (splitIn x) = times 2 x := by
  simp only [splitIn, wide, joinV, tailV, tr, normSq, quotientVec, plus, times, eye,
    theta, M.mk.injEq] <;> grind

/- For a triangular congruence order q is the lower-left multiplier.
   The two changes of basis below work for every q simultaneously. -/
def embedOrder (q : Int) (x : M) : M := ⟨x.a,x.b,q*x.c,x.d⟩
def orderProd (q : Int) (x y : M) : M :=
  ⟨x.a*y.a + q*x.b*y.c, x.a*y.b+x.b*y.d,
   x.c*y.a + x.d*y.c, q*x.c*y.b+x.d*y.d⟩

theorem order_mul (q : Int) (x y : M) :
    prod (embedOrder q x) (embedOrder q y) = embedOrder q (orderProd q x y) := by
  simp only [prod, embedOrder, orderProd, M.mk.injEq] <;> grind

theorem order_gram (q : Int) (x y : M) :
    tp (embedOrder q x) (embedOrder q y) =
      x.a*y.a + x.d*y.d + q*(x.b*y.c + x.c*y.b) := by
  simp only [tp, tr, prod, embedOrder] <;> grind

def basisIn (x : M) : M := ⟨tr x,x.b,x.a,-x.c⟩
def unbasisIn (y : M) : M := ⟨y.c,y.b,-y.d,y.a-y.c⟩
def basisOut (z : M) : M := ⟨z.a,z.b,z.a-z.c,z.d⟩

theorem basis_iso (x : M) :
    unbasisIn (basisIn x) = x ∧ basisIn (unbasisIn x) = x ∧ basisOut (basisOut x) = x := by
  cases x
  simp only [basisIn, unbasisIn, basisOut, tr, M.mk.injEq] <;> omega

theorem smith_narrow (q : Int) (z : M) :
    basisOut (narrow (embedOrder q (unbasisIn z))) = (⟨z.a,z.b,2*z.c,q*z.d⟩ : M) := by
  simp only [basisOut, narrow, embedOrder, unbasisIn, tr, joinV, quotientVec,
    M.mk.injEq] <;> grind

theorem smith_wide (q : Int) (z : M) :
    basisOut (wide (embedOrder q (unbasisIn z))) = (⟨z.a,2*z.b,2*z.c,2*q*z.d⟩ : M) := by
  simp only [basisOut, wide, embedOrder, unbasisIn, tr, joinV, quotientVec, normSq,
    M.mk.injEq] <;> grind

/- Scalar plus traceless inclusion. -/
def dsIn (z : M) : M := ⟨z.d,z.b,z.d-z.a,-z.c⟩
def dsInv (x : M) : M := ⟨x.a-x.c,x.b,-x.d,x.a⟩
def dsOut (x : M) : M := ⟨x.a,x.b,x.c,tr x⟩
def dsBack (z : M) : M := ⟨z.a,z.b,z.c,z.d-z.a⟩

theorem ds_iso (x : M) : dsIn (dsInv x) = x ∧ dsInv (dsIn x) = x ∧
    dsOut (dsBack x) = x ∧ dsBack (dsOut x) = x := by
  cases x
  simp only [dsIn, dsInv, dsOut, dsBack, tr, M.mk.injEq] <;> omega

theorem smith_split (z : M) :
    dsOut (splitIn (dsIn z)) = (⟨z.a,z.b,z.c,2*z.d⟩ : M) := by
  simp only [dsIn, dsOut, splitIn, plus, theta, times, eye, tr, tailV, M.mk.injEq] <;> grind

/- Swap forces centrosymmetry. Four entries of the upper shear equation
   for a centrosymmetric matrix suffice over the integers. -/
theorem shear_rigidity (a b c d e : Int)
    (h₁ : a = a+2*d+c) (h₂ : d = d+c)
    (h₃ : a+b = 2*b+2*e) (h₄ : d+e = e+b) :
    c = 0 ∧ d = 0 ∧ b = 0 ∧ a = 2*e := by
  omega

end Door34
