import ContextualityWignerMagic.Contextuality

/-!
# Divisible codes and transversal phase gates

Inclusion-exclusion for Hamming weights, the weight-modulo-eight theorem, and the exact
contrast between the seven-qubit Steane code and the fifteen-qubit punctured Reed-Muller code.
-/

namespace ContextualityWignerMagic

/-! ## Inclusion-exclusion -/

private theorem bit2 : ∀ a b : Bool,
    (a ^^ b).toNat + 2 * (a && b).toNat = a.toNat + b.toNat := by decide
private theorem bit3 : ∀ a b c : Bool,
    ((a ^^ b) ^^ c).toNat + 2 * ((a && b).toNat + (a && c).toNat + (b && c).toNat)
      = a.toNat + b.toNat + c.toNat + 4 * ((a && b) && c).toNat := by decide

theorem wt_xadd_nat : {n : Nat} → (x y : Bits n) →
    wt (xadd x y) + 2 * wt (band x y) = wt x + wt y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    have h := wt_xadd_nat (n := n) (fun i => x i.succ) (fun i => y i.succ)
    have h0 := bit2 (x 0) (y 0)
    change ((x 0 ^^ y 0).toNat + wt (xadd (fun i => x i.succ) (fun i => y i.succ)))
      + 2 * ((x 0 && y 0).toNat + wt (band (fun i => x i.succ) (fun i => y i.succ)))
      = ((x 0).toNat + wt (fun i => x i.succ)) + ((y 0).toNat + wt (fun i => y i.succ))
    omega

theorem wt_xadd3_nat : {n : Nat} → (x y z : Bits n) →
    wt (xadd (xadd x y) z) + 2 * (wt (band x y) + wt (band x z) + wt (band y z))
      = wt x + wt y + wt z + 4 * wt (band (band x y) z)
  | 0, _, _, _ => rfl
  | n + 1, x, y, z => by
    have h := wt_xadd3_nat (n := n) (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    have h0 := bit3 (x 0) (y 0) (z 0)
    generalize hx : (fun i : Fin n => x i.succ) = x' at h
    generalize hy : (fun i : Fin n => y i.succ) = y' at h
    generalize hz : (fun i : Fin n => z i.succ) = z' at h
    have e1 : wt (xadd (xadd x y) z) = ((x 0 ^^ y 0) ^^ z 0).toNat + wt (xadd (xadd x' y') z') := by
      subst hx hy hz; rfl
    have e2 : ∀ u v : Bits (n + 1), wt (band u v)
        = (u 0 && v 0).toNat + wt (band (fun i => u i.succ) (fun i => v i.succ)) := fun _ _ => rfl
    have e3 : ∀ u : Bits (n + 1), wt u = (u 0).toNat + wt (fun i => u i.succ) := fun _ => rfl
    have e4 : wt (band (band x y) z) = ((x 0 && y 0) && z 0).toNat + wt (band (band x' y') z') := by
      subst hx hy hz; rfl
    rw [e1, e2 x y, e2 x z, e2 y z, e4, e3 x, e3 y, e3 z, hx, hy, hz]
    omega

/-- `w(x ⊕ y) = w(x) + w(y) - 2 w(x ∧ y)` over the integers. -/
theorem wt_xadd {n : Nat} (x y : Bits n) :
    (wt (xadd x y) : Int) = wt x + wt y - 2 * wt (band x y) := by
  have := wt_xadd_nat x y; omega

/-- `w(x ⊕ y ⊕ z) = Σ w - 2 Σ w(pairs) + 4 w(x ∧ y ∧ z)` over the integers. -/
theorem wt_xadd3 {n : Nat} (x y z : Bits n) :
    (wt (xadd (xadd x y) z) : Int) = wt x + wt y + wt z
      - 2 * (wt (band x y) + wt (band x z) + wt (band y z)) + 4 * wt (band (band x y) z) := by
  have := wt_xadd3_nat x y z; omega

theorem wt_zeros : {n : Nat} → wt (zeros n) = 0
  | 0 => rfl
  | n + 1 => by
    have h := wt_zeros (n := n)
    change (false).toNat + wt (zeros n) = 0
    rw [h]; rfl

private theorem band_comm {n : Nat} (x y : Bits n) : band x y = band y x := by
  funext i; exact Bool.and_comm _ _
private theorem band_self {n : Nat} (x : Bits n) : band x x = x := by
  funext i; exact Bool.and_self _
private theorem band_assoc {n : Nat} (x y z : Bits n) :
    band (band x y) z = band x (band y z) := by
  funext i; exact Bool.and_assoc _ _ _
private theorem band_zeros {n : Nat} (x : Bits n) : band (zeros n) x = zeros n := by
  funext i; exact Bool.false_and _

/-- Weight of `(g ⊕ s) ∧ h`. -/
private theorem wt_band_xadd {n : Nat} (g s h : Bits n) :
    wt (band (xadd g s) h) + 2 * wt (band (band g s) h) = wt (band g h) + wt (band s h) := by
  have e1 : band (xadd g s) h = xadd (band g h) (band s h) := by
    funext i; simp only [band, xadd]; cases g i <;> cases s i <;> cases h i <;> rfl
  have e2 : band (band g s) h = band (band g h) (band s h) := by
    funext i; simp only [band]; cases g i <;> cases s i <;> cases h i <;> rfl
  rw [e1, e2]; exact wt_xadd_nat _ _

/-! ## The weight-modulo-eight theorem -/

/-- Linear span of the rows of `G`. -/
inductive Span {m n : Nat} (G : BMat m n) : Bits n → Prop
  | zero : Span G (zeros n)
  | add (k : Fin m) {s : Bits n} : Span G s → Span G (xadd (G k) s)

/-- Divisibility hypotheses on generators: weights `0 mod 8`, pair overlaps `0 mod 4`, triple
overlaps `0 mod 2`. -/
structure Triorthogonal {m n : Nat} (G : BMat m n) : Prop where
  one : ∀ i, wt (G i) % 8 = 0
  two : ∀ i j, i ≠ j → wt (band (G i) (G j)) % 4 = 0
  three : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → wt (band (band (G i) (G j)) (G k)) % 2 = 0

/-- Hypotheses on a logical representative `l`. -/
structure LogicalCompatible {m n : Nat} (G : BMat m n) (l : Bits n) : Prop where
  two : ∀ i, wt (band l (G i)) % 4 = 0
  three : ∀ i j, i ≠ j → wt (band (band l (G i)) (G j)) % 2 = 0

section
variable {m n : Nat} {G : BMat m n}

private theorem pair_all (h : Triorthogonal G) (i j : Fin m) :
    wt (band (G i) (G j)) % 4 = 0 := by
  by_cases e : i = j
  · subst e; rw [band_self]; have := h.one i; omega
  · exact h.two i j e

private theorem triple_all (h : Triorthogonal G) (i j k : Fin m) :
    wt (band (band (G i) (G j)) (G k)) % 2 = 0 := by
  by_cases e1 : i = j
  · subst e1; rw [band_self]; have := pair_all h i k; omega
  · by_cases e2 : j = k
    · subst e2; rw [band_assoc, band_self]; have := pair_all h i j; omega
    · by_cases e3 : i = k
      · subst e3; rw [band_comm, ← band_assoc, band_self]; have := pair_all h i j; omega
      · exact h.three i j k e1 e2 e3

private theorem span_strong (h : Triorthogonal G) {s : Bits n} (hs : Span G s) :
    wt s % 8 = 0 ∧ (∀ i, wt (band s (G i)) % 4 = 0) ∧
      ∀ i j, wt (band (band s (G i)) (G j)) % 2 = 0 := by
  induction hs with
  | zero => simp [band_zeros, wt_zeros]
  | add k _ ih =>
    rename_i s _
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have a := wt_xadd_nat (G k) s
      have b := i2 k; rw [band_comm] at b
      have c := h.one k
      omega
    · intro i
      have a := wt_band_xadd (G k) s (G i)
      have b := i3 k i; rw [band_comm s] at b
      have c := pair_all h k i
      have d := i2 i
      omega
    · intro i j
      have a := wt_band_xadd (G k) s (band (G i) (G j))
      have c := triple_all h k i j
      have d := i3 i j
      rw [band_assoc] at c d ⊢
      omega

/-- Every vector in the span has weight divisible by eight. -/
theorem span_weight_mod8 (h : Triorthogonal G) {s : Bits n} (hs : Span G s) : wt s % 8 = 0 :=
  (span_strong h hs).1

private theorem coset_strong {l : Bits n} (hl : LogicalCompatible G l)
    {s : Bits n} (hs : Span G s) :
    wt (band l s) % 4 = 0 ∧ ∀ i, wt (band (band l s) (G i)) % 2 = 0 := by
  have ltri : ∀ i j, wt (band (band l (G i)) (G j)) % 2 = 0 := by
    intro i j
    by_cases e : i = j
    · subst e; rw [band_assoc, band_self]; have := hl.two i; omega
    · exact hl.three i j e
  have key : ∀ g s x : Bits n, wt (band (band l (xadd g s)) x)
      + 2 * wt (band (band (band l g) s) x) = wt (band (band l g) x) + wt (band (band l s) x) := by
    intro g s x
    have a := wt_band_xadd g s (band l x)
    have e1 : band (xadd g s) (band l x) = band (band l (xadd g s)) x := by
      funext i; simp only [band, xadd]; cases l i <;> cases g i <;> cases s i <;> cases x i <;> rfl
    have e2 : band (band g s) (band l x) = band (band (band l g) s) x := by
      funext i; simp only [band]; cases l i <;> cases g i <;> cases s i <;> cases x i <;> rfl
    have e3 : ∀ y, band y (band l x) = band (band l y) x := by
      intro y; funext i; simp only [band]; cases l i <;> cases y i <;> cases x i <;> rfl
    rw [e1, e2, e3, e3] at a; exact a
  induction hs with
  | zero =>
    have : band l (zeros n) = zeros n := by rw [band_comm, band_zeros]
    simp [this, band_zeros, wt_zeros]
  | add k _ ih =>
    rename_i s _
    refine ⟨?_, ?_⟩
    · have a := wt_band_xadd (G k) s l
      have b := ih.2 k
      have c := hl.two k
      have e : band (band (G k) s) l = band (band l s) (G k) := by
        funext i; simp only [band]; cases l i <;> cases G k i <;> cases s i <;> rfl
      rw [e, band_comm (xadd _ _) l, band_comm (G k) l, band_comm s l] at a
      have := ih.1
      omega
    · intro i
      have a := key (G k) s (G i)
      have b := ltri k i
      have c := ih.2 i
      omega

/-- Every vector of the coset `l ⊕ span` has the weight of `l` modulo eight. -/
theorem coset_weight_mod8 (h : Triorthogonal G) {l : Bits n} (hl : LogicalCompatible G l)
    {s : Bits n} (hs : Span G s) : wt (xadd l s) % 8 = wt l % 8 := by
  have a := wt_xadd_nat l s
  have b := (coset_strong hl hs).1
  have c := span_weight_mod8 h hs
  omega
end

private theorem span_mono {m n : Nat} {G : BMat (m + 1) n} {s : Bits n}
    (h : Span (fun i => G i.succ) s) : Span G s := by
  induction h with
  | zero => exact Span.zero
  | add k _ ih => exact Span.add k.succ ih

/-- Row-space vectors lie in the inductive span. -/
theorem span_vecMul : {m n : Nat} → (G : BMat m n) → (c : Bits m) → Span G (vecMul c G)
  | 0, n, G, c => Span.zero
  | m + 1, n, G, c => by
    have ih := span_mono (span_vecMul (fun i => G i.succ) (fun i => c i.succ))
    have e : vecMul c G = xadd (fun j => c 0 && G 0 j)
        (vecMul (fun i => c i.succ) (fun i => G i.succ)) := rfl
    rw [e]
    cases hc : c 0
    · have : xadd (fun j => false && G 0 j) (vecMul (fun i => c i.succ) (fun i => G i.succ))
          = vecMul (fun i => c i.succ) (fun i => G i.succ) := by funext j; simp [xadd]
      rw [this]; exact ih
    · have : (fun j => true && G 0 j) = G 0 := by funext j; simp
      rw [this]; exact Span.add 0 ih

/-! ## Transversal phases -/

/-- Integers adjoined a primitive eighth root of unity: `a + bζ + cζ² + dζ³`, `ζ⁴ = -1`. -/
structure Zeta8 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Zeta8
/-- Multiplication by `ζ`. -/
def step (z : Zeta8) : Zeta8 := ⟨-z.d, z.a, z.b, z.c⟩
/-- Multiplication by `ζ^k`. -/
def rot : Nat → Zeta8 → Zeta8
  | 0, z => z
  | k + 1, z => step (rot k z)

theorem rot_add (j k : Nat) (z : Zeta8) : rot (j + k) z = rot j (rot k z) := by
  induction j with
  | zero => simp [rot]
  | succ j ih => rw [Nat.succ_add]; simp only [rot, ih]

theorem rot_eight (z : Zeta8) : rot 8 z = z := by simp [rot, step]

theorem rot_mod (k : Nat) (z : Zeta8) : rot k z = rot (k % 8) z := by
  have h : ∀ q r, rot (8 * q + r) z = rot r z := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have : 8 * (q + 1) + r = 8 + (8 * q + r) := by omega
      rw [this, rot_add, rot_eight, ih]
  have := h (k / 8) (k % 8)
  rw [Nat.div_add_mod] at this; exact this
end Zeta8

/-- State vectors with amplitudes in `ℤ[ζ₈]`. -/
abbrev QState (n : Nat) := Bits n → Zeta8

/-- Transversal `T`: the basis vector `x` acquires the phase `ζ^{w(x)}`. -/
def transT {n : Nat} (psi : QState n) : QState n := fun x => Zeta8.rot (wt x) (psi x)
/-- Transversal `S`: the basis vector `x` acquires the phase `i^{w(x)}`. -/
def transS {n : Nat} (psi : QState n) : QState n := fun x => Zeta8.rot (2 * wt x) (psi x)
/-- Global multiplication by `ζ^k`. -/
def scaleZ {n : Nat} (k : Nat) (psi : QState n) : QState n := fun x => Zeta8.rot k (psi x)

/-- `psi` is supported on the coset `l ⊕ row(G)`. -/
def SupportedOn {m n : Nat} (G : BMat m n) (l : Bits n) (psi : QState n) : Prop :=
  ∀ x, (∃ c, x = xadd l (vecMul c G)) ∨ psi x = ⟨0, 0, 0, 0⟩

private theorem rot_zero (k : Nat) : Zeta8.rot k ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Zeta8.rot, ih, Zeta8.step]

theorem xadd_zeros_left {n : Nat} (x : Bits n) : xadd (zeros n) x = x := by
  funext i; simp [xadd, zeros]

/-- Exact transversal-`T` theorem: each logical coset acquires one uniform phase. -/
theorem transversal_T {m n : Nat} {G : BMat m n} (h : Triorthogonal G) {l : Bits n}
    (hl : LogicalCompatible G l) {psi : QState n} (hp : SupportedOn G l psi) :
    transT psi = scaleZ (wt l % 8) psi := by
  funext x
  unfold transT scaleZ
  rcases hp x with ⟨c, hc⟩ | h0
  · rw [Zeta8.rot_mod, hc, coset_weight_mod8 h hl (span_vecMul G c)]
  · rw [h0, rot_zero, rot_zero]

theorem logicalCompatible_zeros {m n : Nat} (G : BMat m n) : LogicalCompatible G (zeros n) :=
  ⟨fun i => by rw [band_zeros, wt_zeros], fun i j _ => by rw [band_zeros, band_zeros, wt_zeros]⟩

/-- The `|0⟩` coset is fixed exactly. -/
theorem transversal_T_zero {m n : Nat} {G : BMat m n} (h : Triorthogonal G) {psi : QState n}
    (hp : SupportedOn G (zeros n) psi) : transT psi = psi := by
  rw [transversal_T h (logicalCompatible_zeros G) hp, wt_zeros]; rfl

/-! ## CSS codes from matrix certificates -/

theorem mulVec_mulVec {l m n : Nat} (A : BMat l m) (B : BMat m n) (x : Bits n) (i : Fin l) :
    mulVec A (mulVec B x) i = dot (vecMul (A i) B) x := dot_mulVec (A i) B x

/-- A left identity certificate `Gᵀ C ⊕ B H = 1` shows that `ker H` lies in the row space
of `G`. -/
theorem kernel_of_identity {k m n : Nat} {G : BMat k n} {C : BMat k n} {B : BMat n m}
    {H : BMat m n}
    (cert : ∀ i j, (xsum (fun t => G t i && C t j) ^^ xsum (fun t => B i t && H t j))
      = decide (j = i))
    {x : Bits n} (hx : mulVec H x = zeros m) : InRow G x := by
  refine ⟨mulVec C x, ?_⟩
  funext i
  have h1 : vecMul (mulVec C x) G i = dot (vecMul (fun t => G t i) C) x := by
    have := mulVec_mulVec (transpose G) C x i
    exact (dot_comm (mulVec C x) (fun t => G t i)).trans this
  have h2 : dot (vecMul (B i) H) x = false := by
    rw [← mulVec_mulVec B H x i, hx]
    unfold mulVec
    rw [dot_comm]; exact dot_zeros_left _
  have h3 : xadd (vecMul (fun t => G t i) C) (vecMul (B i) H) = single i := by
    funext j; exact cert i j
  have h4 := dot_xadd_left (vecMul (fun t => G t i) C) (vecMul (B i) H) x
  rw [h3, h2, Bool.xor_false] at h4
  rw [h1, ← h4]; exact xsum_single i x

/-- A right inverse `G D = 1` shows that the rows of `G` are independent. -/
theorem independent_of_right_inverse {m n : Nat} {G : BMat m n} {D : BMat n m}
    (cert : ∀ i j, xsum (fun t => G i t && D t j) = decide (i = j))
    {c : Bits m} (hc : vecMul c G = zeros n) : c = zeros m := by
  funext j
  have h1 := dot_mulVec c G (fun t => D t j)
  rw [hc, dot_zeros_left] at h1
  have h2 : mulVec G (fun t => D t j) = single j := by funext i; exact cert i j
  rw [h2, dot_comm] at h1
  have h3 : dot (single j) c = c j := xsum_single j c
  rw [h3] at h1; exact h1

/-- Prepend the all-ones row. -/
def addOnes {m n : Nat} (G : BMat m n) : BMat (m + 1) n
  | ⟨0, _⟩ => ones n
  | ⟨k + 1, h⟩ => G ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Nontrivial `X`-type logical operator. -/
def LogicalX {a b n : Nat} (GX : BMat a n) (GZ : BMat b n) (x : Bits n) : Prop :=
  mulVec GZ x = zeros b ∧ ¬ InRow GX x
/-- Nontrivial `Z`-type logical operator. -/
def LogicalZ {a b n : Nat} (GX : BMat a n) (GZ : BMat b n) (z : Bits n) : Prop :=
  mulVec GX z = zeros a ∧ ¬ InRow GZ z

theorem inRow_addOnes {m n : Nat} {G : BMat m n} {x : Bits n} (h : InRow (addOnes G) x) :
    InRow G x ∨ ∃ c, x = xadd (ones n) (vecMul c G) := by
  obtain ⟨c, hc⟩ := h
  have e : vecMul c (addOnes G) = xadd (fun j => c 0 && ones n j) (vecMul (fun i => c i.succ) G) :=
    rfl
  cases h0 : c 0
  · refine Or.inl ⟨fun i => c i.succ, ?_⟩
    rw [← hc, e, h0]; funext j; simp [xadd]
  · refine Or.inr ⟨fun i => c i.succ, ?_⟩
    rw [← hc, e, h0]; funext j; simp [xadd]

/-- `Z`-type logical operators have odd weight whenever `ker G_Z = ⟨1, row G_X⟩`. The proof uses
the same duality theorem that certifies contextuality. -/
theorem logicalZ_odd {a b n : Nat} {GX : BMat a n} {GZ : BMat b n}
    (ker : ∀ x, mulVec GZ x = zeros b → InRow (addOnes GX) x) {z : Bits n}
    (hz : LogicalZ GX GZ z) : wt z % 2 = 1 := by
  rcases obstruction_complete (transpose GZ) z with ⟨c, hc⟩ | ⟨y, hy1, hy2⟩
  · exact absurd ⟨c, by rw [← hc, ← vecMul_transpose]; rfl⟩ hz.2
  · rw [vecMul_transpose] at hy1
    have triv : ∀ c, dot (vecMul c GX) z = false := by
      intro c
      rw [← dot_mulVec, hz.1, dot_comm]; exact dot_zeros_left _
    rcases inRow_addOnes (ker y hy1) with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [← hc, triv c] at hy2; exact absurd hy2 (by decide)
    · rw [hc, dot_xadd_left, triv c, dot_ones] at hy2
      simpa using hy2

private theorem zeros_of_wt : {n : Nat} → (x : Bits n) → wt x = 0 → x = zeros n
  | 0, _, _ => by funext i; exact i.elim0
  | n + 1, x, h => by
    simp only [wt] at h
    have h1 := zeros_of_wt (fun i => x i.succ) (by omega)
    funext i
    refine Fin.cases ?_ (fun i => congrFun h1 i) i
    cases hx : x 0
    · rfl
    · rw [hx] at h; simp at h

theorem single_of_wt : {n : Nat} → (x : Bits n) → wt x = 1 → ∃ r, x = single r
  | 0, _, h => by simp [wt] at h
  | n + 1, x, h => by
    simp only [wt] at h
    cases hx : x 0
    · rw [hx] at h
      obtain ⟨r, hr⟩ := single_of_wt (fun i => x i.succ) (by simpa using h)
      refine ⟨r.succ, ?_⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hx]; simp [single, Ne.symm (Fin.succ_ne_zero r)]
      · have := congrFun hr i
        rw [this]; simp [single]
    · rw [hx] at h
      have h1 := zeros_of_wt (fun i => x i.succ) (by simp at h; exact h)
      refine ⟨0, ?_⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hx]; simp [single]
      · have := congrFun h1 i
        rw [this]; simp [single, zeros, Fin.succ_ne_zero]

/-- If no column of `G_X` vanishes, every odd-weight `Z`-logical has weight at least three. -/
theorem logicalZ_weight {a b n : Nat} {GX : BMat a n} {GZ : BMat b n}
    (ker : ∀ x, mulVec GZ x = zeros b → InRow (addOnes GX) x)
    (col : ∀ r, ∃ i, GX i r = true) {z : Bits n} (hz : LogicalZ GX GZ z) : 3 ≤ wt z := by
  have h1 := logicalZ_odd ker hz
  by_cases h : wt z = 1
  · obtain ⟨r, hr⟩ := single_of_wt z h
    obtain ⟨i, hi⟩ := col r
    have h2 := congrFun hz.1 i
    have h3 : mulVec GX z i = GX i r := by
      unfold mulVec; rw [dot_comm, hr]; exact xsum_single r (GX i)
    rw [h3, hi] at h2; exact Bool.noConfusion h2
  · omega

/-- Stabiliser elements of a CSS code as pairs of `X`- and `Z`-supports. -/
def InStab {a b n : Nat} (GX : BMat a n) (GZ : BMat b n) (P : Bits n × Bits n) : Prop :=
  InRow GX P.1 ∧ InRow GZ P.2
/-- Transversal Hadamard exchanges the two supports. -/
def hadamard {n : Nat} (P : Bits n × Bits n) : Bits n × Bits n := (P.2, P.1)

theorem inRow_zeros {m n : Nat} (G : BMat m n) : InRow G (zeros n) :=
  ⟨zeros m, by funext j; exact dot_zeros_left (fun i => G i j)⟩

theorem inRow_row {m n : Nat} (G : BMat m n) (r : Fin m) : InRow G (G r) :=
  ⟨single r, by funext j; exact xsum_single r (fun i => G i j)⟩

/-! ## The seven-qubit Steane code -/

/-- Hamming parity checks: column `j` is the binary expansion of `j + 1`. -/
def steane : BMat 3 7 := fun i j => bitAt (j.val + 1) i.val

/-- Kernel certificate, coefficient part (first row recovers the all-ones coefficient). -/
def steaneC : BMat 4 7 := fun i j =>
  (rowAt [[3, 5, 6], [6, 7], [5, 7], [3, 7]] i.val).contains (j.val + 1)
/-- Kernel certificate, syndrome part. -/
def steaneB : BMat 7 3 := fun j i => decide (j.val + 1 = 2 ^ i.val)

theorem steane_self_orthogonal : ∀ i j : Fin 3, dot (steane i) (steane j) = false := by decide

theorem steane_kernel (x : Bits 7) (h : mulVec steane x = zeros 3) :
    InRow (addOnes steane) x :=
  kernel_of_identity (C := steaneC) (B := steaneB) (by decide +kernel) h

theorem steane_independent (c : Bits 3) (h : vecMul c steane = zeros 7) : c = zeros 3 :=
  independent_of_right_inverse (D := steaneB) (by decide +kernel) h

/-- Generator weight 4, pair overlap 2, triple overlap 1, and the all-ones logical of weight 7. -/
theorem steane_weights : (∀ i, wt (steane i) = 4) ∧
    (∀ i j, i ≠ j → wt (band (steane i) (steane j)) = 2) ∧
    wt (band (band (steane 0) (steane 1)) (steane 2)) = 1 ∧ wt (ones 7) = 7 := by decide +kernel

theorem steane_row_weights (c : Bits 3) : wt (vecMul c steane) % 4 = 0
    ∧ wt (xadd (ones 7) (vecMul c steane)) % 4 = 3 := by
  have h : allBits 3 (fun c => decide (wt (vecMul c steane) % 4 = 0
      ∧ wt (xadd (ones 7) (vecMul c steane)) % 4 = 3)) = true := by decide +kernel
  exact of_decide_eq_true (allBits_sound h c)

/-- Weight-three logical operator on qubits 1, 2, 3. -/
def steaneLine : Bits 7 := fun j => decide (j.val < 3)

private theorem steaneLine_logical : LogicalZ steane steane steaneLine := by
  refine ⟨by funext i; revert i; decide +kernel, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := (steane_row_weights c).1
  rw [hc] at h1; exact absurd h1 (by decide +kernel)

/-- `d_X = d_Z = 3`. -/
theorem steane_distance : (∀ z, LogicalZ steane steane z → 3 ≤ wt z) ∧
    LogicalZ steane steane steaneLine ∧ wt steaneLine = 3 :=
  ⟨fun _ h => logicalZ_weight steane_kernel (by decide +kernel) h, steaneLine_logical,
    by decide +kernel⟩

/-- Transversal Hadamard preserves the Steane stabiliser group. -/
theorem steane_hadamard (P : Bits 7 × Bits 7) (h : InStab steane steane P) :
    InStab steane steane (hadamard P) := ⟨h.2, h.1⟩

/-- Transversal `S` acts as the identity on `|0⟩` and as `i³ = -i` on `|1⟩`: logical `S†`. -/
theorem steane_transversal_S {psi : QState 7} :
    (SupportedOn steane (zeros 7) psi → transS psi = psi) ∧
    (SupportedOn steane (ones 7) psi → transS psi = scaleZ 6 psi) := by
  constructor <;> intro hp <;> funext x <;> unfold transS
  · rcases hp x with ⟨c, hc⟩ | h0
    · rw [xadd_zeros_left] at hc
      have := (steane_row_weights c).1
      rw [Zeta8.rot_mod, hc]
      have e : 2 * wt (vecMul c steane) % 8 = 0 := by omega
      rw [e]; rfl
    · rw [h0, rot_zero]
  · unfold scaleZ
    rcases hp x with ⟨c, hc⟩ | h0
    · have := (steane_row_weights c).2
      rw [Zeta8.rot_mod, hc]
      have e : 2 * wt (xadd (ones 7) (vecMul c steane)) % 8 = 6 := by omega
      rw [e]
    · rw [h0, rot_zero, rot_zero]

theorem steane_not_triorthogonal : ¬ Triorthogonal steane := by
  intro h; exact absurd (h.one 0) (by decide +kernel)

/-- Transversal `T` is not a global phase on the Steane `|0⟩`: the coset contains vectors of
weights 0 and 4, whose phases are `1` and `-1`. -/
theorem steane_T_fails (psi : QState 7) (h0 : psi (zeros 7) = ⟨1, 0, 0, 0⟩)
    (h1 : psi (steane 0) = ⟨1, 0, 0, 0⟩) (k : Nat) : transT psi ≠ scaleZ k psi := by
  intro h
  have a := congrFun h (zeros 7)
  have b := congrFun h (steane 0)
  unfold transT scaleZ at a b
  rw [h0] at a; rw [h1] at b
  rw [← b] at a
  exact absurd a (by decide +kernel)

/-! ## The fifteen-qubit punctured Reed-Muller code -/

/-- `X`-checks: coordinate indicators on the nonzero points of `F₂⁴`. -/
def rmX : BMat 4 15 := fun i j => bitAt (j.val + 1) i.val

/-- Supports of the ten weight-four `Z`-checks; the first entry of each row is its pivot. -/
def rmZrows : List (List Nat) :=
  [[7, 1, 2, 4], [11, 1, 2, 8], [13, 1, 4, 8], [14, 2, 4, 8], [3, 15, 4, 8], [5, 15, 2, 8],
    [6, 15, 1, 8], [9, 15, 2, 4], [10, 15, 1, 4], [12, 15, 1, 2]]
/-- `Z`-checks: a basis of the dual of `⟨1, row G_X⟩`. -/
def rmZ : BMat 10 15 := fun i j => (rowAt rmZrows i.val).contains (j.val + 1)

/-- Kernel certificate, coefficient part. -/
def rmC : BMat 5 15 := fun i j =>
  (rowAt [[1, 2, 4, 8, 15], [2, 4, 8, 15], [1, 4, 8, 15], [1, 2, 8, 15], [1, 2, 4, 15]]
    i.val).contains (j.val + 1)
/-- Pivot matrix of the `Z`-checks. -/
def rmPivot : BMat 15 10 := fun j r => ((rowAt rmZrows r.val).headD 0) == j.val + 1

theorem rm_css : ∀ (i : Fin 4) (j : Fin 10), dot (rmX i) (rmZ j) = false := by decide +kernel

theorem rmZ_kernel (x : Bits 15) (h : mulVec rmZ x = zeros 10) : InRow (addOnes rmX) x :=
  kernel_of_identity (C := rmC) (B := rmPivot) (by decide +kernel) h

theorem rmX_independent (c : Bits 4) (h : vecMul c rmX = zeros 15) : c = zeros 4 :=
  independent_of_right_inverse (D := fun j i => decide (j.val + 1 = 2 ^ i.val))
    (by decide +kernel) h
theorem rmZ_independent (c : Bits 10) (h : vecMul c rmZ = zeros 15) : c = zeros 10 :=
  independent_of_right_inverse (D := rmPivot) (by decide +kernel) h

/-- Generator weights 8, pair overlaps 4, triple overlaps 2, quadruple overlap 1. -/
theorem rm_weights : (∀ i, wt (rmX i) = 8) ∧
    (∀ i j, i ≠ j → wt (band (rmX i) (rmX j)) = 4) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → wt (band (band (rmX i) (rmX j)) (rmX k)) = 2) ∧
    wt (band (band (rmX 0) (rmX 1)) (band (rmX 2) (rmX 3))) = 1 := by decide +kernel

theorem rm_triorthogonal : Triorthogonal rmX :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem rm_ones_compatible : LogicalCompatible rmX (ones 15) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The all-ones vector is a logical representative for both types, with odd self-overlap. -/
theorem rm_logical_pair : mulVec rmZ (ones 15) = zeros 10 ∧ mulVec rmX (ones 15) = zeros 4 ∧
    dot (ones 15) (ones 15) = true := by
  refine ⟨by funext i; revert i; decide +kernel, by funext i; revert i; decide +kernel,
    by decide +kernel⟩

/-- `w(s) ∈ {0,8}` on `row(G_X)` and `w(1 ⊕ s) ∈ {7,15}` on the shifted coset. -/
theorem rm_coset_weights (c : Bits 4) :
    (wt (vecMul c rmX) = 0 ∨ wt (vecMul c rmX) = 8) ∧
    (wt (xadd (ones 15) (vecMul c rmX)) = 7 ∨ wt (xadd (ones 15) (vecMul c rmX)) = 15) := by
  have h : allBits 4 (fun c => decide ((wt (vecMul c rmX) = 0 ∨ wt (vecMul c rmX) = 8) ∧
      (wt (xadd (ones 15) (vecMul c rmX)) = 7
        ∨ wt (xadd (ones 15) (vecMul c rmX)) = 15))) = true := by decide +kernel
  exact of_decide_eq_true (allBits_sound h c)

/-- Transversal `T` on the fifteen-qubit code is logical `T†`: phase `1` on `|0⟩` and
`ζ⁷ = ζ⁻¹` on `|1⟩`. -/
theorem rm_transversal_T {psi : QState 15} :
    (SupportedOn rmX (zeros 15) psi → transT psi = psi) ∧
    (SupportedOn rmX (ones 15) psi → transT psi = scaleZ 7 psi) :=
  ⟨transversal_T_zero rm_triorthogonal, fun h => by
    rw [transversal_T rm_triorthogonal rm_ones_compatible h]
    have : wt (ones 15) % 8 = 7 := by decide +kernel
    rw [this]⟩

private theorem rmX_row_mod8 {x : Bits 15} (h : InRow rmX x) : wt x % 8 = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [← hc]; exact span_weight_mod8 rm_triorthogonal (span_vecMul rmX c)

/-- `d_X = 7`. -/
theorem rm_distance_X : (∀ x, LogicalX rmX rmZ x → 7 ≤ wt x) ∧
    LogicalX rmX rmZ (xadd (ones 15) (rmX 0)) ∧ wt (xadd (ones 15) (rmX 0)) = 7 := by
  have hw : wt (xadd (ones 15) (rmX 0)) = 7 := by decide +kernel
  refine ⟨?_, ⟨by funext i; revert i; decide +kernel, fun h => ?_⟩, hw⟩
  · intro x hx
    rcases inRow_addOnes (rmZ_kernel x hx.1) with h | ⟨c, hc⟩
    · exact absurd h hx.2
    · rw [hc]; rcases (rm_coset_weights c).2 with h | h <;> omega
  · have := rmX_row_mod8 h
    rw [hw] at this; exact absurd this (by decide)

/-- Weight-three `Z`-logical on qubits 1, 2, 3. -/
def rmLine : Bits 15 := fun j => decide (j.val < 3)

private theorem rmZ_even {x : Bits 15} (h : InRow rmZ x) : wt x % 2 = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : dot (vecMul c rmZ) (ones 15) = false := by
    rw [← dot_mulVec, rm_logical_pair.1, dot_comm]; exact dot_zeros_left _
  rw [hc, dot_comm, dot_ones] at h1
  have := of_decide_eq_false h1
  omega

/-- `d_Z = 3`. -/
theorem rm_distance_Z : (∀ z, LogicalZ rmX rmZ z → 3 ≤ wt z) ∧
    LogicalZ rmX rmZ rmLine ∧ wt rmLine = 3 := by
  have hw : wt rmLine = 3 := by decide +kernel
  refine ⟨fun _ h => logicalZ_weight rmZ_kernel (by decide +kernel) h,
    ⟨by funext i; revert i; decide +kernel, fun h => ?_⟩, hw⟩
  have := rmZ_even h
  rw [hw] at this; exact absurd this (by decide)

/-- Transversal Hadamard fails on the fifteen-qubit code: the weight-four `Z`-check on qubits
1, 2, 4, 7 is mapped to an `X`-operator outside the stabiliser group. -/
theorem rm_hadamard_fails : ∃ P, InStab rmX rmZ P ∧ ¬ InStab rmX rmZ (hadamard P) ∧
    wt P.2 = 4 := by
  have hw : wt (rmZ 0) = 4 := by decide +kernel
  refine ⟨(zeros 15, rmZ 0), ⟨inRow_zeros _, inRow_row _ 0⟩, fun h => ?_, hw⟩
  have : wt (rmZ 0) % 8 = 0 := rmX_row_mod8 h.1
  rw [hw] at this; exact absurd this (by decide)

/-- The complementary split: Steane admits transversal Hadamard but not uniform `T`; the
fifteen-qubit code admits transversal `T` but not Hadamard. -/
theorem complementarity_split :
    (∀ P, InStab steane steane P → InStab steane steane (hadamard P)) ∧
    ¬ Triorthogonal steane ∧ Triorthogonal rmX ∧
    ¬ (∀ P, InStab rmX rmZ P → InStab rmX rmZ (hadamard P)) := by
  refine ⟨steane_hadamard, steane_not_triorthogonal, rm_triorthogonal, fun h => ?_⟩
  obtain ⟨P, h1, h2, _⟩ := rm_hadamard_fails
  exact h2 (h P h1)

end ContextualityWignerMagic
