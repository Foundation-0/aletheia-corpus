import ContextualityWignerMagic.ChshRep

/-!
# Exact rational two-qubit strategies
-/

namespace ContextualityWignerMagic

/-! ## The concrete space of rational `n`-vectors -/

/-- Rational vectors with the standard dot product. -/
def qvec (n : Nat) : QSpace (Fin n → Rat) where
  zero := fun _ => 0
  add u v := fun i => u i + v i
  smul c u := fun i => c * u i
  ip u v := fsum (fun i => u i * v i)
  ip_comm u v := by congr 1; funext i; exact Rat.mul_comm _ _
  ip_add u v w := by
    rw [← fsum_add]; congr 1; funext i; grind
  ip_smul c u w := by
    rw [← fsum_mul_left]; congr 1; funext i; grind
  ip_nonneg v := fsum_nonneg _ (fun i => rat_sq_nonneg _)
  definite v h := by
    funext i
    exact rat_mul_self_eq_zero (fsum_eq_zero _ (fun i => rat_sq_nonneg _) h i)

/-- Matrix action on rational vectors. -/
def matAct {n : Nat} (M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Fin n → Rat :=
  fun i => fsum (fun j => M i j * v j)

theorem matAct_add {n : Nat} (M : Fin n → Fin n → Rat) (u v : Fin n → Rat) :
    matAct M ((qvec n).add u v) = (qvec n).add (matAct M u) (matAct M v) := by
  funext i
  simp only [matAct, qvec]
  rw [← fsum_add]; congr 1; funext j; grind

theorem matAct_smul {n : Nat} (M : Fin n → Fin n → Rat) (c : Rat) (v : Fin n → Rat) :
    matAct M ((qvec n).smul c v) = (qvec n).smul c (matAct M v) := by
  funext i
  simp only [matAct, qvec]
  rw [← fsum_mul_left]; congr 1; funext j; grind

theorem matAct_symm {n : Nat} (M : Fin n → Fin n → Rat) (h : ∀ i j, M i j = M j i)
    (u v : Fin n → Rat) : (qvec n).ip (matAct M u) v = (qvec n).ip u (matAct M v) := by
  simp only [matAct, qvec]
  have e1 : ∀ i, fsum (fun j => M i j * u j) * v i = fsum (fun j => M i j * u j * v i) := by
    intro i
    have := fsum_mul_left (v i) (fun j => M i j * u j)
    rw [Rat.mul_comm, ← this]; congr 1; funext j; grind
  have e2 : ∀ i, u i * fsum (fun j => M i j * v j) = fsum (fun j => M j i * v j * u i) := by
    intro i
    rw [← fsum_mul_left]; congr 1; funext j; rw [h i j]; grind
  simp only [e1, e2]
  rw [fsum_swap]
  congr 1; funext i; congr 1; funext j; grind

/-! ## Rational strategies on two qubits -/

/-- `c Z + s X`. -/
def reflection (c s : Rat) : Fin 2 → Fin 2 → Rat := fun i j =>
  if i = j then (if i = 0 then c else -c) else s

/-- Indices `2a + b` split as `(a, b)`. -/
def hi4 (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩
/-- Low part of the index. -/
def lo4 (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

/-- `M ⊗ 1`. -/
def onA (M : Fin 2 → Fin 2 → Rat) : Fin 4 → Fin 4 → Rat := fun i j =>
  if lo4 i = lo4 j then M (hi4 i) (hi4 j) else 0
/-- `1 ⊗ M`. -/
def onB (M : Fin 2 → Fin 2 → Rat) : Fin 4 → Fin 4 → Rat := fun i j =>
  if hi4 i = hi4 j then M (lo4 i) (lo4 j) else 0

theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private theorem reflection_symm (c s : Rat) (i j : Fin 2) :
    reflection c s i j = reflection c s j i := by
  unfold reflection
  by_cases h : i = j
  · subst h; rfl
  · have : ¬ j = i := fun e => h e.symm
    simp [h, this]

/-- Explicit entries of `matAct (onA (cZ+sX))` and `matAct (onB (cZ+sX))`. -/
private theorem onA_apply (c s : Rat) (v : Fin 4 → Rat) :
    matAct (onA (reflection c s)) v 0 = c * v 0 + s * v 2 ∧
    matAct (onA (reflection c s)) v 1 = c * v 1 + s * v 3 ∧
    matAct (onA (reflection c s)) v 2 = s * v 0 - c * v 2 ∧
    matAct (onA (reflection c s)) v 3 = s * v 1 - c * v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [matAct, fsum, onA, reflection, hi4, lo4] <;> grind

private theorem onB_apply (c s : Rat) (v : Fin 4 → Rat) :
    matAct (onB (reflection c s)) v 0 = c * v 0 + s * v 1 ∧
    matAct (onB (reflection c s)) v 1 = s * v 0 - c * v 1 ∧
    matAct (onB (reflection c s)) v 2 = c * v 2 + s * v 3 ∧
    matAct (onB (reflection c s)) v 3 = s * v 2 - c * v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [matAct, fsum, onB, reflection, hi4, lo4] <;> grind

/-- `A₀ = Z⊗1`, `A₁ = X⊗1`, `B₀ = 1⊗(cZ+sX)`, `B₁ = 1⊗(cZ-sX)` for rational `c² + s² = 1`. -/
def planarRep (c s : Rat) (h : c * c + s * s = 1) : ChshRep (qvec 4) where
  A i := matAct (onA (if i then reflection 0 1 else reflection 1 0))
  B i := matAct (onB (if i then reflection c (-s) else reflection c s))
  addA _ u v := matAct_add _ u v
  smulA _ c v := matAct_smul _ c v
  addB _ u v := matAct_add _ u v
  smulB _ c v := matAct_smul _ c v
  symA i u v := by
    refine matAct_symm _ (fun a b => ?_) u v
    unfold onA
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      by_cases e : lo4 a = lo4 b <;> simp [e, Ne.symm] <;> exact reflection_symm _ _ _ _
  symB i u v := by
    refine matAct_symm _ (fun a b => ?_) u v
    unfold onB
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      by_cases e : hi4 a = hi4 b <;> simp [e, Ne.symm] <;> exact reflection_symm _ _ _ _
  invA i v := by
    funext k; revert k
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onA_apply] <;> grind
  invB i v := by
    funext k; revert k
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onB_apply] <;> grind
  comm i j v := by
    funext k; revert k
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onA_apply, onB_apply] <;> grind

/-- Unnormalised `|00⟩ + |11⟩`. -/
def phiPlus : Fin 4 → Rat := fun i => if i = 0 ∨ i = 3 then 1 else 0

theorem phiPlus_norm : (qvec 4).ip phiPlus phiPlus = 2 := by decide +kernel

/-- `⟨Φ|S|Φ⟩ / ⟨Φ|Φ⟩ = 2(c + s)`, stated without division. -/
theorem planar_expectation (c s : Rat) (h : c * c + s * s = 1) :
    (qvec 4).ip phiPlus ((planarRep c s h).S phiPlus)
      = 2 * (c + s) * (qvec 4).ip phiPlus phiPlus := by
  rw [phiPlus_norm]
  have p0 : phiPlus 0 = 1 := rfl
  have p1 : phiPlus 1 = 0 := rfl
  have p2 : phiPlus 2 = 0 := rfl
  have p3 : phiPlus 3 = 1 := rfl
  have expand : ∀ u v : Fin 4 → Rat,
      (qvec 4).ip u v = u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + (u 3 * v 3 + 0))) := fun _ _ => rfl
  have ad : ∀ (u v : Fin 4 → Rat) i, (qvec 4).add u v i = u i + v i := fun _ _ _ => rfl
  have sb : ∀ (u v : Fin 4 → Rat) i, (qvec 4).sub u v i = u i + -1 * v i := fun _ _ _ => rfl
  rw [expand, p0, p1, p2, p3]
  simp only [ChshRep.S, ad, planarRep, Bool.false_eq_true, ↓reduceIte, onA_apply, onB_apply, sb,
    p0, p1, p2, p3]
  grind

/-- The `(3,4,5)` strategy has expectation `14/5`, above `2` and below `√8`. -/
theorem pythagorean_345 :
    (qvec 4).ip phiPlus ((planarRep (3 / 5) (4 / 5) (by decide +kernel)).S phiPlus)
      = 14 / 5 * (qvec 4).ip phiPlus phiPlus
    ∧ (2 : Rat) < 14 / 5 ∧ (14 / 5 : Rat) * (14 / 5) = 196 / 25 ∧ (196 / 25 : Rat) < 8 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [planar_expectation]
  have : (2 : Rat) * (3 / 5 + 4 / 5) = 14 / 5 := by decide +kernel
  rw [this]

/-- Vector saturation is attained over the rationals: with `B₀ = X`, `B₁ = Z` on the second
qubit, `ψ = |00⟩ - |11⟩` satisfies `‖Sψ‖² = 8 ‖ψ‖²`, so the rigidity statement is not vacuous. -/
def swappedRep : ChshRep (qvec 4) where
  A i := matAct (onA (if i then reflection 1 0 else reflection 0 1))
  B i := matAct (onB (if i then reflection 1 0 else reflection 0 1))
  addA _ u v := matAct_add _ u v
  smulA _ c v := matAct_smul _ c v
  addB _ u v := matAct_add _ u v
  smulB _ c v := matAct_smul _ c v
  symA i u v := matAct_symm _ (by cases i <;> decide +kernel) u v
  symB i u v := matAct_symm _ (by cases i <;> decide +kernel) u v
  invA i v := by
    funext k; revert k
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onA_apply] <;> grind
  invB i v := by
    funext k; revert k
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onB_apply] <;> grind
  comm i j v := by
    funext k; revert k
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp only [onA_apply, onB_apply] <;> grind

/-- `|00⟩ - |11⟩`. -/
def phiMinus : Fin 4 → Rat := fun i => if i = 0 then 1 else if i = 3 then -1 else 0

theorem vector_saturation_attained :
    (qvec 4).ip phiMinus phiMinus = 2 ∧
    (qvec 4).ip (swappedRep.S phiMinus) (swappedRep.S phiMinus) = 16 ∧
    (qvec 4).ip (swappedRep.T phiMinus) (swappedRep.T phiMinus) = 0 := by decide +kernel

/-- The non-complementary sign variant fails in the same representation: at `ψ` one gets
`‖Sψ‖² + ‖T₋ψ‖² = 32`, not `8 ‖ψ‖² = 16`. -/
theorem minus_variant_fails :
    let r := swappedRep
    let w := (qvec 4).sub
      (r.A false ((qvec 4).sub (r.B false phiMinus) (r.B true phiMinus)))
      (r.A true ((qvec 4).add (r.B false phiMinus) (r.B true phiMinus)))
    (qvec 4).ip (r.S phiMinus) (r.S phiMinus) + (qvec 4).ip w w = 32 ∧
      8 * (qvec 4).ip phiMinus phiMinus = 16 := by decide +kernel

end ContextualityWignerMagic
