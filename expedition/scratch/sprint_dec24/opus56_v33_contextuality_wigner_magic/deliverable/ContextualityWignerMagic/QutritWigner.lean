import ContextualityWignerMagic.Core

/-!
# Discrete qutrit phase space over the Eisenstein rationals

Phase-point operators, the rational Wigner function, and the forward discrete Hudson theorem
for the twelve pure stabiliser states.
-/

namespace ContextualityWignerMagic
open Eis

/-! ## 3×3 matrices -/

/-- `3×3` matrices over the Eisenstein rationals. -/
abbrev M3 := Fin 3 → Fin 3 → Eis

namespace M3
/-- Matrix product. -/
def mul (A B : M3) : M3 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
/-- Conjugate transpose. -/
def dag (A : M3) : M3 := fun i j => conj (A j i)
/-- Trace. -/
def tr (A : M3) : Eis := A 0 0 + A 1 1 + A 2 2
/-- Scalar multiple by a rational. -/
def smul (c : Rat) (A : M3) : M3 := fun i j => ofRat c * A i j
/-- Identity. -/
def one : M3 := fun i j => if i = j then 1 else 0
/-- Hermitian matrices. -/
def Herm (A : M3) : Prop := ∀ i j, conj (A i j) = A j i

theorem mul_assoc (A B C : M3) : mul (mul A B) C = mul A (mul B C) := by
  funext i j; simp only [mul]; grind
theorem tr_mul_comm (A B : M3) : tr (mul A B) = tr (mul B A) := by
  simp only [tr, mul]; grind
theorem mul_smul (c : Rat) (A B : M3) : mul A (smul c B) = smul c (mul A B) := by
  funext i j; simp only [mul, smul]; grind
theorem smul_mul (c : Rat) (A B : M3) : mul (smul c A) B = smul c (mul A B) := by
  funext i j; simp only [mul, smul]; grind
theorem tr_smul (c : Rat) (A : M3) : tr (smul c A) = ofRat c * tr A := by
  simp only [tr, smul]; grind
end M3
open M3

/-! ## Displacement and phase-point operators -/

/-- Shift `X|x⟩ = |x+1⟩`. -/
def shiftX : M3 := fun y x => if y = x + 1 then 1 else 0
/-- Clock `Z|x⟩ = ω^x |x⟩`. -/
def clockZ : M3 := fun y x => if y = x then wpow x.val else 0
/-- Parity `|x⟩ ↦ |-x⟩`. -/
def parity : M3 := fun y x => if y + x = 0 then 1 else 0

/-- Displacement `D(q,p) = ω^{qp} Z^p X^q`; the exponent `qp` equals `-qp/2` modulo three. -/
def disp (q p : Fin 3) : M3 := fun y x =>
  if y = x + q then wpow (q.val * p.val) * wpow (p.val * y.val) else 0

/-- Phase-point operator `A(q,p) = D(q,p) P D(q,p)†`. -/
def phasePt (q p : Fin 3) : M3 := mul (mul (disp q p) parity) (dag (disp q p))

/-- Closed form `⟨y|A(q,p)|x⟩ = ω^{p(y-x)}` when `x + y = 2q`, and zero otherwise. -/
def phasePtClosed (q p : Fin 3) : M3 := fun y x =>
  if x + y = 2 * q then wpow (p.val * (y.val + 2 * x.val)) else 0

theorem disp_generators :
    (∀ y x, disp 1 0 y x = shiftX y x) ∧ (∀ y x, disp 0 1 y x = clockZ y x) := by decide +kernel

theorem disp_unitary : ∀ q p i j : Fin 3, mul (disp q p) (dag (disp q p)) i j = one i j := by
  decide +kernel

theorem phasePt_eq (q p : Fin 3) : phasePt q p = phasePtClosed q p := by
  funext i j
  have : ∀ q p i j : Fin 3, phasePt q p i j = phasePtClosed q p i j := by decide +kernel
  exact this q p i j

theorem phasePt_herm (q p : Fin 3) : Herm (phasePt q p) := by
  have : ∀ q p i j : Fin 3, conj (phasePtClosed q p i j) = phasePtClosed q p j i := by
    decide +kernel
  intro i j; rw [phasePt_eq]; exact this q p i j

theorem phasePt_trace (q p : Fin 3) : tr (phasePt q p) = 1 := by
  rw [phasePt_eq]; revert q p; decide +kernel

/-- Hilbert-Schmidt orthogonality for all 81 pairs. -/
theorem phasePt_orthogonal : ∀ q p q' p' : Fin 3,
    tr (mul (phasePtClosed q p) (phasePtClosed q' p')) = if q = q' ∧ p = p' then 3 else 0 := by
  decide +kernel

/-- Sum over the nine phase-space points. -/
def sum9 {R : Type} [Add R] (f : Fin 3 → Fin 3 → R) : R :=
  (f 0 0 + f 0 1 + f 0 2) + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2)

theorem phasePt_resolution : ∀ i j : Fin 3,
    ofRat (1 / 3) * sum9 (fun q p => phasePtClosed q p i j) = one i j := by decide +kernel

/-! ## The Wigner function -/

/-- Eisenstein-valued Wigner coefficient. -/
def wigE (q p : Fin 3) (rho : M3) : Eis := ofRat (1 / 3) * tr (mul (phasePt q p) rho)
/-- Rational Wigner function. -/
def wig (q p : Fin 3) (rho : M3) : Rat := (wigE q p rho).a
/-- `ℓ¹` norm of the Wigner function. -/
def wnorm (rho : M3) : Rat := sum9 fun q p => rabs (wig q p rho)

/-- For Hermitian input the Wigner function is rational. -/
theorem wigE_real {rho : M3} (h : Herm rho) (q p : Fin 3) : (wigE q p rho).b = 0 := by
  apply b_eq_zero_of_conj
  have hA := phasePt_herm q p
  unfold wigE
  have h3 : conj (ofRat (1 / 3)) = ofRat (1 / 3) := by decide +kernel
  simp only [tr, mul, conj_add, conj_mul, hA _ _, h _ _, h3]
  grind

theorem wig_explicit (q p : Fin 3) (rho : M3) :
    wigE q p rho = ofRat (1 / 3) *
      (phasePtClosed q p 0 0 * rho 0 0 + phasePtClosed q p 0 1 * rho 1 0
        + phasePtClosed q p 0 2 * rho 2 0
        + (phasePtClosed q p 1 0 * rho 0 1 + phasePtClosed q p 1 1 * rho 1 1
          + phasePtClosed q p 1 2 * rho 2 1)
        + (phasePtClosed q p 2 0 * rho 0 2 + phasePtClosed q p 2 1 * rho 1 2
          + phasePtClosed q p 2 2 * rho 2 2)) := by
  unfold wigE; rw [phasePt_eq]; rfl

/-- Closed-form evaluation: only the three entries with `x + y = 2q` contribute. -/
def wigC (q p : Fin 3) (rho : M3) : Rat :=
  1 / 3 * (wpow (p.val * (2 * q - 0).val) * rho 0 (2 * q)
    + wpow (p.val * ((2 * q - 1).val + 2)) * rho 1 (2 * q - 1)
    + wpow (p.val * ((2 * q - 2).val + 4)) * rho 2 (2 * q - 2)).a

theorem wig_eq (q p : Fin 3) (rho : M3) : wig q p rho = wigC q p rho := by
  have h : ∀ q p x y : Fin 3, phasePtClosed q p y x
      = if y = 2 * q - x then wpow (p.val * ((2 * q - x).val + 2 * x.val)) else 0 := by
    decide +kernel
  unfold wig wigC
  rw [wig_explicit]
  simp only [h]
  match q with
  | 0 | 1 | 2 =>
    simp [Fin.reduceMul, Fin.reduceSub, Fin.reduceEq]
    grind

/-- `Σ_u W_u(ρ) = Tr ρ` for every matrix. -/
theorem wigE_sum (rho : M3) : sum9 (fun q p => wigE q p rho) = tr rho := by
  have h : ∀ i j : Fin 3, sum9 (fun q p => phasePtClosed q p i j) = if i = j then 3 else 0 := by
    decide +kernel
  have h3 : ofRat (1 / 3) * 3 = 1 := by decide +kernel
  have r : sum9 (fun q p => wigE q p rho) = ofRat (1 / 3) *
      (sum9 (fun q p => phasePtClosed q p 0 0) * rho 0 0
        + sum9 (fun q p => phasePtClosed q p 0 1) * rho 1 0
        + sum9 (fun q p => phasePtClosed q p 0 2) * rho 2 0
        + (sum9 (fun q p => phasePtClosed q p 1 0) * rho 0 1
          + sum9 (fun q p => phasePtClosed q p 1 1) * rho 1 1
          + sum9 (fun q p => phasePtClosed q p 1 2) * rho 2 1)
        + (sum9 (fun q p => phasePtClosed q p 2 0) * rho 0 2
          + sum9 (fun q p => phasePtClosed q p 2 1) * rho 1 2
          + sum9 (fun q p => phasePtClosed q p 2 2) * rho 2 2)) := by
    simp only [wig_explicit]
    unfold sum9
    grind
  rw [r]
  simp only [h, tr, reduceIte, Fin.reduceEq]
  have : ofRat (1 / 3) * (3 * rho 0 0 + 0 * rho 1 0 + 0 * rho 2 0
      + (0 * rho 0 1 + 3 * rho 1 1 + 0 * rho 2 1) + (0 * rho 0 2 + 0 * rho 1 2 + 3 * rho 2 2))
      = (ofRat (1 / 3) * 3) * (rho 0 0 + rho 1 1 + rho 2 2) := by grind
  rw [this, h3]; grind

/-- Completeness: `Σ_u ⟨k|A_u|l⟩⟨i|A_u|j⟩ = 3 δ_{il} δ_{jk}`. -/
theorem phasePt_complete : ∀ i j k l : Fin 3,
    sum9 (fun q p => phasePtClosed q p k l * phasePtClosed q p i j)
      = if i = l ∧ j = k then 3 else 0 := by decide +kernel

/-- Reconstruction `Σ_u W_u(ρ) A_u = ρ` for every matrix. -/
theorem wigner_reconstruction (rho : M3) (i j : Fin 3) :
    sum9 (fun q p => wigE q p rho * phasePt q p i j) = rho i j := by
  have h := phasePt_complete i j
  have h3 : ofRat (1 / 3) * 3 = 1 := by decide +kernel
  have r : sum9 (fun q p => wigE q p rho * phasePt q p i j) = ofRat (1 / 3) *
      (sum9 (fun q p => phasePtClosed q p 0 0 * phasePtClosed q p i j) * rho 0 0
        + sum9 (fun q p => phasePtClosed q p 0 1 * phasePtClosed q p i j) * rho 1 0
        + sum9 (fun q p => phasePtClosed q p 0 2 * phasePtClosed q p i j) * rho 2 0
        + (sum9 (fun q p => phasePtClosed q p 1 0 * phasePtClosed q p i j) * rho 0 1
          + sum9 (fun q p => phasePtClosed q p 1 1 * phasePtClosed q p i j) * rho 1 1
          + sum9 (fun q p => phasePtClosed q p 1 2 * phasePtClosed q p i j) * rho 2 1)
        + (sum9 (fun q p => phasePtClosed q p 2 0 * phasePtClosed q p i j) * rho 0 2
          + sum9 (fun q p => phasePtClosed q p 2 1 * phasePtClosed q p i j) * rho 1 2
          + sum9 (fun q p => phasePtClosed q p 2 2 * phasePtClosed q p i j) * rho 2 2)) := by
    simp only [wig_explicit, phasePt_eq]
    unfold sum9
    grind
  rw [r]
  simp only [h]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [reduceIte, Fin.reduceEq, and_true, and_false]
    grind

/-- Normalisation in rational form. -/
theorem wig_sum (rho : M3) : sum9 (fun q p => wig q p rho) = (tr rho).a :=
  congrArg Eis.a (wigE_sum rho)

/-! ## The twelve stabiliser projectors -/

/-- Projector onto the `k`-th vector of basis `m`: for `m = 0,1,2` the vector has entries
`ω^{m x(x-1)/2 + k x}/√3`, and `m = 3` is the computational basis. -/
def stab (m : Fin 4) (k : Fin 3) : M3 := fun x y =>
  if m = 3 then (if x = k ∧ y = k then 1 else 0)
  else ofRat (1 / 3) * (wpow (m.val * (x.val * (x.val - 1) / 2) + k.val * x.val)
    * conj (wpow (m.val * (y.val * (y.val - 1) / 2) + k.val * y.val)))

theorem stab_projector : ∀ (m : Fin 4) (k i j : Fin 3),
    mul (stab m k) (stab m k) i j = stab m k i j ∧ conj (stab m k i j) = stab m k j i := by
  decide +kernel
theorem stab_trace : ∀ (m : Fin 4) (k : Fin 3), tr (stab m k) = 1 := by decide +kernel

/-- The four bases are orthonormal and mutually unbiased. -/
theorem stab_mub : ∀ (m m' : Fin 4) (k k' : Fin 3), tr (mul (stab m k) (stab m' k'))
    = if m = m' then (if k = k' then 1 else 0) else ofRat (1 / 3) := by decide +kernel

/-- Support line of a stabiliser state: `p = m(q+1) + k`, or `q = k` for `m = 3`. -/
def onLine (m : Fin 4) (k q p : Fin 3) : Bool :=
  if m = 3 then q == k else p.val == (m.val * (q.val + 1) + k.val) % 3

/-- Forward discrete Hudson theorem: the Wigner function is the uniform distribution on an
affine line. -/
theorem hudson_forward : ∀ (m : Fin 4) (k q p : Fin 3),
    wig q p (stab m k) = if onLine m k q p then 1 / 3 else 0 := by
  simp only [wig_eq]; decide +kernel

theorem stab_nonneg (m : Fin 4) (k q p : Fin 3) : 0 ≤ wig q p (stab m k) := by
  rw [hudson_forward]; split <;> decide +kernel

theorem stab_wnorm : ∀ (m : Fin 4) (k : Fin 3), wnorm (stab m k) = 1 := by
  simp only [wnorm, hudson_forward]; decide +kernel

end ContextualityWignerMagic
