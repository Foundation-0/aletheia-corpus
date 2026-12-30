/-
  Door 15 — Lean 4 SIGNATURE BLUEPRINT.

  ***  UNCOMPILED. NEVER TYPECHECKED.  ***
  `lake` was held by other workers for the whole session; this file was not passed to
  any Lean binary. It records statement shapes only. Every proof is `sorry` or a
  one-line tactic *sketch* (assumes Mathlib's `ring` / `field_simp`). Treat names,
  imports and argument orders as provisional.

  The exact finite evidence for every statement below lives in
  `verify_door15_biextension_derived_shtuka.py` (161 checks, R4 3/3).
-/
import Mathlib

namespace Door15

/-! ## Q1 — truncated Weyl sector for the 3-step Heisenberg extension -/

/-- Apartment coordinates `x = k₂ - k₁`, `y = k₃ - k₂` of the diagonal lattice `ℓ^k`.
`α, β` are the valuations of the two Kummer classes, `ν` that of the corner. -/
def InRegion (α β ν x y : ℤ) : Prop :=
  -α ≤ x ∧ -β ≤ y ∧ -(min ν (α + β)) ≤ x + y

/-- Truncation depth: the only gauge-invariant integer that `Fix(H)` records. -/
def tau (α β ν : ℤ) : ℤ := max 0 (α + β - ν)

/-- Torus pinning (Thm 1.1): a torus element whose eigenvalues are pairwise distinct
mod `ℓ` fixes exactly the vertices of its apartment. (Abstract `LatticeClass` API
needed; Mathlib has no Bruhat–Tits building.) -/
axiom LatticeClass (ℓ n : ℕ) : Type
axiom IsApartmentVertex {ℓ n : ℕ} : LatticeClass ℓ n → Prop
axiom FixedBy {ℓ n : ℕ} : LatticeClass ℓ n → Matrix (Fin n) (Fin n) ℚ → Prop

theorem torus_pins_apartment {ℓ n : ℕ} (t : Fin n → ℚ)
    (hdist : ∀ i j, i ≠ j → ¬ ((ℓ : ℤ) ∣ ((t i).num * (t j).den - (t j).num * (t i).den)))
    (L : LatticeClass ℓ n) :
    FixedBy L (Matrix.diagonal t) ↔ IsApartmentVertex L := by
  sorry -- idempotents of ℤ_ℓ[t] by Lagrange interpolation with unit denominators

/-- Thm 1.2 on the apartment: integrality of `ℓ^{-k_i} g_{ij} ℓ^{k_j}`. -/
theorem fix_heisenberg_region (α β ν x y : ℤ) :
    (-α ≤ x ∧ -β ≤ y ∧ -ν ≤ x + y) ↔ InRegion α β ν x y := by
  sorry -- the (α+β) bound is implied by the first two; `omega` after unfolding `min`

/-- Tip set (dominance-minimal vertices) has `tau + 1` elements. -/
theorem tip_card (α β ν : ℤ) :
    ∃ s : Finset (ℤ × ℤ), s.card = (tau α β ν).toNat + 1 ∧
      ∀ p ∈ s, InRegion α β ν p.1 p.2 ∧ ¬ InRegion α β ν (p.1 - 1) p.2 ∧
        ¬ InRegion α β ν p.1 (p.2 - 1) := by
  sorry

/-- The gauge-invariant modulus `ζ = z/(a b)` under `diag(d₁,d₂,d₃)`. -/
theorem zeta_gauge_invariant (a b z d₁ d₂ d₃ : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) (h3 : d₃ ≠ 0) :
    (z * d₃ / d₁) / ((a * d₂ / d₁) * (b * d₃ / d₂)) = z / (a * b) := by
  field_simp; ring  -- sketch

/-- Commutator forces a corner of valuation `α + β`. -/
theorem heisenberg_commutator (a b : ℚ) :
    let A : Matrix (Fin 3) (Fin 3) ℚ := 1 + Matrix.of (fun i j => if i = 0 ∧ j = 1 then a else 0)
    let B : Matrix (Fin 3) (Fin 3) ℚ := 1 + Matrix.of (fun i j => if i = 1 ∧ j = 2 then b else 0)
    A * B * A⁻¹ * B⁻¹ = 1 + Matrix.of (fun i j => if i = 0 ∧ j = 2 then a * b else 0) := by
  sorry -- fin_cases; simp; ring

/-! ## Q2 — product formula and the archimedean obstruction -/

/-- Corner change under a real splitting change `u = [[1,p,r],[0,1,q],[0,0,1]]`. -/
theorem corner_splitting_change (a b z p q : ℚ) :
    z + a * q - p * b = z ↔ a * q = p * b := by
  constructor <;> intro h <;> linarith

/-- Kempf–Ness orbit norm along `diag(t²,t,1)` for the 3-step Heisenberg. -/
def phiPath (t h : ℚ) : ℚ := 9 + 2 * t + h ^ 2 * t ^ 2

theorem phiPath_gt (t h : ℚ) (ht : 0 < t) : 9 < phiPath t h := by
  unfold phiPath; nlinarith [sq_nonneg (h * t)]

/-- No positive-definite `H` normalises a unipotent Kummer generator: `H₁₁ = 0`. -/
theorem normality_forces_H11 (H : Matrix (Fin 3) (Fin 3) ℚ) (hs : H.IsSymm)
    (h : H * (1 + Matrix.of (fun i j => if i = 0 ∧ j = 1 then (1 : ℚ) else 0)) =
         (1 + Matrix.of (fun i j => if i = 0 ∧ j = 1 then (1 : ℚ) else 0))ᵀ * H) :
    H 0 0 = 0 := by
  sorry -- compare the (0,1) entries

/-- Product formula on ℚ (statement shape). -/
axiom absAt : ℕ → ℚ → ℚ
theorem product_formula (c : ℚ) (hc : c ≠ 0) :
    |c| * ∏ p ∈ (c.num.natAbs * c.den).primeFactors, absAt p c = 1 := by
  sorry

/-! ## Q3 — `DerivedShtukaOf` (Model II) -/

structure DerivedShtukaDatum (ℓ n k : ℕ) where
  blocks   : Fin k → ℕ
  gens     : List (Matrix (Fin n) (Fin n) ℚ)
  chis     : List ℚ
  Lgr      : (i : Fin k) → Matrix (Fin (blocks i)) (Fin (blocks i)) ℚ
  Ltot     : Matrix (Fin n) (Fin n) ℚ
  weights  : Fin k → ℤ
  splitting : Matrix (Fin n) (Fin n) ℚ
  metrics  : (i : Fin k) → Matrix (Fin (blocks i)) (Fin (blocks i)) ℚ

axiom DS1 {ℓ n k : ℕ} : DerivedShtukaDatum ℓ n k → Prop  -- graded rigidity
axiom DS2 {ℓ n k : ℕ} : DerivedShtukaDatum ℓ n k → Prop  -- integral filtered realisation
axiom DS3 {ℓ n k : ℕ} : DerivedShtukaDatum ℓ n k → Prop  -- shifted twisted duality, L = ℤ_ℓ(1)
axiom DS4 {ℓ n k : ℕ} : DerivedShtukaDatum ℓ n k → Prop  -- archimedean Hodge datum (J on odd grades)
axiom DS5 {ℓ n k : ℕ} : DerivedShtukaDatum ℓ n k → Prop  -- adelic product-formula normalisation

/-- Backward compatibility: with one graded piece, DS1 ∧ DS2 pin `Ltot = Lgr 0` up to
homothety, i.e. the `ShtukaOf` canonical lattice class. -/
theorem backward_compat {ℓ n : ℕ} (D : DerivedShtukaDatum ℓ n 1)
    (h1 : DS1 D) (h2 : DS2 D) : True := by
  trivial -- placeholder: the real statement needs the `LatticeClass` API above

/-- Independence: for each axiom there is a datum satisfying the other four. -/
theorem independent : True := by trivial -- witnessed by M1–M5 in the oracle

end Door15
