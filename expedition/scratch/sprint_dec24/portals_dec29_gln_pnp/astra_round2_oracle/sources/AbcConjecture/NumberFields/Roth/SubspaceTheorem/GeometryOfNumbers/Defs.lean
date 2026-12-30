module
public import AbcConjecture.NumberFields.Roth.SubspaceTheorem.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.RothSubspaceTheorem.Subspace
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure Sys (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def Sys.Regular (A : Sys K n) : Prop :=
  (∀ w, (A.inf w).det ≠ 0) ∧ ∀ v ∈ A.T, (A.fin v).det ≠ 0

def Sys.ofForms {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Sys K n where
  T := T
  inf w := Matrix.of fun i j => L (fI w i) j
  fin v := Matrix.of fun i j => L (fF v i) j

def IntForms {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def sSize (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def primeAbsNorm (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def lat (A : Sys K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ primeAbsNorm v ^ (-(a v i : ℤ))}

def weightedFormNorm (A : Sys K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def systemLogVolume (A : Sys K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (primeAbsNorm v)

def flag (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def IsSuccMin (A : Sys K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ lat A a ∧ lam k = weightedFormNorm A b (x k) ∧
    ∀ z ∈ lat A a, z ∉ flag x k.val → lam k ≤ weightedFormNorm A b z

def firstPts (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev Subsets (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def subsetsEquiv (n s : ℕ) : Subsets n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def rowsOf (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((subsetsEquiv n s).symm I).1.orderEmbOfFin ((subsetsEquiv n s).symm I).2

def compound {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (rowsOf n s I) (rowsOf n s J)).det

def wedge {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (rowsOf n s I a)).det

def basisOf (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def hSub (U : Submodule K (Fin n → K)) : ℝ := absLogProjectiveHeight (wedge (basisOf U))

def formWedge {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  wedge fun a => L (J a)

def rigidSpace {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {om' | ∀ J : Fin k → Fin R, formWedge L J ⬝ᵥ om = 0 → formWedge L J ⬝ᵥ om' = 0}
  add_mem' := by
    intro p q hp hq J hJ
    simp [dotProduct_add, hp J hJ, hq J hJ]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J hJ
    simp [dotProduct_smul, hp J hJ]

def IsRigid {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ rigidSpace L (wedge (basisOf T)) = Submodule.span K {wedge (basisOf T)}

end AbcNumberFields.RothSubspaceTheorem.Subspace
