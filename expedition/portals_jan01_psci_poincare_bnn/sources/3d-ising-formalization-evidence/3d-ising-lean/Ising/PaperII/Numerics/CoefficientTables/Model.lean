import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Consequences.Correlations.Ott
import Ising.Shared.Foundations.PressureSeries
import Ising.PaperII.ClosedForms.Criteria.Definitions
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Numerics.WalkRecursion.Definitions

/-!
# The table rows `B_n`, `n ≤ 9`, from the walk-tree recursion: TbnKModel

Part of the extension of C54 (the order-32 table equals `Bpoly n`) beyond `n = 3`. Route: the
library's walk-tree recursion (`sawT_main_trunc`, `sawT_C_eq`) evaluated at the integer
`Y = B = 2^{8N}` by a computable list model `tbnK_R`; the height bound `exAF_height` turns the
integer identity into the polynomial identity. Design (17 December 2026):
`IsingNonDFinite_data/evidence/paper2_2026_12_18/design_tableBn/PLAN.md`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ## The list model (computable) -/

/-- The code of a site, injective on the sites with all coordinates in `[-15, 15]`. -/
def tbnK_code (v : Site) : ℕ :=
  (v 0 + 16).toNat + 32 * (v 1 + 16).toNat + 1024 * (v 2 + 16).toNat

/-- The sites with all coordinates in `[-15, 15]`. -/
def tbnK_InReg (v : Site) : Prop := ∀ i, |v i| ≤ 15

/-- The code of the neighbour in direction `i` (the order of `sawT_dirs`). -/
def tbnK_nb (c : ℕ) : ℕ → ℕ
  | 0 => c + 1 | 1 => c - 1 | 2 => c + 32 | 3 => c - 32 | 4 => c + 1024 | _ => c - 1024

/-- Bit `c` of the mask `m`. -/
def tbnK_tb (m c : ℕ) : Bool := Nat.beq ((m >>> c) % 2) 1

/-- The 4-bit field number `c` of `D` (the boost of the site with code `c`). -/
def tbnK_bst (D c : ℕ) : ℕ := (D >>> (4 * c)) % 16

/-- `Σ_i a_i b_i` over the common length. -/
def tbnK_dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + tbnK_dot as bs
  | _, _ => 0

/-- Truncated product, the reversed prefix of the second factor carried along. -/
def tbnK_mulAux (a : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: bs, brev => tbnK_dot a (x :: brev) :: tbnK_mulAux a bs (x :: brev)

/-- The first `length b` coefficients of `a * b`. -/
def tbnK_mulT (a b : List ℤ) : List ℤ := tbnK_mulAux a b []

/-- `F_k = B R_k - Σ_{j=1}^{k} R_j F_{k-j}` (`rev` lists `F_{k-1}, …, F_0`). -/
def tbnK_factorAux (B : ℤ) (Rt : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | rk :: rs, rev =>
    (B * rk - tbnK_dot Rt rev) :: tbnK_factorAux B Rt rs ((B * rk - tbnK_dot Rt rev) :: rev)

/-- `(1 + B R)/(1 + R)` for `R(0) = 0`, same length as `R`. -/
def tbnK_factorL (B : ℤ) : List ℤ → List ℤ
  | [] => []
  | _ :: Rt => 1 :: tbnK_factorAux B Rt Rt [1]

/-- `I_k = -Σ_{j=1}^{k} R_j I_{k-j}`. -/
def tbnK_invAux (Rt : List ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: rs, rev => (-tbnK_dot Rt rev) :: tbnK_invAux Rt rs ((-tbnK_dot Rt rev) :: rev)

/-- `1/(1 + R)` for `R(0) = 0`, same length as `R`. -/
def tbnK_invL : List ℤ → List ℤ
  | [] => []
  | _ :: Rt => 1 :: tbnK_invAux Rt Rt [1]

/-- The fold of `sawT_step` over the directions `6 - k, …, 5` (state: boosts `D`, product
`acc`); `child` gets the mask `P` (which contains `u`), the current boosts and the neighbour. -/
def tbnK_go (B : ℤ) (child : ℕ → ℕ → ℕ → List ℤ) (u P : ℕ) : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, acc => acc
  | k + 1, D, acc => if tbnK_tb P (tbnK_nb u (5 - k)) then tbnK_go B child u P k D acc
      else tbnK_go B child u P k (D + 2 ^ (4 * tbnK_nb u (5 - k)))
        (tbnK_mulT acc (tbnK_factorL B (child P D (tbnK_nb u (5 - k)) ++ [0])))

/-- `Σ B^{d v}` over the free neighbours `v` of `u` (directions `5 - k, …, 5`). -/
def tbnK_scan2 (B : ℤ) (u P D : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if tbnK_tb P (tbnK_nb u (5 - k)) then tbnK_scan2 B u P D k
      else B ^ tbnK_bst D (tbnK_nb u (5 - k)) + tbnK_scan2 B u P D k

/-- **The list model of `sawT_Rt` at `Y = B`.** `tbnK_R B r P D u` lists the values at `Y = B` of
the coefficients of `z^0, …, z^r` of `sawT_Rt r P d u`, the removed set `P` (without `u`) and the
boosts `d` coded by the mask `P` and the fields of `D`. Budgets one and two are closed forms. -/
def tbnK_R (B : ℤ) : ℕ → ℕ → ℕ → ℕ → List ℤ
  | 0 => fun _ _ _ => [0]
  | 1 => fun _ D u => [0, B ^ tbnK_bst D u]
  | 2 => fun P D u =>
    [0, B ^ tbnK_bst D u, B ^ tbnK_bst D u * (B - 1) * tbnK_scan2 B u (P ||| 2 ^ u) D 6]
  | r + 3 => fun P D u => ((0 : ℤ) :: (tbnK_go B (tbnK_R B (r + 2)) u (P ||| 2 ^ u) 6 D
      (1 :: List.replicate (r + 3) 0)).map (fun x => B ^ tbnK_bst D u * x)).take (r + 4)

/-- The code of the origin. -/
def tbnK_org : ℕ := 16 + 32 * 16 + 1024 * 16

/-- `R/(1 + R)` from the list of `R`. -/
def tbnK_rhoOf (R : List ℤ) : List ℤ := tbnK_mulT R (tbnK_invL R)

/-- The density `R/(1 + R)` at the origin, budget `N`, at `Y = B`. -/
def tbnK_rhoL (B : ℤ) (N : ℕ) : List ℤ := tbnK_rhoOf (tbnK_R B N 0 0 tbnK_org)

/-- `Y^{3n} C_n(1/Y)` at `Y = B` from the density list. -/
def tbnK_chatL (B : ℤ) (rh : List ℤ) (n : ℕ) : ℤ :=
  ((Nat.centralBinom n / 2 : ℕ) : ℤ) * B ^ (3 * n) -
    ((List.range n).map fun j => ((Nat.choose (2 * n) (n + (j + 1)) : ℕ) : ℤ) *
      B ^ (3 * (n - (j + 1))) * rh.getD (j + 1) 0).sum

/-- `Y^{2n} P(1/Y)` at `Y = B` for the table row of `n`. -/
def tbnK_bhatL (B : ℤ) (n : ℕ) : ℤ :=
  ((List.range (2 * n + 1)).map fun k =>
    (IsingGalois.dataTable.getD (n - 1) []).getD k 0 * B ^ (2 * n - k)).sum

/-- The finite check for all `n ≤ N`, from one density list. -/
def tbnK_checkAll (B : ℤ) (N : ℕ) (rh : List ℤ) : Bool :=
  (List.range N).all fun i =>
    tbnK_chatL B rh (i + 1) == (B - 1) ^ (i + 1) * tbnK_bhatL B (i + 1)

/-! ### The table of precomputed subtrees (splitting the kernel run) -/

/-- The mask of a list of site codes (compact table keys: the kernel builds the mask). -/
def tbnK_mask (cs : List ℕ) : ℕ := cs.foldl (fun m c ↦ m ||| 2 ^ c) 0

/-- The boost fields of a list of site codes, one increment per occurrence. -/
def tbnK_fields (cs : List ℕ) : ℕ := cs.foldl (fun D c ↦ D + 2 ^ (4 * c)) 0

/-- Table lookup by `(r, P, D, u)`. -/
def tbnK_lookup (r P D u : ℕ) : List (ℕ × ℕ × ℕ × ℕ × List ℤ) → Option (List ℤ)
  | [] => none
  | (r', P', D', u', l) :: t =>
    if Nat.beq r r' && Nat.beq P P' && Nat.beq D D' && Nat.beq u u' then some l
    else tbnK_lookup r P D u t

/-- `tbnK_R` that first consults the table `tbl` (budgets `≥ 3`). -/
def tbnK_Rm (B : ℤ) (tbl : List (ℕ × ℕ × ℕ × ℕ × List ℤ)) : ℕ → ℕ → ℕ → ℕ → List ℤ
  | 0 => fun _ _ _ => [0]
  | 1 => fun _ D u => [0, B ^ tbnK_bst D u]
  | 2 => fun P D u =>
    [0, B ^ tbnK_bst D u, B ^ tbnK_bst D u * (B - 1) * tbnK_scan2 B u (P ||| 2 ^ u) D 6]
  | r + 3 => fun P D u =>
    match tbnK_lookup (r + 3) P D u tbl with
    | some l => l
    | none => ((0 : ℤ) :: (tbnK_go B (tbnK_Rm B tbl (r + 2)) u (P ||| 2 ^ u) 6 D
        (1 :: List.replicate (r + 3) 0)).map (fun x => B ^ tbnK_bst D u * x)).take (r + 4)

end Ising3D
