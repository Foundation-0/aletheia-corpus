import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank

namespace PCurvatureTheory.Frob.Lengths
open Matrix Module
open scoped Kronecker
variable {R R' k Λ κ ν : Type} [CommRing R] [CommRing R'] [Field k] [Fintype κ] [Fintype ν] [DecidableEq ν]

def block (f : Matrix Λ (κ ⊕ κ) R) (M : Matrix ν ν R) : Matrix (Λ × ν) (κ × ν) R := f.submatrix id .inl ⊗ₖ 1 + f.submatrix id .inr ⊗ₖ M

theorem block_map (ρ : R →+* R') (f : Matrix Λ (κ ⊕ κ) R) (M : Matrix ν ν R) : (block f M).map ρ = block (f.map ρ) (M.map ρ) := by
  ext; simp [block, one_apply, apply_ite ρ]

theorem block_mulVec (f : Matrix Λ (κ ⊕ κ) R) (M : Matrix ν ν R) (x : κ × ν → R) (a : Λ) (t : ν) :
    (block f M *ᵥ x) (a, t) = ∑ l, f a (.inl l) * x (l, t) + ∑ l, f a (.inr l) * (M *ᵥ fun t => x (l, t)) t := by
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]

def jordan (n : ℕ) (d a : R) : Matrix (Fin n) (Fin n ⊕ Fin n) R :=
  of fun i => Sum.elim (fun l => if l = i then d else 0) fun l => -(if l = i then a else 0) - if l.1 = i + 1 then 1 else 0

theorem jordan_map (ρ : R →+* R') (n : ℕ) (d a : R) : (jordan n d a).map ρ = jordan n (ρ d) (ρ a) := by
  ext i (l | l) <;> simp [jordan, apply_ite ρ]

theorem rank_jordan {M B : Matrix ν ν k} (inv : M * B = 1) {d : k} (d0 : d ≠ 0) (z : k) :
    (block (jordan (Fintype.card ν + 1) d (d * z)) M).rank + B.charpoly.rootMultiplicity z = (Fintype.card ν + 1) * Fintype.card ν := by
  set n := Fintype.card ν
  set L := block (jordan (n + 1) d (d * z)) M
  let b : End k (ν → k) := d • (toLin' B - z • 1)
  let row (x : Fin (n + 1) × ν → k) (i : ℕ) : ν → k := if h : i < n + 1 then fun t => x (⟨i, h⟩, t) else 0
  have eq (x) (i : Fin (n + 1)) : (fun t => (L *ᵥ x) (i, t)) = M *ᵥ (b (row x i) - row x (i + 1)) := by
    ext t
    have : ∑ l : Fin (n + 1), (if l.1 = i + 1 then (M *ᵥ fun t => x (l, t)) t else 0) = (M *ᵥ row x (i + 1)) t := by
      simp only [row]
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨i + 1, h⟩ fun l hl => ite_eq_right fun e => hl (Fin.ext e), ite_eq_left rfl]
      · rw [Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)]; simp
    simp [L, block_mulVec, jordan, sub_mul, this, b, mulVec_sub, mulVec_smul, inv, show row x i = _ from dite_eq_left i.2]
    ring
  have ker (x) : L *ᵥ x = 0 ↔ ∀ i < n + 1, b (row x i) = row x (i + 1) := by
    have (y : ν → k) : M *ᵥ y = 0 ↔ y = 0 := ⟨fun h => by simpa [mul_eq_one_comm.1 inv] using congr(B *ᵥ $h), fun h => by simp [h]⟩
    trans ∀ i, (fun t => (L *ᵥ x) (i, t)) = 0
    · simp [funext_iff]
    · simp only [eq, this, sub_eq_zero, Fin.forall_iff]
  have pow (x : L.mulVecLin.ker) (i) (h : i ≤ n + 1) : (b ^ i) (row x 0) = row x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', End.mul_apply, ih (by omega), (ker _).1 x.2 i h]
  let e : L.mulVecLin.ker →ₗ[k] (b ^ (n + 1)).ker :=
    ⟨⟨fun x => ⟨row x 0, (pow x _ le_rfl).trans (by simp [row])⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have bij : Function.Bijective e := by
    refine ⟨fun x y h => Subtype.ext (funext fun ⟨i, t⟩ => ?_), fun y => ⟨⟨fun s => (b ^ s.1.1) y s.2, (ker _).2 fun i h => ?_⟩, rfl⟩⟩
    · simpa only [row, i.2, dite_eq_left] using congr($((pow x i i.2.le).symm.trans (congr((b ^ i.1) ($h).1).trans (pow y i i.2.le))) t)
    · simp only [row, h, dite_eq_left]
      rw [← End.mul_apply, ← pow_succ']
      split_ifs
      exacts [rfl, (show n = i by omega) ▸ y.2]
  have gen : (b ^ (n + 1)).ker = End.maxGenEigenspace (toLin' B) z := by
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, ← End.genEigenspace_eq_genEigenspace_finrank_of_le _ _ (k := n + 1) (by simp [n]),
      End.genEigenspace_nat, smul_pow, LinearMap.ker_smul _ _ (pow_ne_zero _ d0)]
  have := L.mulVecLin.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective e bij).finrank_eq, gen, LinearMap.finrank_maxGenEigenspace_eq] at this
  simpa [rank] using this

end PCurvatureTheory.Frob.Lengths
