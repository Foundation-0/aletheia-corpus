import Ising.Shared.Foundations.Prelude

/-!
# Schur complements and the intertwining relation `B' M₁ = M₂ B` (audit entry ENp2, algebra)

`manuscript/ising_obstructions_combined.tex`, l.678-695 (proof of Lemma `aniso:ends`). For a
square matrix `L` and a set `P` of indices with complement `Q`, the Schur complement is
`B = L_PP - L_PQ L_QQ⁻¹ L_QP` (`combQA_schur`). If `L' 𝒜 = 𝒜 L` (in the manuscript
`L' = 𝒜 L 𝒜⁻¹`) and `L_QQ`, `L'_QQ` are invertible, then with

`M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP`,  `M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP`

(`combQA_schurM1`, `combQA_schurM2`) one has `B' M₁ = M₂ B` (`combQA_schur_intertwine`). The
proof is the manuscript's: for the lift `E = P - Q L_QQ⁻¹ L_QP` the `Q`-rows of `L E` vanish and
its `P`-rows are `B`; the `Q`-rows of `L' 𝒜 E = 𝒜 L E` are solved for the `Q`-part of `𝒜 E`.
The identity holds over every commutative ring and uses neither the invertibility of `𝒜` nor
any property of the transfer matrix.
-/

set_option autoImplicit false

namespace Ising3D

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The Schur complement `B = L_PP - L_PQ L_QQ⁻¹ L_QP` of `L` with respect to the indices `P`
(those satisfying `p`); `Q` is the complement. -/
noncomputable def combQA_schur (p : n → Prop) [DecidablePred p] (L : Matrix n n R) :
    Matrix {i // p i} {i // p i} R :=
  L.toBlock p p -
    L.toBlock p (fun i ↦ ¬ p i) * (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i)⁻¹ *
      L.toBlock (fun i ↦ ¬ p i) p

/-- `M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP`. -/
noncomputable def combQA_schurM1 (p : n → Prop) [DecidablePred p] (A L : Matrix n n R) :
    Matrix {i // p i} {i // p i} R :=
  A.toBlock p p -
    A.toBlock p (fun i ↦ ¬ p i) * (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i)⁻¹ *
      L.toBlock (fun i ↦ ¬ p i) p

/-- `M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP`. -/
noncomputable def combQA_schurM2 (p : n → Prop) [DecidablePred p] (A L' : Matrix n n R) :
    Matrix {i // p i} {i // p i} R :=
  A.toBlock p p -
    L'.toBlock p (fun i ↦ ¬ p i) * (L'.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i)⁻¹ *
      A.toBlock (fun i ↦ ¬ p i) p

/-- **ENp2** (l.687-695): `B' M₁ = M₂ B`. If `L' 𝒜 = 𝒜 L` and the blocks `L_QQ`, `L'_QQ` are
invertible, the Schur complements `B` of `L` and `B'` of `L'` with respect to `P` satisfy
`B' M₁ = M₂ B`, with `M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP` and `M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP`. -/
theorem combQA_schur_intertwine (p : n → Prop) [DecidablePred p] (L L' A : Matrix n n R)
    (hLA : L' * A = A * L)
    (hQ : IsUnit (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i).det)
    (hQ' : IsUnit (L'.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i).det) :
    combQA_schur p L' * combQA_schurM1 p A L = combQA_schurM2 p A L' * combQA_schur p L := by
  -- the four block equations of `L' 𝒜 = 𝒜 L`
  have h11 := congrArg (fun M : Matrix n n R ↦ M.toBlock p p) hLA
  have h12 := congrArg (fun M : Matrix n n R ↦ M.toBlock p fun i ↦ ¬ p i) hLA
  have h21 := congrArg (fun M : Matrix n n R ↦ M.toBlock (fun i ↦ ¬ p i) p) hLA
  have h22 := congrArg (fun M : Matrix n n R ↦ M.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i) hLA
  simp only [Matrix.toBlock_mul_eq_add (q := p)] at h11 h12 h21 h22
  unfold combQA_schur combQA_schurM1 combQA_schurM2
  -- abbreviations for the blocks
  generalize A.toBlock p p = a11 at *
  generalize A.toBlock p (fun i ↦ ¬ p i) = a12 at *
  generalize A.toBlock (fun i ↦ ¬ p i) p = a21 at *
  generalize A.toBlock (fun i ↦ ¬ p i) (fun i ↦ ¬ p i) = a22 at *
  generalize L.toBlock p p = l11 at *
  generalize L.toBlock p (fun i ↦ ¬ p i) = l12 at *
  generalize L.toBlock (fun i ↦ ¬ p i) p = l21 at *
  generalize L.toBlock (fun i ↦ ¬ p i) (fun i ↦ ¬ p i) = l22 at *
  generalize L'.toBlock p p = m11 at *
  generalize L'.toBlock p (fun i ↦ ¬ p i) = m12 at *
  generalize L'.toBlock (fun i ↦ ¬ p i) p = m21 at *
  generalize L'.toBlock (fun i ↦ ¬ p i) (fun i ↦ ¬ p i) = m22 at *
  -- `X = L_QQ⁻¹ L_QP` and `Y = L'_PQ (L'_QQ)⁻¹`
  obtain ⟨X, hXdef⟩ : ∃ X, X = l22⁻¹ * l21 := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = m12 * m22⁻¹ := ⟨_, rfl⟩
  have hX : l22 * X = l21 := by rw [hXdef, Matrix.mul_nonsing_inv_cancel_left _ _ hQ]
  have hY : Y * m22 = m12 := by rw [hYdef, Matrix.nonsing_inv_mul_cancel_right _ _ hQ']
  rw [Matrix.mul_assoc a12, ← hXdef, Matrix.mul_assoc l12, ← hXdef, ← hYdef]
  -- the lift: `u` and `v` are the `P`- and `Q`-parts of `𝒜 E`
  have f1 : m11 * (a11 - a12 * X) + m12 * (a21 - a22 * X) = a11 * (l11 - l12 * X) := by
    have e : m11 * (a11 - a12 * X) + m12 * (a21 - a22 * X) =
        (m11 * a11 + m12 * a21) - (m11 * a12 + m12 * a22) * X := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [e, h11, h12]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, hX]
    abel
  have f2 : m21 * (a11 - a12 * X) + m22 * (a21 - a22 * X) = a21 * (l11 - l12 * X) := by
    have e : m21 * (a11 - a12 * X) + m22 * (a21 - a22 * X) =
        (m21 * a11 + m22 * a21) - (m21 * a12 + m22 * a22) * X := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [e, h21, h22]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, hX]
    abel
  -- eliminate the `Q`-part
  have f3 : Y * (m22 * (a21 - a22 * X)) =
      Y * (a21 * (l11 - l12 * X)) - Y * (m21 * (a11 - a12 * X)) := by
    rw [← Matrix.mul_sub, ← f2, add_sub_cancel_left]
  have f4 : m12 * (a21 - a22 * X) = Y * (m22 * (a21 - a22 * X)) := by
    rw [← Matrix.mul_assoc, hY]
  have f5 : m11 * (a11 - a12 * X) =
      a11 * (l11 - l12 * X) - m12 * (a21 - a22 * X) := by
    rw [← f1, add_sub_cancel_right]
  rw [Matrix.sub_mul, Matrix.sub_mul, f5, f4, f3, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

end Ising3D
