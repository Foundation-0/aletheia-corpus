import Ising.PaperII.Automata.Frobenius.State
import Ising.PaperII.Automata.Frobenius.Galois

/-!
# Stage AP, part 4: the digit system as a Frobenius system over `F₂(z)` (tex 3119-3138, 3333)

Glue between Section 15/16 of `manuscript/cubic_ising_ams.tex` and Lemma
`mod:lem-frobenius-algebraic`: the column `B_{p,j}` of digit series (equation
`mod:eq-digit-system`), viewed in `F₂((z))^S`, solves `x = M x^{[2]}` for the matrix
`M = T_{p,0} + z T_{p,1} ∈ M_S(F₂(z))` (`cubAP_mahlerMatK`). Consequently every digit series of
every state is algebraic over `F₂(z)`, and the coordinates generate a finite separable
extension. This is the first step of the proof of Theorem `mod:galois` (4) ("apply
Lemma `mod:lem-frobenius-algebraic` to `mod:eq-digit-system` for each `0 ≤ j < p`"); with
`cubAP_embed_mem_SolSet` / `cubAP_embed_mem_NM` (`CubAPGalois.lean`) it places the digit
series in `S_M` and `N_M` after a `K`-embedding into an algebraic closure. Generic: the system
is a parameter; nothing is evaluated.
-/

set_option autoImplicit false

namespace Ising3D

open scoped Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The matrix `M = T_{p,0} + z T_{p,1} ∈ M_S(F₂(z))` of the digit system
(Theorem `mod:galois` (4), tex 3240-3243). -/
noncomputable def cubAP_mahlerMatK (δ : Fin 2 → S → S) : Matrix S S (RatFunc (ZMod 2)) :=
  cubAP_transMat δ 0 + (RatFunc.X : RatFunc (ZMod 2)) • cubAP_transMat δ 1

/-- The digit series `B_{p,s,j}` as elements of the Laurent field `F₂((z))`. -/
noncomputable def cubAP_digitLaurent {p : ℕ} (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p))
    (j : ℕ) : S → LaurentSeries (ZMod 2) :=
  fun s ↦ HahnSeries.ofPowerSeries ℤ (ZMod 2) (cubAP_digitSeries δ c j s)

/-- Row formula: `((T₀ + a T₁) v)_s = v_{δ₀ s} + a v_{δ₁ s}` over any commutative semiring. -/
theorem cubAP_transMat_add_mulVec {A : Type*} [CommSemiring A] (δ : Fin 2 → S → S) (a : A)
    (v : S → A) (s : S) :
    ((cubAP_transMat δ 0 + a • cubAP_transMat δ 1) *ᵥ v) s = v (δ 0 s) + a * v (δ 1 s) := by
  simp [Matrix.mulVec, dotProduct, cubAP_transMat, add_mul, Finset.sum_add_distrib]

omit [Fintype S] in
/-- The image of `T₀ + z T₁` in `M_S(F₂((z)))` is `T₀ + z T₁` with `z` the Laurent variable. -/
theorem cubAP_mahlerMatK_map (δ : Fin 2 → S → S) :
    (cubAP_mahlerMatK δ).map (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) =
      cubAP_transMat δ 0 +
        HahnSeries.ofPowerSeries ℤ (ZMod 2) PowerSeries.X • cubAP_transMat δ 1 := by
  ext s t
  simp only [cubAP_mahlerMatK, cubAP_transMat, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_add, map_mul, HahnSeries.ofPowerSeries_X,
    RatFunc.coe_X]
  split_ifs <;> simp

/-- **The digit system is a Frobenius system over `F₂(z)`**: in `F₂((z))^S`,
`B_{p,j} = (T_{p,0} + z T_{p,1}) B_{p,j}^{[2]}` with `T_{p,0} + z T_{p,1} ∈ M_S(F₂(z))`. -/
theorem cubAP_digitLaurent_frobenius {p : ℕ} (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p))
    (h0 : ∀ s, c (δ 0 s) = c s) (j : ℕ) :
    cubAP_digitLaurent δ c j =
      (cubAP_mahlerMatK δ).map (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) *ᵥ
        cubAP_digitLaurent δ c j ^ 2 := by
  obtain ⟨-, -, hsys, -, -⟩ := cubAP_digit_system δ c h0 j
  rw [cubAP_mahlerMatK_map]
  funext s
  rw [cubAP_transMat_add_mulVec]
  have hs := congrFun hsys s
  rw [cubAP_st_mahlerFactor_mulVec, pow_one] at hs
  simp only [cubAP_digitLaurent, Pi.pow_apply]
  conv_lhs => rw [hs]
  simp only [Pi.pow_apply, map_add, map_mul, map_pow]

/-- **Digit series are algebraic and separable** (proof of Theorem `mod:galois` (4)): every
digit series `B_{p,s,j}` is algebraic over `F₂(z)`, and the digit series of all states generate
a finite separable extension of `F₂(z)` inside `F₂((z))`. -/
theorem cubAP_digitLaurent_algebraic {p : ℕ} (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p))
    (h0 : ∀ s, c (δ 0 s) = c s) (j : ℕ) :
    (∀ s, IsAlgebraic (RatFunc (ZMod 2)) (cubAP_digitLaurent δ c j s)) ∧
    FiniteDimensional (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range (cubAP_digitLaurent δ c j))) ∧
    Algebra.IsSeparable (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range (cubAP_digitLaurent δ c j))) :=
  ⟨cubAP_frob_isAlgebraic _ _ (cubAP_digitLaurent_frobenius δ c h0 j),
    cubAP_frob_adjoin _ _ (cubAP_digitLaurent_frobenius δ c h0 j)⟩

end Ising3D
