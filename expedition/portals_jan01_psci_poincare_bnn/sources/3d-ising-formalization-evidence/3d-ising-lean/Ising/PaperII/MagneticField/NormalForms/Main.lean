import Ising.PaperII.MagneticField.NormalForms.Normal
import Ising.PaperII.MagneticField.NormalForms.Dense
import Ising.PaperII.MagneticField.NormalForms.Hat
import Ising.PaperII.MagneticField.NormalForms.Period

/-!
# Stage ExAM: reduction of the dense field inverse and the joint normal form

Entry points for `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
subsection `field:app-dense` (tex l.4062-4089), one per inventory entry:

* `exAM_main_J123`: the matrices `B_L`, `C_L`, `𝖫` and equation `field:dense-inverse`
  (tex l.4064-4072);
* `exAM_main_J124` (`exAM_rank_one`): the symbol `field:symbol`, `a(v)`, the rank-one inverse
  identity `field:rank-one`, finite propagation and the 27 windings (tex l.4073-4083);
* `exAM_main_J126`: the joint two-index normal form of the coefficients of `v^m q^k` of both
  Euler logarithmic derivatives modulo `2^p` at `L = 2m + 5` (tex l.4087-4089);
* `exAM_main_J67`: the part "local rational reduction of the nonlocal part" of the summary
  (tex l.796).

Variables: `0 = v`, `1 = q` in `R⟦v, q⟧ = MvPowerSeries (Fin 2) R`; the field stub is the label
`13`; cells are ordered lexicographically (`exAL_ckey`).
-/

set_option autoImplicit false

open Finset Matrix

namespace Ising3D

/-- **Inventory J123, equation `field:dense-inverse` (tex l.4064-4072).**
(1) The matrices: `u` is the indicator column of all field stubs, `D_s` the diagonal projection
onto them, `𝖫` has entry one on two field stubs when the row cell is later than the column
cell and zero otherwise; `B_L = A_{loc,L} - q D_s`, `C_L = B_L + q u uᵗ` and
`A_L = C_L - 2q 𝖫`, for weights in every commutative ring.
(2) All inverses exist in the formal ring `R⟦v, q⟧` (every commutative ring `R`).
(3) The exact form of the expansion over `R⟦v, q⟧`, for every `p`:
`A_L⁻¹ = ∑_{a<p} (2q)^a (C_L⁻¹𝖫)^a C_L⁻¹ + (2q)^p (C_L⁻¹𝖫)^p A_L⁻¹`.
(4) Modulo `2^p` the inverse is exactly `A_L⁻¹ = ∑_{a=0}^{p-1} (2q)^a (C_L⁻¹𝖫)^a C_L⁻¹`, an
identity of matrices over `(ℤ/2^p)⟦v, q⟧`. -/
theorem exAM_main_J123 :
    (∀ (R : Type) [CommRing R] (L : ℕ) [NeZero L] (v q : R),
      (∀ x, exAM_u R L x = if exAL_label x = 13 then 1 else 0) ∧
      exAM_Ds R L = Matrix.diagonal (exAM_u R L) ∧
      (∀ x y, exAM_Lt R L x y = if exAL_label x = 13 ∧ exAL_label y = 13 ∧
        exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x) then 1 else 0) ∧
      exAM_BL R L v q = exAL_AL R L v 0 - q • exAM_Ds R L ∧
      exAM_CL R L v q = exAM_BL R L v q + q • Matrix.vecMulVec (exAM_u R L) (exAM_u R L) ∧
      exAL_AL R L v q = exAM_CL R L v q - (2 * q) • exAM_Lt R L) ∧
    (∀ (R : Type) [CommRing R] (L : ℕ) [NeZero L],
      IsUnit (exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
        (MvPowerSeries.X 1)).det ∧
      IsUnit (exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
        (MvPowerSeries.X 1)).det ∧
      IsUnit (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))) ∧
    (∀ (R : Type) [CommRing R] (L : ℕ) [NeZero L] (p : ℕ),
      (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ =
        (∑ a ∈ range p, (2 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ a •
          (((exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *
              exAM_Lt (MvPowerSeries (Fin 2) R) L) ^ a *
            (exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
              (MvPowerSeries.X 1))⁻¹)) +
        (2 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ p •
          (((exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *
              exAM_Lt (MvPowerSeries (Fin 2) R) L) ^ p *
            (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
              (MvPowerSeries.X 1))⁻¹)) ∧
    ∀ (p L : ℕ) [NeZero L],
      (exAL_Ap p L)⁻¹ =
        ∑ a ∈ range p, (2 * MvPowerSeries.X 1 : exAM_Sp p) ^ a •
          (((exAM_CLp p L)⁻¹ * exAM_Ltp p L) ^ a * (exAM_CLp p L)⁻¹) :=
  ⟨fun R _ _ _ v q ↦ ⟨fun _ ↦ rfl, rfl, fun _ _ ↦ rfl, rfl, rfl, exAM_AL_decomp R v q⟩,
    fun R _ L _ ↦ ⟨exAM_BL_isUnit R L, exAM_CL_isUnit R L, (exAL_AL_isUnit R L).2.1⟩,
    fun R _ L _ p ↦ exAM_dense_remainder R L p, fun p L _ ↦ exAM_dense_inverse p L⟩

/-- **Inventory J124, equations `field:symbol` and `field:rank-one` (tex l.4073-4083).** Over
`R⟦v, q⟧` for every commutative ring `R`, with `a = a(v) = 𝓑(v, 0, 1)⁻¹`, `s = 13`:
(1) the symbol of `B_L` is `𝓑(v, q, X)` (periodization of the Laurent symbol), and the symbol
at `X = 1` is `𝓑(v, 0, 1) - q E_{ss}` (every commutative ring, every `v, q`);
(2) `a` is alternating, in particular `a_{ss} = 0`; the single-cell inverse after subtracting
`q E_{ss}` is `a + q a E_{ss} a`, with the `s` column and the `s` row of `a`;
(3) `B_L⁻¹ u` is constant across cells with local value `a_{αs}`, `uᵗ B_L⁻¹` has local value
`a_{sβ}`, and `uᵗ B_L⁻¹ u = 0`;
(4) the rank-one inverse identity
`(C_L⁻¹)_{(r,α),(t,β)} = (B_L⁻¹)_{(r,α),(t,β)} - q a_{αs}(v) a_{sβ}(v)`;
(5) finite propagation: the local Green coefficient at `v`-degree `ν` vanishes for
displacements of `ℓ¹` norm larger than `ν`, and the coefficient of `v^ν q^κ` of an entry of
`B_L⁻¹` (over `ℤ`) is the finite sum of the local Green coefficients over the windings;
(6) for `L = 2m + 5` and `ν ≤ m` only the 27 windings `w ∈ {-1, 0, 1}³` contribute;
(7) multiplication of the thermal variable by `X₁X₂X₃` makes the symbol polynomial, and the
inverse `Ĝ` of the polynomial symbol `𝓑̂` and the onsite matrix have ordinary rational
coefficient arrays: adjugate entries over a determinant of constant term one. -/
theorem exAM_rank_one :
    (∀ (R : Type) [CommRing R] (L : ℕ) [NeZero L] (v q : R),
      (∀ x y : exAL_Vtx L, exAM_BL R L v q x y =
        Finsupp.mapDomain (cubAK_pd_red L)
          (exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q)
            (exAL_label x) (exAL_label y)).coeff (exAL_site y - exAL_site x)) ∧
      ∀ α β : Fin 22,
        ((exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q)
          α β).coeff.sum fun _ c ↦ c) = (exAM_B1 R v - q • exAM_Ess R) α β) ∧
    (∀ (R : Type) [CommRing R],
      IsUnit (exAM_B1 (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0)).det ∧
      cubAI_IsAlt (exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0)) ∧
      exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) 13 13 = 0 ∧
      (exAM_B1 (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) -
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) •
            exAM_Ess (MvPowerSeries (Fin 2) R))⁻¹ =
        exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) +
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) •
            (exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) *
              exAM_Ess (MvPowerSeries (Fin 2) R) *
              exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0)) ∧
      (∀ α, (exAM_B1 (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) -
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) •
            exAM_Ess (MvPowerSeries (Fin 2) R))⁻¹ α 13 =
        exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) α 13) ∧
      ∀ β, (exAM_B1 (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) -
          (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) •
            exAM_Ess (MvPowerSeries (Fin 2) R))⁻¹ 13 β =
        exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) 13 β) ∧
    (∀ (R : Type) [CommRing R] (L : ℕ) [NeZero L],
      ((exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *ᵥ
          exAM_u _ L =
        fun x ↦ exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) (exAL_label x) 13) ∧
      (exAM_u _ L ᵥ*
          (exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ =
        fun y ↦ exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) 13 (exAL_label y)) ∧
      exAM_u _ L ⬝ᵥ
          ((exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *ᵥ
            exAM_u _ L) = 0 ∧
      ∀ x y : exAL_Vtx L,
        (exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ x y =
          (exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ x y -
            MvPowerSeries.X 1 *
              exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) (exAL_label x) 13 *
              exAM_a (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0) 13 (exAL_label y)) ∧
    ((∀ (α β : Fin 22) (ν κ : ℕ) (r : Fin 3 → ℤ), (ν : ℤ) < ∑ i, |r i| →
        exAM_gam α β ν κ r = 0) ∧
      ∀ (L : ℕ) [NeZero L] (u t : InfraSite L) (α β : Fin 22) (ν κ : ℕ),
        (Function.support fun w : Fin 3 → ℤ ↦
          exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i)).Finite ∧
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
            ((exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹
              (exAL_cell L u α) (exAL_cell L t β)) =
          ∑ᶠ w : Fin 3 → ℤ,
            exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i)) ∧
    (∀ (m ν : ℕ), ν ≤ m → ∀ (L : ℕ) [NeZero L], L = 2 * m + 5 →
      ∀ (u t : InfraSite L) (α β : Fin 22) (κ : ℕ),
        (∀ w : Fin 3 → ℤ, (∃ i, 2 ≤ |w i|) →
          exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) = 0) ∧
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
            ((exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹
              (exAL_cell L u α) (exAL_cell L t β)) =
          ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
            exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i)) ∧
    (exAM_Bhat.map exAM_hatHom =
        exAM_symbol (MvPolynomial (Fin 2) ℤ)
          (AddMonoidAlgebra.single (fun _ ↦ 1) (MvPolynomial.X 0))
          (AddMonoidAlgebra.single 0 (MvPolynomial.X 1)) ∧
      (exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom * exAM_Ghat = 1 ∧
        exAM_Ghat * exAM_Bhat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1) ∧
      (exAM_B1hat.map MvPolynomial.coeToMvPowerSeries.ringHom * exAM_ahat = 1 ∧
        exAM_ahat * exAM_B1hat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1) ∧
      ∀ lab : exAM_Lab, MvPolynomial.constantCoeff (exAM_den lab) = 1 ∧
        exAM_series lab = (exAM_num lab : MvPowerSeries (Fin 5) ℤ) *
          MvPowerSeries.invOfUnit (exAM_den lab : MvPowerSeries (Fin 5) ℤ) 1) := by
  refine ⟨fun R _ L _ v q ↦ ⟨exAM_BL_symbol R v q, exAM_symbol_one R v q⟩, fun R _ ↦ ?_,
    fun R _ L _ ↦ ?_, ⟨exAM_gam_eq_zero, fun L _ ↦ exAM_BL_inv_coeff L⟩,
    fun m ν hν L _ hL u t α β κ ↦
      ⟨fun w hw ↦ exAM_windings m ν hν L hL u t α β κ w hw,
        exAM_BL_inv_coeff_box m ν hν L hL u t α β κ⟩,
    exAM_Bhat_symbol, exAM_Ghat_inv, exAM_ahat_inv,
    fun lab ↦ ⟨exAM_constantCoeff_den lab, exAM_series_eq lab⟩⟩
  · have h1 := exAM_B1_isUnit R
    obtain ⟨-, h3, h4, h5⟩ := exAM_single_cell _ (MvPowerSeries.X 0)
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) h1
    exact ⟨h1, exAM_a_isAlt _ _ h1, exAM_a_ss _ _ h1, h3, h4, h5⟩
  · have h1 := exAM_B1_isUnit R
    have hB := exAM_BL_isUnit R L
    obtain ⟨h2, h3, h4⟩ := exAM_BL_inv_u _ (MvPowerSeries.X 0)
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) h1 hB
    exact ⟨h2, h3, h4, (exAM_rank_one_gen _ (MvPowerSeries.X 0)
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) h1 hB).2⟩

/-- Inventory J124 (alias of `exAM_rank_one`). -/
alias exAM_main_J124 := exAM_rank_one

/-- **Inventory J126 (normal form), tex l.4087-4089: the joint two-index normal form of the
field logarithmic derivatives modulo `2^p`.** Fix `p`. For each Euler derivative
`𝒟 = x_i ∂_{x_i}` (`i = 0`: `v∂_v`, `i = 1`: `q∂_q`) there is an explicit finite list
`exAM_terms p i` of terms, depending on `p` and `i` only; each term `T` carries a coefficient
`T.coef ∈ ℤ/2^p` (sign times multiplicity), an affine relation `T.rel` in `(m, k, x)` and
`T.g` rational arrays `ĝ_{T.lab a}` evaluated at the affine arguments `T.arg a`, such that:
(1) for all `(m, k)`, with `L = 2m + 5`, the residue modulo `2^p` of the coefficient of
`v^m q^k` of the integral series `𝒟P_L/P_L` (whose image over `ℚ` is `𝒟 log P_L`) is
`∑_T ∑_{x : (m,k,x) ∈ S_T} coef_T ∏_a ĝ_{lab a}(arg_a(m, k, x))`, the sums being the bounded
affine sums with two retained indices of stage ExAD;
(2) on every fibre the summed variables are at most `4 (1 + m + k)` and the array arguments at
most `9 (1 + m + k)` (and the arrays vanish at negative arguments);
(3) on `ℕ⁵` every array is the coefficient array modulo `2^p` of a rational series
`num / den` with `den(0) = 1` (stage AL's `cubAL_ratArray`), with the degree bounds
`deg_v ≤ 22, 21` and `≤ 44, 42` in the other variables;
(4) `L = 2m + 5` is a unit modulo `2^p`, and if the integer `c` is the normalised coefficient,
`c L³ = [v^m q^k] 𝒟P_L/P_L`, then `c ≡ nf · (L⁻¹)³`. -/
theorem exAM_main_J126 (p : ℕ) (i : Fin 2) :
    (∀ n : Fin 2 → ℕ,
      ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
          (exAL_logderZ (2 * n 0 + 5) i) : ℤ) : ZMod (2 ^ p)) =
        ((exAM_terms p i).map fun T ↦
          exAD_affSum (b := 2) T.rel (fun z ↦ T.coef * ∏ a,
            ((exAM_ghat (T.lab a) fun j ↦ cubAM_formEval (T.arg a j) z : ℤ) : ZMod (2 ^ p)))
            n).sum) ∧
    (∀ T ∈ exAM_terms p i, ∀ (n : Fin 2 → ℕ) (x : Fin T.d → ℕ),
      cubAM_Holds T.rel (Fin.append n x) →
        (∀ j, x j ≤ 4 * (1 + ∑ t, n t)) ∧
          ∀ a j, cubAM_formEval (T.arg a j) (Fin.append n x) ≤ 9 * (1 + ∑ t, (n t : ℤ))) ∧
    (∀ (lab : exAM_Lab) (y : Fin 5 → ℤ), (∃ j, y j < 0) → exAM_ghat lab y = 0) ∧
    (∀ (lab : exAM_Lab),
      MvPolynomial.constantCoeff (exAM_den lab) = 1 ∧
      (∀ y : Fin 5 → ℕ, ((exAM_ghat lab fun j ↦ (y j : ℤ) : ℤ) : ZMod (2 ^ p)) =
        cubAL_ratArray (exAM_num lab) (exAM_den lab) p y) ∧
      (MvPolynomial.degreeOf 0 (exAM_den lab) ≤ 22 ∧
        ∀ j : Fin 5, j ≠ 0 → MvPolynomial.degreeOf j (exAM_den lab) ≤ 44) ∧
      MvPolynomial.degreeOf 0 (exAM_num lab) ≤ 21 ∧
        ∀ j : Fin 5, j ≠ 0 → MvPolynomial.degreeOf j (exAM_num lab) ≤ 42) ∧
    (∀ m : ℕ, IsUnit ((2 * m + 5 : ℕ) : ZMod (2 ^ p))) ∧
    ∀ (n : Fin 2 → ℕ) (c : ℤ),
      c * ((2 * n 0 + 5 : ℕ) : ℤ) ^ 3 =
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
            (exAL_logderZ (2 * n 0 + 5) i) →
        (c : ZMod (2 ^ p)) = exAM_nf p i n * (((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p))⁻¹) ^ 3 := by
  refine ⟨fun n ↦ exAM_normal_form p i n, fun T hT ↦ exAM_terms_WF p i T hT, ?_,
    fun lab ↦ ⟨exAM_constantCoeff_den lab, exAM_ghat_ratArray lab p, exAM_degreeOf_den lab,
      exAM_degreeOf_num lab⟩,
    exAM_isUnit_L p, fun n c hc ↦ exAM_normal_form_normalised p i n c hc⟩
  rintro lab y ⟨j, hj⟩
  have h : ¬ ∀ j, 0 ≤ y j := fun h ↦ absurd (h j) (not_le.mpr hj)
  simp only [exAM_ghat, h, ↓reduceIte]

/-- **Inventory J67 (rest), tex l.796: local rational reduction of the nonlocal part.** Modulo
`2^p` every entry of the dense inverse `A_L⁻¹` is a finite sum, over at most `p - 1`
lower-triangular insertions (two field cells and a lexicographic comparison each) and the
choices of rank-one links, of `2^a (-1)^{|c|} q^{a+|c|}` times a product of entries of the
local inverse `B_L⁻¹` and of cell-independent onsite terms `a_{αs}(v) a_{sβ}(v)`; the entries
of `B_L⁻¹` are periodizations of an ordinary rational coefficient array over 27 windings (for
`L = 2m + 5`, thermal degree at most `m`), and the onsite entries are coefficients of a
rational array. (The seventh port, the removal of the double-factorial multiplicity and the
linear bounds in `p` on the selected correction edges are `exAL_main_J67`.) -/
theorem exAM_main_J67 (p : ℕ) :
    (∀ (L : ℕ) [NeZero L] (x y : exAL_Vtx L),
      (exAL_Ap p L)⁻¹ x y =
        ∑ ac ∈ (range p).sigma (fun a ↦ (univ : Finset (Finset (Fin (a + 1))))),
          ∑ z ∈ exAM_insSet L ac.1,
            MvPowerSeries.C ((2 : ZMod (2 ^ p)) ^ ac.1 * (-1) ^ ac.2.card) *
              MvPowerSeries.X 1 ^ (ac.1 + ac.2.card) *
              ∏ j : Fin (ac.1 + 1), exAM_link p L (decide (j ∈ ac.2))
                (exAM_chainSrc x z j) (exAM_chainDst y z j)) ∧
    (∀ (m ν : ℕ), ν ≤ m → ∀ (L : ℕ) [NeZero L], L = 2 * m + 5 →
      ∀ (u t : InfraSite L) (α β : Fin 22) (κ : ℕ),
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
            ((exAM_BLp p L)⁻¹ (exAL_cell L u α) (exAL_cell L t β)) =
          ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
            ((exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) : ℤ) :
              ZMod (2 ^ p))) ∧
    (∀ (α β : Fin 22) (ν κ : ℕ),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ]) (exAM_ap p α β) =
        ((exAM_ghat (.inr (α, β)) (Fin.cons (ν : ℤ) (Fin.cons (κ : ℤ) fun _ ↦ 0)) : ℤ) :
          ZMod (2 ^ p))) ∧
    ∀ (lab : exAM_Lab) (y : Fin 5 → ℕ),
      ((exAM_ghat lab fun j ↦ (y j : ℤ) : ℤ) : ZMod (2 ^ p)) =
        cubAL_ratArray (exAM_num lab) (exAM_den lab) p y :=
  ⟨fun L _ x y ↦ exAM_entry_expand p L x y,
    fun m ν hν L _ hL u t α β κ ↦ exAM_BLp_inv_coeff_box p m ν hν L hL u t α β κ,
    fun α β ν κ ↦ exAM_ap_coeff p α β ν κ, fun lab y ↦ exAM_ghat_ratArray lab p y⟩

end Ising3D
