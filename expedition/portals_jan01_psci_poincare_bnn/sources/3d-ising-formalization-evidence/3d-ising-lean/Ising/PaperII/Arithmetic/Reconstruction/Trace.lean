import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclo
import Ising.PaperII.Arithmetic.Reconstruction.Proj

set_option autoImplicit false

/-!
# Paper II, stage P2L: the Galois balance identity (Appendix B.5, Theorem `thm:balance`)

Source: `appendices/B-integer-reconstruction.tex`, l.550-683, of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2L_cycTrace d a = Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹))`, in the model `CyclotomicField d ℚ`;
  `p2L_trace_orbit` (general element), `p2L_cycTrace_sum`;
  `p2L_trace_eq_sum`: the trace of a Laurent expression in `ζ_d` is the sum over the primitive
  `d`-th roots of unity; `p2L_cycTrace_eq`: the model and the chosen root are immaterial;
* the proof of `thm:balance`: `p2L_sum_mul_pow`, `p2L_geom_vanish`, `p2L_inner_sum`,
  `p2L_inner_sum_zero`, `p2L_bal_double_sum`, `p2L_bal_root_sum`, `p2L_orbit_sum`;
* **Theorem `thm:balance`**: `p2L_baltrace` (eq:baltrace), `p2L_balcoeff` (eq:balcoeff),
  `p2L_balance` (both);
* powers of two: `p2L_inv_one_sub`, `p2L_trace_pow`, `p2L_bittrace` (eq:bittrace; any
  model of `ℚ(ζ_d)`: `p2L_bittrace_model`),
  `p2L_digit_sign`, `p2L_bal_digits`, `p2L_bal_ends`;
* the Ising coefficients: `p2L_zeta_pow_round`, `p2L_balcoeff_lattice`.
-/

open Polynomial

namespace Ising3D

/-! ### Traces of the cyclotomic fields -/

/-- `Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹))` for `a ∈ ℤ`, computed in the model `CyclotomicField d ℚ` with
its chosen primitive `d`-th root of unity; the value `0` is used for `d = 0`. Any other model and
any other primitive root give the same number (`p2L_cycTrace_eq`). (For `d = 1` the denominator
vanishes and the value is `0`; the paper uses `d > 1`.) -/
noncomputable def p2L_cycTrace (d : ℕ) (a : ℤ) : ℚ :=
  if h : d = 0 then 0 else
    haveI : NeZero d := ⟨h⟩
    Algebra.trace ℚ (CyclotomicField d ℚ) (p2A_zetaQ d ^ a / (1 - (p2A_zetaQ d)⁻¹))

/-- The primitive `d`-th roots of unity are the powers `ζ^a`, `a ∈ (ℤ/d)^×` (additive form of
`p2B_prod_units`). -/
theorem p2L_sum_units {M : Type*} [CommRing M] [IsDomain M] {A : Type*} [AddCommMonoid A] {d : ℕ}
    [NeZero d] {ζ : M} (hζ : IsPrimitiveRoot ζ d) (F : M → A) :
    ∑ a : (ZMod d)ˣ, F (ζ ^ (a : ZMod d).val) = ∑ η ∈ primitiveRoots d M, F η :=
  p2B_prod_units (A := Multiplicative A) hζ F

/-- The trace of an element `x` of `ℚ(ζ_d)` in a field `F ⊇ ℚ` with a primitive `d`-th root of
unity: if every embedding `φ` of `L = ℚ(ζ_d)` in `F` sends `x` to `g(φ(ζ))`, then
`Tr_{L/ℚ}(x) = Σ_μ g(μ)` over the primitive `d`-th roots of unity `μ ∈ F`. -/
theorem p2L_trace_orbit {d : ℕ} [NeZero d] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {d} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ d) {F : Type*} [Field F]
    [Algebra ℚ F] {η : F} (hη : IsPrimitiveRoot η d) (x : L) (g : F → F)
    (hg : ∀ φ : L →ₐ[ℚ] F, φ x = g (φ ζ)) :
    algebraMap ℚ F (Algebra.trace ℚ L x) = ∑ μ ∈ primitiveRoots d F, g μ := by
  have hd : 0 < d := NeZero.pos d
  have hirr : Irreducible (cyclotomic d ℚ) := cyclotomic.irreducible_rat hd
  have hfd : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {d} ℚ L
  have hgal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {d} ℚ L
  let φ : L →ₐ[ℚ] F := (hζ.embeddingsEquivPrimitiveRoots F hirr).symm
    ⟨η, (mem_primitiveRoots hd).2 hη⟩
  have hφ : IsPrimitiveRoot (φ ζ) d := hζ.map_of_injective φ.injective
  rw [← φ.commutes, trace_eq_sum_automorphisms, map_sum, ← p2L_sum_units hφ g]
  refine Fintype.sum_equiv (IsCyclotomicExtension.autEquivPow L hirr).toEquiv _ _ fun σ ↦ ?_
  have h1 := hg (φ.comp σ.toAlgHom)
  have h2 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr σ hζ.pow_eq_one
  change φ (σ x) = g (φ (σ ζ)) at h1
  rw [h1, h2, map_pow]
  rfl

/-- **The trace as a sum over the Galois orbit of `ζ_d`** ("the primitive `d`-th roots […] form the
Galois orbit of `ζ_d` over `ℚ`", l.605-607). For a cyclotomic extension `L` of `ℚ` of order `d`, a
primitive `d`-th root of unity `ζ ∈ L`, a field `F ⊇ ℚ` containing a primitive `d`-th root of unity
and `a ∈ ℤ`: in `F`, `Tr_{L/ℚ}(ζ^a/(1 - ζ⁻¹)) = Σ_μ μ^a/(1 - μ⁻¹)` and `Tr_{L/ℚ}(ζ^a) = Σ_μ μ^a`,
`μ` running over the primitive `d`-th roots of unity of `F`. -/
theorem p2L_trace_eq_sum {d : ℕ} [NeZero d] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {d} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ d) {F : Type*} [Field F]
    [Algebra ℚ F] {η : F} (hη : IsPrimitiveRoot η d) (a : ℤ) :
    algebraMap ℚ F (Algebra.trace ℚ L (ζ ^ a / (1 - ζ⁻¹))) =
        ∑ μ ∈ primitiveRoots d F, μ ^ a / (1 - μ⁻¹) ∧
      algebraMap ℚ F (Algebra.trace ℚ L (ζ ^ a)) = ∑ μ ∈ primitiveRoots d F, μ ^ a := by
  constructor
  · refine p2L_trace_orbit hζ hη _ (fun z ↦ z ^ a / (1 - z⁻¹)) fun φ ↦ ?_
    rw [map_div₀, map_zpow₀, map_sub, map_one, map_inv₀]
  · exact p2L_trace_orbit hζ hη _ (fun z ↦ z ^ a) fun φ ↦ map_zpow₀ φ ζ a

/-- `Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹)) = Σ_μ μ^a/(1 - μ⁻¹)` over the primitive `d`-th roots of unity
of any field `F ⊇ ℚ` that contains one. -/
theorem p2L_cycTrace_sum {d : ℕ} [NeZero d] {F : Type*} [Field F] [Algebra ℚ F] {η : F}
    (hη : IsPrimitiveRoot η d) (a : ℤ) :
    algebraMap ℚ F (p2L_cycTrace d a) = ∑ μ ∈ primitiveRoots d F, μ ^ a / (1 - μ⁻¹) := by
  have hcyc : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) := by
    convert CyclotomicField.isCyclotomicExtension d ℚ
    exact Subsingleton.elim _ _
  simp only [p2L_cycTrace, NeZero.ne d, ↓reduceDIte]
  exact (p2L_trace_eq_sum (p2A_zetaQ_spec d) hη a).1

/-- The trace `Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹))` does not depend on the model `L` of `ℚ(ζ_d)` nor on
the primitive root. -/
theorem p2L_cycTrace_eq {d : ℕ} [NeZero d] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {d} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ d) (a : ℤ) :
    Algebra.trace ℚ L (ζ ^ a / (1 - ζ⁻¹)) = p2L_cycTrace d a := by
  apply (algebraMap ℚ L).injective
  rw [(p2L_trace_eq_sum hζ hζ a).1, p2L_cycTrace_sum hζ a]

/-- `ζ_d^a` depends only on `a` modulo `d`, and so does `Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹))`
("the exponent in (eq:balcoeff) is taken modulo `2^j`", l.667-668). -/
theorem p2L_cycTrace_congr (d : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD d]) :
    p2L_cycTrace d a = p2L_cycTrace d b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [p2L_cycTrace]
  · have hne : NeZero d := ⟨hd.ne'⟩
    simp only [p2L_cycTrace, hd.ne', ↓reduceDIte]
    rw [(p2L_zpow_eq_iff hd (p2A_zetaQ_spec d) a b).2 h]

/-! ### The proof of `thm:balance` -/

section steps

variable {K : Type*} [Field K]

/-- **Derivative of the finite geometric sum** (l.583-589), before specialisation to a root of
unity: for `q ≠ 1`,
`Σ_{ℓ=0}^{R-1} ℓ q^ℓ = -R q^R/(1 - q) + q (1 - q^R)/(1 - q)²`. -/
theorem p2L_sum_mul_pow (R : ℕ) (q : K) (hq : q ≠ 1) :
    ∑ l ∈ Finset.range R, (l : K) * q ^ l =
      -((R : K) * q ^ R / (1 - q)) + q * (1 - q ^ R) / (1 - q) ^ 2 := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.2 hq.symm
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

/-- For `q^R = 1`, `q ≠ 1` (l.590-594): `Σ_{ℓ<R} q^ℓ = 0` and `Σ_{ℓ<R} ℓ q^ℓ = -R/(1 - q)`. -/
theorem p2L_geom_vanish (R : ℕ) (q : K) (hq : q ≠ 1) (hqR : q ^ R = 1) :
    ∑ l ∈ Finset.range R, q ^ l = 0 ∧
      ∑ l ∈ Finset.range R, (l : K) * q ^ l = -((R : K) / (1 - q)) := by
  constructor
  · have h1 : (q - 1) * ∑ l ∈ Finset.range R, q ^ l = 0 := by rw [mul_geom_sum, hqR, sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hq)
  · rw [p2L_sum_mul_pow R q hq, hqR]
    simp

/-- "Substitution of `a = ℓ - R/2`" (l.576): for even `R`, the sum over `-R/2 ≤ a < R/2` is the sum
over `0 ≤ ℓ < R`. -/
theorem p2L_sum_Ico {A : Type*} [AddCommMonoid A] {R : ℕ} (he : Even R) (f : ℤ → A) :
    ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), f a =
      ∑ l ∈ Finset.range R, f ((l : ℤ) - (R : ℤ) / 2) := by
  have h2 : 2 * ((R : ℤ) / 2) = R := by
    obtain ⟨m, rfl⟩ := he
    omega
  refine Finset.sum_nbij' (fun a ↦ (a + (R : ℤ) / 2).toNat) (fun l ↦ (l : ℤ) - (R : ℤ) / 2)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range]
    omega
  · intro l hl
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Ico]
    omega
  · intro a ha
    rw [Finset.mem_Ico] at ha
    omega
  · intro l hl
    omega
  · intro a ha
    rw [Finset.mem_Ico] at ha
    congr 1
    omega

/-- **The inner sum for `1 ≤ j < R`** (l.575-599). For even `R`, a primitive `R`-th root of unity
`ζ` and `q = ζ^{-j}`:
`R⁻¹ Σ_{a=-R/2}^{R/2-1} a ζ^{-ja} = (ζ^{jR/2}/R)(Σ_{ℓ<R} ℓ q^ℓ - (R/2) Σ_{ℓ<R} q^ℓ)
= -ζ^{jR/2}/(1 - ζ^{-j})`. -/
theorem p2L_inner_sum {R : ℕ} (he : Even R) {ζ : K} (hζ : IsPrimitiveRoot ζ R) (j : ℕ)
    (hj : 1 ≤ j) (hjR : j < R) :
    (R : K)⁻¹ * ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) * ζ ^ (-(j : ℤ) * a) =
        ζ ^ (j * (R / 2)) / (R : K) * (∑ l ∈ Finset.range R, (l : K) * (ζ ^ (-(j : ℤ))) ^ l -
          (R : K) / 2 * ∑ l ∈ Finset.range R, (ζ ^ (-(j : ℤ))) ^ l) ∧
      (R : K)⁻¹ * ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) * ζ ^ (-(j : ℤ) * a) =
        -(ζ ^ (j * (R / 2)) / (1 - ζ ^ (-(j : ℤ)))) := by
  have hR : 0 < R := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  have hne : NeZero R := ⟨hR.ne'⟩
  have hRK : (R : K) ≠ 0 := (hζ.neZero').ne
  obtain ⟨m, hm⟩ := he
  have hm2 : R / 2 = m := by omega
  have hm2z : (R : ℤ) / 2 = m := by omega
  have hRm : (R : K) = 2 * m := by
    rw [hm]
    push_cast
    ring
  have h20 : (2 : K) ≠ 0 := fun h ↦ hRK (by rw [hRm, h, zero_mul])
  set q : K := ζ ^ (-(j : ℤ)) with hq
  have h1 : (R : K)⁻¹ * ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2),
      (a : K) * ζ ^ (-(j : ℤ) * a) =
      ζ ^ (j * (R / 2)) / (R : K) * (∑ l ∈ Finset.range R, (l : K) * q ^ l -
          (R : K) / 2 * ∑ l ∈ Finset.range R, q ^ l) := by
    rw [p2L_sum_Ico ⟨m, hm⟩, div_eq_inv_mul, mul_assoc]
    congr 1
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h3 : ζ ^ (-(j : ℤ) * ((l : ℤ) - (R : ℤ) / 2)) = ζ ^ (j * (R / 2)) * q ^ l := by
      rw [hq, ← zpow_natCast ζ, ← zpow_natCast (ζ ^ (-(j : ℤ))), ← zpow_mul, ← zpow_add₀ hζ0]
      congr 1
      rw [hm2, hm2z]
      push_cast
      ring
    have h4 : (R : K) / 2 = m := by
      rw [hRm]
      field_simp
    rw [h3, h4, hm2z]
    push_cast
    ring
  have hq1 : q ≠ 1 := by
    intro h
    have h3 : ζ ^ (-(j : ℤ)) = ζ ^ (0 : ℤ) := by rw [← hq, h, zpow_zero]
    have h4 := Int.modEq_iff_dvd.1 ((p2L_zpow_eq_iff hR hζ _ _).1 h3)
    rw [zero_sub, neg_neg] at h4
    exact absurd (Nat.le_of_dvd hj (by exact_mod_cast h4)) (by omega)
  have hqR : q ^ R = 1 := by
    rw [hq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
      one_zpow]
  obtain ⟨h5, h6⟩ := p2L_geom_vanish R q hq1 hqR
  refine ⟨h1, ?_⟩
  rw [h1, h5, h6]
  field_simp
  ring

/-- **The term `j = 0`** (l.573-574): "the terms with opposite `a` cancel in pairs, leaving `-R/2`
unpaired. Its contribution after division by `R` is `-1/2`", for even `R > 0` in characteristic
zero. -/
theorem p2L_inner_sum_zero [CharZero K] {R : ℕ} (hR : 0 < R) (he : Even R) :
    ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) = -((R : K) / 2) ∧
      (R : K)⁻¹ * ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) = -(1 / 2) := by
  have hRK : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  obtain ⟨m, hm⟩ := he
  have hm2z : (R : ℤ) / 2 = m := by omega
  have h1 : ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) = -((R : K) / 2) := by
    rw [p2L_sum_Ico ⟨m, hm⟩, hm2z]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (∑ l ∈ Finset.range R, (l : K)) * 2 = R * (R - 1) := by
      have h3 := Finset.sum_range_id_mul_two R
      have h4 := congrArg (Nat.cast : ℕ → K) h3
      push_cast [Nat.cast_sub (show 1 ≤ R by omega)] at h4
      exact h4
    have h5 : (R : K) = 2 * m := by
      rw [hm]
      push_cast
      ring
    have h6 : ∑ l ∈ Finset.range R, (l : K) = R * (R - 1) / 2 := by
      rw [← h2]
      field_simp
    rw [h6, h5]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- **First display of the proof of `thm:balance`** (l.569-572): for even `R > 0`, a primitive
`R`-th root of unity `ζ` and `r ∈ ℤ`,
`bal_R(r) = R⁻¹ Σ_{j=0}^{R-1} Σ_{a=-R/2}^{R/2-1} a ζ^{j(r-a)}`. -/
theorem p2L_bal_double_sum {R : ℕ} (hR : 0 < R) (he : Even R) {ζ : K}
    (hζ : IsPrimitiveRoot ζ R) (r : ℤ) :
    (exAA_bal R r : K) = (R : K)⁻¹ * ∑ j ∈ Finset.range R,
      ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), (a : K) * ζ ^ ((j : ℤ) * (r - a)) := by
  have hne : NeZero R := ⟨hR.ne'⟩
  have hRK : (R : K) ≠ 0 := (hζ.neZero').ne
  have hb := (p2L_exponents hR he r (exAA_bal R r)).2 rfl
  have h1 : ∀ a : ℤ, ∑ j ∈ Finset.range R, (a : K) * ζ ^ ((j : ℤ) * (r - a)) =
      if a ≡ r [ZMOD R] then (a : K) * R else 0 := by
    intro a
    have h2 := p2A_root_sum hζ (r - a)
    have h3 : ∀ j : ℕ, ζ ^ ((j : ℤ) * (r - a)) = (ζ ^ j) ^ (r - a) := fun j ↦ by
      rw [zpow_mul, zpow_natCast]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ h3 j, h2]
    by_cases h : a ≡ r [ZMOD R]
    · simp only [h, Int.modEq_iff_dvd.1 h, ↓reduceIte]
    · have h4 : ¬(R : ℤ) ∣ r - a := fun h5 ↦ h (Int.modEq_iff_dvd.2 h5)
      simp only [h, h4, ↓reduceIte, mul_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ h1 a,
    Finset.sum_eq_single (exAA_bal R r)]
  · simp only [hb.2, ↓reduceIte]
    field_simp
  · intro a ha hne
    have h : ¬a ≡ r [ZMOD R] := fun h ↦ hne ((p2L_exponents hR he r a).1 ⟨ha, h⟩)
    simp only [h, ↓reduceIte]
  · exact fun h ↦ absurd hb.1 h

/-- **The sum over all nontrivial `R`-th roots of unity** (l.600-604): for even `R > 0`, a primitive
`R`-th root of unity `ζ` of a field of characteristic zero and `r ∈ ℤ`,
`bal_R(r) = -1/2 - Σ_{j=1}^{R-1} ζ^{j(r+R/2)}/(1 - ζ^{-j})`. -/
theorem p2L_bal_root_sum [CharZero K] {R : ℕ} (hR : 0 < R) (he : Even R) {ζ : K}
    (hζ : IsPrimitiveRoot ζ R) (r : ℤ) :
    (exAA_bal R r : K) = -(1 / 2) - ∑ j ∈ Finset.Ico 1 R,
      ζ ^ ((j : ℤ) * (r + (R : ℤ) / 2)) / (1 - ζ ^ (-(j : ℤ))) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  have hm2 : ((R / 2 : ℕ) : ℤ) = (R : ℤ) / 2 := by push_cast; rfl
  rw [p2L_bal_double_sum hR he hζ r, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hR,
    mul_add, zero_add, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum (Finset.Ico 1 R)]
  congr 1
  · rw [← (p2L_inner_sum_zero (K := K) hR he).2]
    simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have h1 := (p2L_inner_sum he hζ j hj.1 hj.2).2
    have h2 : ∀ a : ℤ, (a : K) * ζ ^ ((j : ℤ) * (r - a)) =
        ζ ^ ((j : ℤ) * r) * ((a : K) * ζ ^ (-(j : ℤ) * a)) := by
      intro a
      rw [show (j : ℤ) * (r - a) = (j : ℤ) * r + -(j : ℤ) * a by ring, zpow_add₀ hζ0]
      ring
    rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← Finset.mul_sum, mul_left_comm, h1, mul_add,
      zpow_add₀ hζ0, ← hm2, ← Nat.cast_mul, zpow_natCast ζ (j * (R / 2))]
    ring

/-- **Grouping by the exact order** (l.605-613): for `R > 0`, a divisor `d > 1` of `R`, a primitive
`R`-th root of unity `ζ` of a field `K ⊇ ℚ` and `a ∈ ℤ` (the paper: `a = r + R/2`),
`Σ_{1 ≤ j < R, ord(ζ^j) = d} ζ^{ja}/(1 - ζ^{-j}) = Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a/(1 - ζ_d⁻¹))`. -/
theorem p2L_orbit_sum [Algebra ℚ K] {R : ℕ} (hR : 0 < R) {d : ℕ} (hd : d ∣ R) (hd1 : 1 < d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ R) (a : ℤ) :
    ∑ j ∈ (Finset.Ico 1 R).filter (fun j ↦ orderOf (ζ ^ j) = d),
        ζ ^ ((j : ℤ) * a) / (1 - ζ ^ (-(j : ℤ))) =
      algebraMap ℚ K (p2L_cycTrace d a) := by
  have hd0 : 0 < d := by omega
  have hne : NeZero d := ⟨hd0.ne'⟩
  have hζd : IsPrimitiveRoot (ζ ^ (R / d)) d := hζ.pow hR (Nat.div_mul_cancel hd).symm
  rw [p2L_cycTrace_sum hζd a]
  refine Finset.sum_bij (fun j _ ↦ ζ ^ j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [mem_primitiveRoots hd0, ← hj.2]
    exact IsPrimitiveRoot.orderOf _
  · intro i hi j hj hij
    rw [Finset.mem_filter, Finset.mem_Ico] at hi hj
    exact hζ.pow_inj hi.1.2 hj.1.2 hij
  · intro μ hμ
    rw [mem_primitiveRoots hd0] at hμ
    have hμR : μ ^ R = 1 := by
      obtain ⟨c, rfl⟩ := hd
      rw [pow_mul, hμ.pow_eq_one, one_pow]
    have hneR : NeZero R := ⟨hR.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμR
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, hi⟩, hμ.eq_orderOf.symm⟩
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [pow_zero] at hμ
      have := hμ.eq_orderOf
      rw [orderOf_one] at this
      omega
    · exact h
  · intro j _
    rw [zpow_mul, zpow_natCast, zpow_neg, zpow_natCast]

end steps

/-! ### Theorem `thm:balance` -/

/-- **Theorem `thm:balance`, (eq:baltrace).** For every even integer `R > 0` and `r ∈ ℤ`,
`bal_R(r) = -1/2 - Σ_{d ∣ R, d > 1} Tr_{ℚ(ζ_d)/ℚ}(ζ_d^{r+R/2}/(1 - ζ_d⁻¹))`. -/
theorem p2L_baltrace (R : ℕ) (hR : 0 < R) (he : Even R) (r : ℤ) :
    (exAA_bal R r : ℚ) =
      -(1 / 2) - ∑ d ∈ R.divisors.filter (1 < ·), p2L_cycTrace d (r + (R : ℤ) / 2) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / R)) R :=
    Complex.isPrimitiveRoot_exp R hR.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / R)
  have hmaps : ∀ j ∈ Finset.Ico 1 R, orderOf (ζ ^ j) ∈ R.divisors.filter (1 < ·) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 : orderOf (ζ ^ j) ∣ R := by
      rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have h2 : orderOf (ζ ^ j) ≠ 1 := by
      rw [Ne, orderOf_eq_one_iff, hζ.pow_eq_one_iff_dvd]
      exact fun h ↦ absurd (Nat.le_of_dvd hj.1 h) (by omega)
    have h3 : 0 < orderOf (ζ ^ j) := Nat.pos_of_dvd_of_pos h1 hR
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨h1, hR.ne'⟩, by omega⟩
  have h4 := p2L_bal_root_sum hR he hζ r
  have h6 : ∀ d ∈ R.divisors.filter (1 < ·),
      ∑ j ∈ (Finset.Ico 1 R).filter (fun j ↦ orderOf (ζ ^ j) = d),
        ζ ^ ((j : ℤ) * (r + (R : ℤ) / 2)) / (1 - ζ ^ (-(j : ℤ))) =
      ((p2L_cycTrace d (r + (R : ℤ) / 2) : ℚ) : ℂ) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact p2L_orbit_sum hR hd.1.1 hd.2 hζ (r + (R : ℤ) / 2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl h6] at h4
  have h5 : ((exAA_bal R r : ℚ) : ℂ) = ((-(1 / 2) -
      ∑ d ∈ R.divisors.filter (1 < ·), p2L_cycTrace d (r + (R : ℤ) / 2) : ℚ) : ℂ) := by
    push_cast
    exact h4
  exact_mod_cast h5

/-- "For `R = R_n = 2^{9n}` the nontrivial divisors are `2^j` with `1 ≤ j ≤ 9n`" (l.614-615), for an
arbitrary exponent `p`. -/
theorem p2L_two_pow_divisors (p : ℕ) (f : ℕ → ℚ) :
    ∑ d ∈ (2 ^ p).divisors.filter (1 < ·), f d = ∑ j ∈ Finset.Icc 1 p, f (2 ^ j) := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_filter, Finset.sum_map,
    Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, lt_irrefl, ↓reduceIte, add_zero]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j ↦ if 1 < 2 ^ j then f (2 ^ j) else 0) 0 p 1]
  refine Finset.sum_congr (by ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    fun j hj ↦ ?_
  have h : 1 < 2 ^ j := Nat.one_lt_two_pow (by rw [Finset.mem_Icc] at hj; omega)
  simp only [h, ↓reduceIte]

/-- **Theorem `thm:balance`, (eq:balcoeff).** For `n ≥ 1` and every `k` (the paper: `0 ≤ k ≤ 2n`),
`a_{n,k} = -1/2 - Σ_{j=1}^{9n} Tr_{ℚ(ζ_{2^j})/ℚ}(ζ_{2^j}^{b_{n,k} + 2^{9n-1}}/(1 - ζ_{2^j}⁻¹))`. -/
theorem p2L_balcoeff (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (exAR_arr n k : ℚ) =
      -(1 / 2) -
        ∑ j ∈ Finset.Icc 1 (9 * n), p2L_cycTrace (2 ^ j) (p2L_b n k + 2 ^ (9 * n - 1)) := by
  have he : Even (2 ^ (9 * n)) := Nat.even_pow.2 ⟨even_two, by omega⟩
  have h1 := p2L_baltrace (2 ^ (9 * n)) (by positivity) he (p2L_b n k)
  have h2 : (((2 ^ (9 * n) : ℕ) : ℤ)) / 2 = 2 ^ (9 * n - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, 9 * n = m + 1 := ⟨9 * n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
  rw [p2L_two_pow_divisors, h2] at h1
  rw [← h1]
  push_cast
  rw [p2L_bal_b n hn k]

/-- **Theorem `thm:balance` (Galois balance identity), both clauses**, with the traces computed in
the fields `CyclotomicField d ℚ` through `p2L_cycTrace`. -/
theorem p2L_balance :
    (∀ R : ℕ, 0 < R → Even R → ∀ r : ℤ, (exAA_bal R r : ℚ) =
      -(1 / 2) - ∑ d ∈ R.divisors.filter (1 < ·), p2L_cycTrace d (r + (R : ℤ) / 2)) ∧
    ∀ n k : ℕ, 1 ≤ n → k ≤ 2 * n → (exAR_arr n k : ℚ) =
      -(1 / 2) -
        ∑ j ∈ Finset.Icc 1 (9 * n), p2L_cycTrace (2 ^ j) (p2L_b n k + 2 ^ (9 * n - 1)) :=
  ⟨p2L_baltrace, fun n k hn _ ↦ p2L_balcoeff n hn k⟩

/-! ### Evaluation of the traces for a power of two -/

/-- **`(1 - ζ_d⁻¹)⁻¹ = ½ Σ_{ℓ=0}^{d/2-1} ζ_d^{-ℓ}`** for `d = 2^j`, `j ≥ 1` (l.621-626), in any
field containing a primitive `d`-th root of unity; with `ζ_d^{d/2} = -1`. -/
theorem p2L_inv_one_sub {K : Type*} [Field K] (j : ℕ) (hj : 1 ≤ j) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 ^ j)) :
    ζ ^ (2 ^ j / 2) = -1 ∧
      (1 - ζ⁻¹)⁻¹ = 1 / 2 * ∑ l ∈ Finset.range (2 ^ j / 2), ζ ^ (-(l : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have hneg : ζ ^ (2 ^ m) = -1 :=
    (hζ.pow (by positivity) (pow_succ 2 m)).eq_neg_one_of_two_right
  have h20 : (2 : K) ≠ 0 := by
    intro h
    have h3 : ζ ^ (2 ^ m) = 1 := by
      rw [hneg]
      linear_combination -h
    have h4 := Nat.le_of_dvd (by positivity) (hζ.dvd_of_pow_eq_one _ h3)
    exact absurd h4 (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  rw [h2]
  refine ⟨hneg, ?_⟩
  have h5 : (1 - ζ⁻¹) * ∑ l ∈ Finset.range (2 ^ m), ζ ^ (-(l : ℤ)) = 2 := by
    have h3 : ∀ l : ℕ, ζ ^ (-(l : ℤ)) = ζ⁻¹ ^ l := fun l ↦ by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [Finset.sum_congr rfl fun l _ ↦ h3 l, mul_neg_geom_sum, inv_pow, hneg]
    norm_num
  have h6 : (1 - ζ⁻¹) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h5
    exact h20 h5.symm
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_left_comm, h5, one_div, inv_mul_cancel₀ h20]

/-- **The traces of the powers of `ζ_d`, `d = 2^j`, `j ≥ 1`** (l.627-638), for `a ∈ ℤ`:
`Tr_{ℚ(ζ_d)/ℚ}(ζ_d^a) = Σ_{ℓ<d} ζ_d^{aℓ} - Σ_{ℓ<d/2} ζ_d^{2aℓ}`, which is `d/2` if `a ≡ 0` mod `d`,
`-d/2` if `a ≡ d/2` modulo `d`, and `0` otherwise. -/
theorem p2L_trace_pow (j : ℕ) (hj : 1 ≤ j) {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {2 ^ j} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ (2 ^ j)) (a : ℤ) :
    algebraMap ℚ L (Algebra.trace ℚ L (ζ ^ a)) =
        ∑ l ∈ Finset.range (2 ^ j), ζ ^ (a * (l : ℤ)) -
          ∑ l ∈ Finset.range (2 ^ j / 2), ζ ^ (2 * a * (l : ℤ)) ∧
      Algebra.trace ℚ L (ζ ^ a) =
        if a ≡ 0 [ZMOD 2 ^ j] then (2 : ℚ) ^ j / 2
        else if a ≡ 2 ^ j / 2 [ZMOD 2 ^ j] then -((2 : ℚ) ^ j / 2) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hne : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have hnem : NeZero (2 ^ m) := ⟨by positivity⟩
  have h2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have h2z : (2 : ℤ) ^ (m + 1) / 2 = 2 ^ m := by
    rw [pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) (2 ^ m) := hζ.pow (by positivity) (pow_succ' 2 m)
  have hsplit : ∀ (F : ℕ → L) (h : ℕ), ∑ l ∈ Finset.range (2 * h), F l =
      ∑ l ∈ Finset.range h, F (2 * l) + ∑ l ∈ Finset.range h, F (2 * l + 1) := by
    intro F h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
  have hodd : ∑ μ ∈ primitiveRoots (2 ^ (m + 1)) L, μ ^ a =
      ∑ l ∈ Finset.range (2 ^ m), ζ ^ (a * ((2 * l + 1 : ℕ) : ℤ)) := by
    symm
    refine Finset.sum_bij (fun l _ ↦ ζ ^ (2 * l + 1)) ?_ ?_ ?_ ?_
    · intro l _
      rw [mem_primitiveRoots (by positivity)]
      refine hζ.pow_of_coprime _ ?_
      exact Nat.Coprime.pow_right _ (by simp)
    · intro i hi l hl hil
      rw [Finset.mem_range] at hi hl
      have h3 := hζ.pow_inj (by rw [pow_succ]; omega) (by rw [pow_succ]; omega) hil
      omega
    · intro μ hμ
      rw [mem_primitiveRoots (by positivity)] at hμ
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
      have h3 : i.Coprime (2 ^ (m + 1)) := (hζ.pow_iff_coprime (by positivity) i).1 hμ
      have h4 : Odd i := by
        rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_two_right] at h3
        exact h3
      obtain ⟨l, rfl⟩ := h4
      exact ⟨l, Finset.mem_range.2 (by rw [pow_succ] at hi; omega), rfl⟩
    · intro l _
      rw [mul_comm, zpow_mul, zpow_natCast]
  have h1 : algebraMap ℚ L (Algebra.trace ℚ L (ζ ^ a)) =
      ∑ l ∈ Finset.range (2 ^ (m + 1)), ζ ^ (a * (l : ℤ)) -
        ∑ l ∈ Finset.range (2 ^ m), ζ ^ (2 * a * (l : ℤ)) := by
    rw [(p2L_trace_eq_sum hζ hζ a).2, hodd, pow_succ', hsplit fun l ↦ ζ ^ (a * (l : ℤ)),
      eq_sub_iff_add_eq, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [h2]
  refine ⟨h1, ?_⟩
  apply (algebraMap ℚ L).injective
  have h5 : ∀ l : ℕ, ζ ^ (a * (l : ℤ)) = (ζ ^ l) ^ a := fun l ↦ by
    rw [mul_comm, zpow_mul, zpow_natCast]
  have h6 : ∀ l : ℕ, ζ ^ (2 * a * (l : ℤ)) = ((ζ ^ 2) ^ l) ^ a := fun l ↦ by
    rw [← zpow_natCast ζ 2, ← zpow_natCast (ζ ^ ((2 : ℕ) : ℤ)), ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [h1, Finset.sum_congr rfl fun l _ ↦ h5 l, Finset.sum_congr rfl fun l _ ↦ h6 l,
    p2A_root_sum hζ a, p2A_root_sum hζ2 a, h2z]
  have hh : algebraMap ℚ L ((2 : ℚ) ^ (m + 1) / 2) = (2 : L) ^ m := by
    rw [show (2 : ℚ) ^ (m + 1) / 2 = ((2 ^ m : ℕ) : ℚ) by push_cast; ring, map_natCast]
    push_cast
    rfl
  push_cast
  have h7 : a ≡ 0 [ZMOD 2 ^ (m + 1)] ↔ (2 : ℤ) ^ (m + 1) ∣ a := Int.modEq_zero_iff_dvd
  have hp : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  by_cases h8 : (2 : ℤ) ^ (m + 1) ∣ a
  · have h9 : (2 : ℤ) ^ m ∣ a := (pow_dvd_pow 2 (by omega)).trans h8
    simp only [h7.2 h8, h8, h9, ↓reduceIte, hh]
    ring
  · have h10 : ¬a ≡ 0 [ZMOD 2 ^ (m + 1)] := fun h ↦ h8 (h7.1 h)
    simp only [h10, h8, ↓reduceIte]
    by_cases h9 : (2 : ℤ) ^ m ∣ a
    · have h11 : a ≡ 2 ^ m [ZMOD 2 ^ (m + 1)] := by
        obtain ⟨c, rfl⟩ := h9
        have hc : ¬(2 : ℤ) ∣ c := by
          rintro ⟨e, rfl⟩
          exact h8 ⟨e, by rw [hp]; ring⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨-(c / 2), by
          have h12 : c = 2 * (c / 2) + 1 := by omega
          rw [hp]
          linear_combination (-(2 : ℤ) ^ m) * h12⟩
      simp only [h11, h9, ↓reduceIte, map_neg, hh]
      ring
    · have h11 : ¬a ≡ 2 ^ m [ZMOD 2 ^ (m + 1)] := by
        intro h
        apply h9
        have h12 := (Int.modEq_iff_dvd.1 h.symm)
        have h13 : (2 : ℤ) ^ m ∣ a - 2 ^ m := (pow_dvd_pow 2 (by omega)).trans h12
        exact (dvd_sub_self_right).1 h13
      simp only [h11, h9, ↓reduceIte, sub_zero, map_zero]

/-- `x mod 2q = (x mod q) + q ε`, `ε = ⌊x/q⌋ mod 2`, for `q > 0`. -/
theorem p2L_emod_mul_two (x q : ℤ) (hq : 0 < q) : x % (q * 2) = x % q + q * (x / q % 2) := by
  have h1 := Int.emod_add_mul_ediv x q
  have h2 := Int.emod_add_mul_ediv (x / q) 2
  have h3 := Int.emod_nonneg x hq.ne'
  have h4 := Int.emod_lt_of_pos x hq
  have h5 : x / q % 2 = 0 ∨ x / q % 2 = 1 := by omega
  have h6 : x = x % q + q * (x / q % 2) + q * 2 * (x / q / 2) := by
    linear_combination -h1 - q * h2
  have h7 : x % (q * 2) = (x % q + q * (x / q % 2)) % (q * 2) := by
    conv_lhs => rw [h6]
    exact Int.add_mul_emod_self_left _ _ _
  rw [h7]
  apply Int.emod_eq_of_lt
  · rcases h5 with h | h <;> rw [h] <;> linarith
  · rcases h5 with h | h <;> rw [h] <;> linarith

/-- `⌊(x mod 2q)/q⌋ = ⌊x/q⌋ mod 2` for `q > 0`. -/
theorem p2L_emod_ediv (x q : ℤ) (hq : 0 < q) : x % (q * 2) / q = x / q % 2 := by
  rw [p2L_emod_mul_two x q hq, Int.add_mul_ediv_left _ _ hq.ne',
    Int.ediv_eq_zero_of_lt (Int.emod_nonneg x hq.ne') (Int.emod_lt_of_pos x hq), zero_add]

/-- **(eq:bittrace), in any model `L` of `ℚ(ζ_d)`** and for any primitive `d`-th root of unity
`ζ ∈ L`: for `d = 2^j`, `j ≥ 1`, and `r ∈ ℤ`,
`Tr_{L/ℚ}(ζ^r/(1 - ζ⁻¹)) = (d/4) (-1)^{⌊(r mod d)/(d/2)⌋}`. "Among `r - ℓ` for `0 ≤ ℓ < d/2` there
is exactly one multiple of `d/2`", namely for `ℓ = r mod d/2`; stated in `p2X_one_multiple`. -/
theorem p2L_bittrace_model (j : ℕ) (hj : 1 ≤ j) {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {2 ^ j} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ (2 ^ j)) (r : ℤ) :
    Algebra.trace ℚ L (ζ ^ r / (1 - ζ⁻¹)) =
      (2 : ℚ) ^ j / 4 * (-1) ^ (r % 2 ^ j / (2 ^ j / 2)).toNat := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hne : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have h2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have h2z : (2 : ℤ) ^ (m + 1) / 2 = 2 ^ m := by
    rw [pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
  have hp : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  have hinv := (p2L_inv_one_sub (m + 1) hj hζ).2
  rw [h2] at hinv
  have h3 : ζ ^ r / (1 - ζ⁻¹) =
      ∑ l ∈ Finset.range (2 ^ m), (1 / 2 : ℚ) • ζ ^ (r - (l : ℤ)) := by
    rw [div_eq_mul_inv, hinv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, sub_eq_add_neg, zpow_add₀ hζ0, map_div₀, map_one, map_ofNat]
    ring
  have h4 : Algebra.trace ℚ L (ζ ^ r / (1 - ζ⁻¹)) =
      ∑ l ∈ Finset.range (2 ^ m), 1 / 2 * Algebra.trace ℚ L (ζ ^ (r - (l : ℤ))) := by
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  -- the only `l` with `2^m ∣ r - l` is `r mod 2^m`
  have h5 : ∀ l ∈ Finset.range (2 ^ m), l ≠ (r % 2 ^ m).toNat →
      1 / 2 * Algebra.trace ℚ L (ζ ^ (r - (l : ℤ))) = 0 := by
    intro l hl hne
    rw [Finset.mem_range] at hl
    have hlz : (l : ℤ) < 2 ^ m := by exact_mod_cast hl
    have h6 : ¬(2 : ℤ) ^ m ∣ r - l := by
      intro h
      apply hne
      have h7 : r % 2 ^ m = (l : ℤ) % 2 ^ m := (Int.modEq_iff_dvd.2 h).symm
      rw [h7, Int.emod_eq_of_lt (Int.natCast_nonneg l) hlz, Int.toNat_natCast]
    rw [(p2L_trace_pow (m + 1) hj hζ (r - (l : ℤ))).2, h2z]
    have h8 : ¬r - (l : ℤ) ≡ 0 [ZMOD 2 ^ (m + 1)] := fun h ↦
      h6 ((pow_dvd_pow 2 (by omega)).trans (Int.modEq_zero_iff_dvd.1 h))
    have h9 : ¬r - (l : ℤ) ≡ 2 ^ m [ZMOD 2 ^ (m + 1)] := fun h ↦
      h6 ((dvd_sub_self_right).1 ((pow_dvd_pow 2 (by omega)).trans (Int.modEq_iff_dvd.1 h.symm)))
    simp only [h8, h9, ↓reduceIte, mul_zero]
  have h10 := Int.emod_nonneg r hq.ne'
  have h11 := Int.emod_lt_of_pos r hq
  have hl0 : ((r % 2 ^ m).toNat : ℤ) = r % 2 ^ m := Int.toNat_of_nonneg h10
  have hmem : (r % 2 ^ m).toNat ∈ Finset.range (2 ^ m) := by
    rw [Finset.mem_range]
    have : ((r % 2 ^ m).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      rw [hl0]
      exact_mod_cast h11
    exact_mod_cast this
  have h12 : r - r % 2 ^ m = 2 ^ m * (r / 2 ^ m) := by
    linear_combination -Int.emod_add_mul_ediv r (2 ^ m)
  rw [h4, Finset.sum_eq_single_of_mem _ hmem h5, hl0,
    (p2L_trace_pow (m + 1) hj hζ (r - r % 2 ^ m)).2, h2z, h12, pow_succ (2 : ℤ) m,
    p2L_emod_ediv r _ hq]
  rcases (show r / 2 ^ m % 2 = 0 ∨ r / 2 ^ m % 2 = 1 by omega) with h | h
  · have h13 : 2 ^ m * (r / 2 ^ m) ≡ 0 [ZMOD 2 ^ m * 2] :=
      Int.modEq_zero_iff_dvd.2 (mul_dvd_mul_left _ (Int.dvd_of_emod_eq_zero h))
    simp only [h13, ↓reduceIte, h]
    norm_num
    ring
  · have h13 : ¬2 ^ m * (r / 2 ^ m) ≡ 0 [ZMOD 2 ^ m * 2] := by
      intro h14
      have h15 := (mul_dvd_mul_iff_left hq.ne').1 (Int.modEq_zero_iff_dvd.1 h14)
      omega
    have h16 : 2 ^ m * (r / 2 ^ m) ≡ 2 ^ m [ZMOD 2 ^ m * 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(r / 2 ^ m / 2), ?_⟩
      have h17 : r / 2 ^ m = 2 * (r / 2 ^ m / 2) + 1 := by omega
      linear_combination (-(2 : ℤ) ^ m) * h17
    simp only [h13, h16, ↓reduceIte, h]
    norm_num
    ring

/-- **(eq:bittrace).** For `d = 2^j`, `j ≥ 1`, and `r ∈ ℤ`,
`Tr_{ℚ(ζ_d)/ℚ}(ζ_d^r/(1 - ζ_d⁻¹)) = (d/4) (-1)^{⌊(r mod d)/(d/2)⌋}`. -/
theorem p2L_bittrace (j : ℕ) (hj : 1 ≤ j) (r : ℤ) :
    p2L_cycTrace (2 ^ j) r =
      (2 : ℚ) ^ j / 4 * (-1) ^ (r % 2 ^ j / (2 ^ j / 2)).toNat := by
  have hne : NeZero (2 ^ j) := ⟨by positivity⟩
  have hcyc : IsCyclotomicExtension {2 ^ j} ℚ (CyclotomicField (2 ^ j) ℚ) := by
    convert CyclotomicField.isCyclotomicExtension (2 ^ j) ℚ
    exact Subsingleton.elim _ _
  rw [← p2L_cycTrace_eq (p2A_zetaQ_spec (2 ^ j)) r]
  exact p2L_bittrace_model j hj (p2A_zetaQ_spec (2 ^ j)) r

/-- `ε_i(r)`: the `i`-th binary digit of `r mod 2^p`, starting with `i = 0` (l.646-648). -/
def p2L_digit (p i : ℕ) (r : ℤ) : ℤ := r % 2 ^ p / 2 ^ i % 2

/-- The digits are the binary digits of `r mod 2^p`: each is `0` or `1` and
`r mod 2^p = Σ_{i<p} 2^i ε_i(r)`. -/
theorem p2L_digit_spec (p : ℕ) (r : ℤ) :
    (∀ i, p2L_digit p i r = 0 ∨ p2L_digit p i r = 1) ∧
      r % 2 ^ p = ∑ i ∈ Finset.range p, 2 ^ i * p2L_digit p i r := by
  constructor
  · intro i
    rw [p2L_digit]
    omega
  · have h : ∀ (q : ℕ) (x : ℤ), x % 2 ^ q = ∑ i ∈ Finset.range q, 2 ^ i * (x / 2 ^ i % 2) := by
      intro q x
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, ← ih, pow_succ, p2L_emod_mul_two x _ (by positivity)]
    have h1 := h p (r % 2 ^ p)
    rw [Int.emod_emod_of_dvd _ dvd_rfl] at h1
    exact h1

/-- **"The sign in (eq:bittrace) is `1 - 2 ε_{j-1}(r + 2^{p-1})`"** (l.648-650): for `1 ≤ j ≤ p`, at
`d = 2^j` and with the exponent `s` (the paper: `s = r + 2^{p-1}`),
`(-1)^{⌊(s mod d)/(d/2)⌋} = 1 - 2 ε_{j-1}(s)`, hence
`Tr_{ℚ(ζ_d)/ℚ}(ζ_d^s/(1 - ζ_d⁻¹)) = 2^{j-2} (1 - 2 ε_{j-1}(s))`. -/
theorem p2L_digit_sign (p j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) (s : ℤ) :
    (-1 : ℚ) ^ (s % 2 ^ j / (2 ^ j / 2)).toNat = 1 - 2 * (p2L_digit p (j - 1) s : ℚ) ∧
      p2L_cycTrace (2 ^ j) s =
        (2 : ℚ) ^ ((j : ℤ) - 2) * (1 - 2 * (p2L_digit p (j - 1) s : ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  have h2z : (2 : ℤ) ^ (m + 1) / 2 = 2 ^ m := by
    rw [pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
  have h1 : s % 2 ^ (m + 1) / (2 ^ (m + 1) / 2) = p2L_digit p m s := by
    have h3 : (2 : ℤ) ^ m * 2 ∣ 2 ^ p := by
      rw [← pow_succ]
      exact pow_dvd_pow 2 hjp
    rw [h2z, p2L_digit, ← p2L_emod_ediv (s % 2 ^ p) _ hq, Int.emod_emod_of_dvd _ h3, pow_succ]
  have h4 : (-1 : ℚ) ^ (p2L_digit p m s).toNat = 1 - 2 * (p2L_digit p m s : ℚ) := by
    rcases (p2L_digit_spec p s).1 m with h | h <;> rw [h] <;> norm_num
  rw [Nat.add_sub_cancel, p2L_bittrace (m + 1) hj s, h1, h4]
  refine ⟨rfl, ?_⟩
  congr 1
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  norm_num

/-- **The digit formula for `bal_{2^p}`** (l.651-658). For `p ≥ 1` and `r ∈ ℤ`,
`bal_{2^p}(r) = -1/2 - Σ_{j=1}^{p} 2^{j-2} (1 - 2 ε_{j-1}(r + 2^{p-1}))
= -2^{p-1} + Σ_{i=0}^{p-1} 2^i ε_i(r + 2^{p-1}) = ((r + 2^{p-1}) mod 2^p) - 2^{p-1}`.
("This agrees with the floor definition of `bal_{2^p}`": `exAA_bal` is the floor definition.) -/
theorem p2L_bal_digits (p : ℕ) (hp : 1 ≤ p) (r : ℤ) :
    (exAA_bal (2 ^ p) r : ℚ) = -(1 / 2) - ∑ j ∈ Finset.Icc 1 p,
        (2 : ℚ) ^ ((j : ℤ) - 2) * (1 - 2 * (p2L_digit p (j - 1) (r + 2 ^ (p - 1)) : ℚ)) ∧
      exAA_bal (2 ^ p) r =
        -2 ^ (p - 1) + ∑ i ∈ Finset.range p, 2 ^ i * p2L_digit p i (r + 2 ^ (p - 1)) ∧
      exAA_bal (2 ^ p) r = (r + 2 ^ (p - 1)) % 2 ^ p - 2 ^ (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hp : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hq : (0 : ℤ) < 2 ^ m := by positivity
  rw [Nat.add_sub_cancel]
  set s : ℤ := r + 2 ^ m with hs
  have h3 : exAA_bal (2 ^ (m + 1)) r = s % 2 ^ (m + 1) - 2 ^ m := by
    refine exAA_bal_unique _ r _ (by positivity) ?_ ?_ ?_
    · have h4 : s % 2 ^ (m + 1) ≡ s [ZMOD 2 ^ (m + 1)] := Int.mod_modEq _ _
      have h5 := (h4.sub_right (2 ^ m)).symm
      rwa [hs, add_sub_cancel_right, ← hs] at h5
    · have := Int.emod_nonneg s (by positivity : (2 : ℤ) ^ (m + 1) ≠ 0)
      linarith
    · have := Int.emod_lt_of_pos s (by positivity : (0 : ℤ) < 2 ^ (m + 1))
      linarith
  have h2 : exAA_bal (2 ^ (m + 1)) r =
      -2 ^ m + ∑ i ∈ Finset.range (m + 1), 2 ^ i * p2L_digit (m + 1) i s := by
    rw [h3, (p2L_digit_spec (m + 1) s).2]
    ring
  refine ⟨?_, h2, h3⟩
  have h6 : ∀ (e : ℕ → ℚ) (q : ℕ), ∑ j ∈ Finset.Icc 1 q,
      (2 : ℚ) ^ ((j : ℤ) - 2) * (1 - 2 * e (j - 1)) =
        (2 ^ q - 1) / 2 - ∑ i ∈ Finset.range q, 2 ^ i * e i := by
    intro e q
    induction q with
    | zero => simp
    | succ q ih =>
      have h7 : (2 : ℚ) ^ (((q + 1 : ℕ) : ℤ) - 2) = 2 ^ q / 2 := by
        rw [show ((q + 1 : ℕ) : ℤ) - 2 = (q : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
          zpow_natCast, zpow_one]
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, h7, Nat.add_sub_cancel]
      ring
  rw [h6 fun i ↦ (p2L_digit (m + 1) i s : ℚ), h2]
  push_cast
  ring

/-- **The two ends of the balanced range** (l.659-663). For `p ≥ 1` the integers `r = -2^{p-1}` and
`r = 2^{p-1}` have the same shifted residue `(r + 2^{p-1}) mod 2^p = 0`, "hence the same
representative `-2^{p-1}`". -/
theorem p2L_bal_ends (p : ℕ) (hp : 1 ≤ p) :
    ((-2 ^ (p - 1) : ℤ) + 2 ^ (p - 1)) % 2 ^ p = 0 ∧
      ((2 : ℤ) ^ (p - 1) + 2 ^ (p - 1)) % 2 ^ p = 0 ∧
      exAA_bal (2 ^ p) (-2 ^ (p - 1)) = -2 ^ (p - 1) ∧
      exAA_bal (2 ^ p) (2 ^ (p - 1)) = -2 ^ (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hp : (2 : ℤ) ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
  have h1 := (p2L_bal_digits (m + 1) (by omega) (-2 ^ m)).2.2
  have h2 := (p2L_bal_digits (m + 1) (by omega) (2 ^ m)).2.2
  rw [Nat.add_sub_cancel] at h1 h2 ⊢
  have h3 : ((-2 ^ m : ℤ) + 2 ^ m) % 2 ^ (m + 1) = 0 := by rw [neg_add_cancel, Int.zero_emod]
  have h4 : ((2 : ℤ) ^ m + 2 ^ m) % 2 ^ (m + 1) = 0 := by rw [hp, Int.emod_self]
  rw [h3, zero_sub] at h1
  rw [h4, zero_sub] at h2
  exact ⟨h3, h4, h1, h2⟩

/-! ### Signed coefficients from the lattice -/

/-- **"The reduction in (eq:main-b) leaves the power of `ζ_{2^j}` unchanged"** (l.665-673): for
`1 ≤ n ≤ N`, `k ≤ 2n`, `M = 2^{9N}`, `j ≤ 9n` (the paper: `1 ≤ j ≤ 9n`) and a primitive `2^j`-th
root of unity `ζ`, `ζ^{b_{n,k} + 2^{9n-1}} = ζ^{⌊(2W_n + M^k)/(2M^k)⌋ + 2^{9n-1}}`. -/
theorem p2L_zeta_pow_round {K : Type*} [Field K] (n N k j : ℕ) (hn : 1 ≤ n) (hN : n ≤ N)
    (hk : k ≤ 2 * n) (hj : j ≤ 9 * n) {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ j)) :
    ζ ^ (p2L_b n k + 2 ^ (9 * n - 1)) =
      ζ ^ (p2L_round (p2L_W n N) (2 ^ (9 * N)) k + 2 ^ (9 * n - 1)) := by
  have h1 := p2L_pack_residue n N k hn hN hk
  have h2 := (p2L_rem_spec (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k)
    (by positivity)).1
  rw [h1] at h2
  rw [p2L_zpow_eq_iff (by positivity) hζ]
  push_cast
  exact (h2.of_dvd (pow_dvd_pow 2 hj)).add_right _

/-- **"Subtracting the sum of the traces from `-1/2` gives the signed coefficient"** (l.674-676):
for `1 ≤ n ≤ N`, `k ≤ 2n` and `M = 2^{9N}`, with the rounded quotient in place of its residue,
`a_{n,k} = -1/2 - Σ_{j=1}^{9n} Tr_{ℚ(ζ_d)/ℚ}(ζ_d^{⌊(2W_n+M^k)/(2M^k)⌋ + 2^{9n-1}}/(1 - ζ_d⁻¹))`,
`d = 2^j`. -/
theorem p2L_balcoeff_lattice (n N k : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hk : k ≤ 2 * n) :
    (exAR_arr n k : ℚ) = -(1 / 2) - ∑ j ∈ Finset.Icc 1 (9 * n),
      p2L_cycTrace (2 ^ j) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k + 2 ^ (9 * n - 1)) := by
  have h1 := p2L_pack_residue n N k hn hN hk
  have h2 := (p2L_rem_spec (2 ^ (9 * n)) (p2L_round (p2L_W n N) (2 ^ (9 * N)) k)
    (by positivity)).1
  rw [h1] at h2
  rw [p2L_balcoeff n hn k]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  apply p2L_cycTrace_congr
  push_cast
  exact (h2.of_dvd (pow_dvd_pow 2 hj.2)).add_right _

end Ising3D
