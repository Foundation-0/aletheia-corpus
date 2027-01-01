import Ising.PaperII.Arithmetic.TraceFormula.Trace
import Ising.PaperII.Arithmetic.CyclotomicNorms.Cyclic
import Ising.PaperII.Arithmetic.Reconstruction.Pack

set_option autoImplicit false

/-!
# Paper II, stage P2L: the balance function as an Euler eigenvalue (Appendix B.5, l.497-553)

Source: `appendices/B-integer-reconstruction.tex`, §"Cyclotomic trace for the balance function", of
the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

The paper's field `ℚ̄(X)` is `RatFunc K` for a field `K` containing a primitive `R`-th root of
unity `ζ = ζ_R` (the paper: `K = ℚ̄`, an instance); `δ = X ∂_X` is `p2B_euler K`, the substitution
`σ_j : X ↦ ζ^j X` is `p2B_rot (ζ^j)` (stage P2B), and `ℚ̄(X^R)` is `p2B_powField K R`.

* `p2L_balance_field`, `p2L_balance_field_paper`: `K(X)/K(X^R)` is the Picard–Vessiot extension of
  `δY = Y`, with constants `K` and cyclic differential Galois group `{σ_j}` of order `R`;
* `p2L_eigenline`, `p2L_euler_zpow`, `p2L_character_iff`: the line `K X^a`;
* `p2L_proj ζ R r`: the projector `R⁻¹ Σ_j ζ^{jr} σ_{-j}`; `p2L_proj_rot`, `p2L_proj_eq_self_iff`:
  it is the projection onto the eigenspace of `σ_1` for `ζ^r`; `p2L_proj_zpow`: its values on
  Laurent monomials;
* `p2L_U K R = Σ_{a=-R/2}^{R/2-1} X^a`; `p2L_balance_projector` (eq:balance-projector);
* `p2L_proj_euler`, `p2L_balance_eigen`, `p2L_balance_eigenvalue` (eq:balance-eigenvalue);
* `p2L_arr_eigenvalue`: the Ising coefficient `a_{n,k}` as such an eigenvalue.
-/

open Polynomial

namespace Ising3D

section field

variable {K : Type*} [Field K]

/-! ### The extension `K(X)/K(X^R)` -/

/-- **The solution field of `δY = Y`** (l.506-513). For `R ≥ 1` and a field `K` of characteristic
zero with a primitive `R`-th root of unity `ζ`: `X` solves `δY = Y`; `K(X)/K(X^R)` is a
Picard–Vessiot extension for this equation; its constants are `K`; its differential Galois group is
cyclic of order `R`, and it consists of the substitutions `σ_j : X ↦ ζ^j X`, `0 ≤ j < R` (every
automorphism over `K(X^R)` is one of them, and they are distinct: `j ↦ σ_j` is an isomorphism from
`ℤ/R`). -/
theorem p2L_balance_field [CharZero K] {R : ℕ} (hR : 0 < R) {ζ : K} (hζ : IsPrimitiveRoot ζ R) :
    p2B_euler K RatFunc.X = RatFunc.X ∧
      p2PV_IsPicardVessiot (p2B_powField K R) (fun _ : Unit ↦ p2B_euler K)
        (fun _ : Unit ↦ (1 : Matrix Unit Unit (p2B_powField K R))) ∧
      p2PV_constants (fun _ : Unit ↦ p2B_euler K) = (algebraMap K (RatFunc K)).fieldRange ∧
      IsCyclic (p2PV_dGal (p2B_powField K R) (fun _ : Unit ↦ p2B_euler K)) ∧
      Nat.card (p2PV_dGal (p2B_powField K R) (fun _ : Unit ↦ p2B_euler K)) = R ∧
      (∀ j : ℕ, p2B_rot (ζ ^ j) RatFunc.X = RatFunc.C (ζ ^ j) * RatFunc.X) ∧
      ∃ e : Multiplicative (ZMod R) ≃*
          p2PV_dGal (p2B_powField K R) (fun _ : Unit ↦ p2B_euler K),
        ∀ (j : ZMod R) (f : RatFunc K),
          (e (Multiplicative.ofAdd j) : RatFunc K ≃ₐ[p2B_powField K R] RatFunc K) f =
            p2B_rot (ζ ^ j.val) f := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  obtain ⟨h1, h2⟩ := p2B_cyclic_dGal hR hζ
  obtain ⟨e, he⟩ := p2B_cyclic_galEquiv hR hζ
  refine ⟨p2B_euler_X K, p2B_cyclic_isPicardVessiot K R, p2B_constants_euler K, h1, h2,
    fun j ↦ p2B_rot_X _ (pow_ne_zero j hζ0),
    e.trans (Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr (p2B_cyclic_dGal_eq_top K R hR).symm)), fun j f ↦ ?_⟩
  exact he j f

/-! ### The eigenlines -/

/-- `σ_c(X^a) = c^a X^a` for the substitution `X ↦ c X`, `c ≠ 0`, `a ∈ ℤ`. -/
theorem p2L_rot_zpow (c : K) (hc : c ≠ 0) (a : ℤ) :
    p2B_rot c ((RatFunc.X : RatFunc K) ^ a) = RatFunc.C (c ^ a) * RatFunc.X ^ a := by
  rw [map_zpow₀, p2B_rot_X c hc, mul_zpow, map_zpow₀]

/-- `δ(X^a) = a X^a` for `a ∈ ℤ`: "the Euler operator `δ` has eigenvalue `a` on the same line". -/
theorem p2L_euler_zpow (a : ℤ) :
    p2B_euler K ((RatFunc.X : RatFunc K) ^ a) = (a : RatFunc K) * RatFunc.X ^ a := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast, p2B_euler_X_pow, Int.cast_natCast]
  · have hXn : (RatFunc.X : RatFunc K) ^ n ≠ 0 := pow_ne_zero n hX
    have h1 : p2B_euler K ((RatFunc.X : RatFunc K) ^ n * (RatFunc.X ^ n)⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hXn, p2B_euler_apply, ← map_one (algebraMap K (RatFunc K)),
        Derivation.map_algebraMap, mul_zero]
    have h2 := p2B_euler_X_pow K n
    rw [p2B_euler_apply] at h1 h2
    rw [cubAX_abs_ratDeriv_mul] at h1
    rw [zpow_neg, zpow_natCast, p2B_euler_apply]
    refine mul_left_cancel₀ hXn ?_
    push_cast
    have h3 : (RatFunc.X : RatFunc K) ^ n * (RatFunc.X ^ n)⁻¹ = 1 := mul_inv_cancel₀ hXn
    linear_combination h1 - (RatFunc.X ^ n)⁻¹ * h2

/-- `δ` is linear over the constants: `δ(c f) = c δ(f)`. -/
theorem p2L_euler_C_mul (c : K) (f : RatFunc K) :
    p2B_euler K (RatFunc.C c * f) = RatFunc.C c * p2B_euler K f := by
  rw [p2B_euler_apply, p2B_euler_apply, cubAX_abs_ratDeriv_mul, ← RatFunc.algebraMap_eq_C,
    Derivation.map_algebraMap]
  ring

/-- The substitutions are linear over the constants: `σ(c f) = c σ(f)`. -/
theorem p2L_rot_C_mul (b c : K) (f : RatFunc K) :
    p2B_rot b (RatFunc.C c * f) = RatFunc.C c * p2B_rot b f := by
  rw [map_mul, ← RatFunc.algebraMap_eq_C]
  congr 1
  exact (p2B_rot b).commutes c

/-- **"On the line spanned by `X^a` the group acts by the character `σ_j ↦ ζ_R^{ja}`", and `δ` has
eigenvalue `a` there** (l.514-517): for every `c ∈ K`,
`σ_j(c X^a) = ζ^{ja} (c X^a)` and `δ(c X^a) = a (c X^a)`. -/
theorem p2L_eigenline {ζ : K} (hζ : ζ ≠ 0) (a : ℤ) (c : K) :
    (∀ j : ℕ, p2B_rot (ζ ^ j) (RatFunc.C c * RatFunc.X ^ a) =
        RatFunc.C (ζ ^ ((j : ℤ) * a)) * (RatFunc.C c * RatFunc.X ^ a)) ∧
      p2B_euler K (RatFunc.C c * RatFunc.X ^ a) =
        (a : RatFunc K) * (RatFunc.C c * RatFunc.X ^ a) := by
  constructor
  · intro j
    rw [p2L_rot_C_mul, p2L_rot_zpow _ (pow_ne_zero j hζ), zpow_mul, zpow_natCast]
    ring
  · rw [p2L_euler_C_mul, p2L_euler_zpow]
    ring

/-- `ζ^a = ζ^b` if and only if `a ≡ b` modulo `R`, for a primitive `R`-th root of unity `ζ`,
`R ≥ 1`, and `a, b ∈ ℤ`. -/
theorem p2L_zpow_eq_iff {R : ℕ} (hR : 0 < R) {ζ : K} (hζ : IsPrimitiveRoot ζ R) (a b : ℤ) :
    ζ ^ a = ζ ^ b ↔ a ≡ b [ZMOD R] := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  rw [Int.modEq_comm, Int.modEq_iff_dvd, ← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hζ0,
    div_eq_one_iff_eq (zpow_ne_zero b hζ0)]

/-- **"This character determines `a` modulo `R`"**: the characters `j ↦ ζ_R^{ja}` and
`j ↦ ζ_R^{jb}` agree if and only if `a ≡ b` modulo `R`. -/
theorem p2L_character_iff {R : ℕ} (hR : 0 < R) {ζ : K} (hζ : IsPrimitiveRoot ζ R) (a b : ℤ) :
    (∀ j : ℕ, j < R → ζ ^ ((j : ℤ) * a) = ζ ^ ((j : ℤ) * b)) ↔ a ≡ b [ZMOD R] := by
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 R with h1 | h1
    · have h2 := h 1 h1
      rw [Nat.cast_one, one_mul, one_mul] at h2
      exact (p2L_zpow_eq_iff hR hζ a b).1 h2
    · obtain rfl : R = 1 := by omega
      rw [Nat.cast_one]
      exact Int.modEq_one
  · intro h j _
    exact (p2L_zpow_eq_iff hR hζ _ _).2 (h.mul_left j)

/-! ### The projector -/

/-- The operator `R⁻¹ Σ_{j=0}^{R-1} ζ^{jr} σ_{-j}` on `K(X)`, `σ_{-j} : X ↦ ζ^{-j} X`
(l.522-533). -/
noncomputable def p2L_proj (ζ : K) (R : ℕ) (r : ℤ) (f : RatFunc K) : RatFunc K :=
  (R : RatFunc K)⁻¹ * ∑ j ∈ Finset.range R,
    RatFunc.C (ζ ^ ((j : ℤ) * r)) * p2B_rot (ζ ^ (-(j : ℤ))) f

/-- The substitution `X ↦ X` is the identity. -/
theorem p2L_rot_one (f : RatFunc K) : p2B_rot (1 : K) f = f := by
  have h : p2B_rot (1 : K) = 1 := p2B_algEquiv_ext _ _ (by
    rw [p2B_rot_X 1 one_ne_zero, map_one, one_mul, AlgEquiv.one_apply])
  rw [h, AlgEquiv.one_apply]

/-- `σ_{-j} σ_j = 1`: the substitutions `X ↦ ζ^j X` and `X ↦ ζ^{-j} X` are inverse to each
other. -/
theorem p2L_rot_neg_rot {ζ : K} (hζ : ζ ≠ 0) (j : ℕ) (f : RatFunc K) :
    p2B_rot (ζ ^ (-(j : ℤ))) (p2B_rot (ζ ^ j) f) = f := by
  have h1 : ζ ^ (-(j : ℤ)) * ζ ^ j = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero j hζ)]
  have h2 := p2B_rot_mul (ζ ^ (-(j : ℤ))) (ζ ^ j) (zpow_ne_zero _ hζ) (pow_ne_zero j hζ)
  rw [← AlgEquiv.mul_apply, ← h2, h1, p2L_rot_one]

/-- `σ_1` acts on the image of the projector by `ζ^r`. -/
theorem p2L_proj_rot {R : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ R) (hR : 0 < R) (r : ℤ)
    (f : RatFunc K) :
    p2B_rot ζ (p2L_proj ζ R r f) = RatFunc.C (ζ ^ r) * p2L_proj ζ R r f := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  let g : ℤ → RatFunc K := fun j ↦ RatFunc.C (ζ ^ (j * r)) * p2B_rot (ζ ^ (-j)) f
  have hg : ∀ j : ℤ, p2B_rot ζ (g j) = RatFunc.C (ζ ^ r) * g (j - 1) := by
    intro j
    have h1 : ζ ^ (j * r) = ζ ^ r * ζ ^ ((j - 1) * r) := by
      rw [← zpow_add₀ hζ0]
      congr 1
      ring
    have h2 : ζ ^ (-(j - 1)) = ζ * ζ ^ (-j) := by
      rw [← zpow_one_add₀ hζ0]
      congr 1
      ring
    simp only [g]
    rw [p2L_rot_C_mul, h2, p2B_rot_mul ζ _ hζ0 (zpow_ne_zero _ hζ0), AlgEquiv.mul_apply, h1,
      map_mul]
    ring
  have hper : g (-1) = g ((R : ℤ) - 1) := by
    have h1 : ζ ^ (-1 * r) = ζ ^ (((R : ℤ) - 1) * r) := by
      rw [p2L_zpow_eq_iff hR hζ, Int.modEq_iff_dvd]
      exact ⟨r, by ring⟩
    have h2 : ζ ^ (-(-1 : ℤ)) = ζ ^ (-((R : ℤ) - 1)) := by
      rw [p2L_zpow_eq_iff hR hζ, Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    simp only [g]
    rw [h1, h2]
  have hshift : ∑ j ∈ Finset.range R, g ((j : ℤ) - 1) = ∑ j ∈ Finset.range R, g (j : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
    rw [Finset.sum_range_succ' (fun j : ℕ ↦ g ((j : ℤ) - 1)),
      Finset.sum_range_succ (fun j : ℕ ↦ g (j : ℤ)), Nat.cast_zero, zero_sub, hper]
    push_cast
    simp only [add_sub_cancel_right]
  have hcast : (R : RatFunc K)⁻¹ = RatFunc.C ((R : K)⁻¹) := by rw [map_inv₀, map_natCast]
  have hsum : ∑ j ∈ Finset.range R, p2B_rot ζ (g (j : ℤ)) =
      RatFunc.C (ζ ^ r) * ∑ j ∈ Finset.range R, g (j : ℤ) := by
    rw [← hshift, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hg (j : ℤ)
  change p2B_rot ζ ((R : RatFunc K)⁻¹ * ∑ j ∈ Finset.range R, g (j : ℤ)) =
    RatFunc.C (ζ ^ r) * ((R : RatFunc K)⁻¹ * ∑ j ∈ Finset.range R, g (j : ℤ))
  rw [hcast, p2L_rot_C_mul, map_sum, hsum]
  ring

/-- **"Orthogonality of the characters gives the projection onto the eigenspace of `σ_1` with
eigenvalue `ζ_R^r`"** (l.522-525): the operator is the identity exactly on the elements `f` with
`σ_1 f = ζ^r f`; together with `p2L_proj_rot` it is the projection onto that eigenspace. -/
theorem p2L_proj_eq_self_iff {R : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ R) (hR : 0 < R) (r : ℤ)
    (f : RatFunc K) :
    p2L_proj ζ R r f = f ↔ p2B_rot ζ f = RatFunc.C (ζ ^ r) * f := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  constructor
  · intro h
    have h1 := p2L_proj_rot hζ hR r f
    rwa [h] at h1
  · intro h
    have hj : ∀ j : ℕ, p2B_rot (ζ ^ j) f = RatFunc.C (ζ ^ ((j : ℤ) * r)) * f := by
      intro j
      induction j with
      | zero =>
        rw [pow_zero, p2L_rot_one, Nat.cast_zero, zero_mul, zpow_zero, map_one, one_mul]
      | succ j ih =>
        rw [pow_succ, p2B_rot_mul _ _ (pow_ne_zero j hζ0) hζ0, AlgEquiv.mul_apply, h,
          p2L_rot_C_mul, ih, ← mul_assoc, ← map_mul, ← zpow_add₀ hζ0]
        congr 3
        push_cast
        ring
    have hterm : ∀ j : ℕ,
        RatFunc.C (ζ ^ ((j : ℤ) * r)) * p2B_rot (ζ ^ (-(j : ℤ))) f = f := by
      intro j
      rw [← p2L_rot_C_mul, ← hj j, p2L_rot_neg_rot hζ0]
    have hRK : (R : K) ≠ 0 := by
      have : NeZero R := ⟨hR.ne'⟩
      exact (hζ.neZero').ne
    have hRF : (R : RatFunc K) ≠ 0 := by
      rw [← map_natCast (RatFunc.C : K →+* RatFunc K)]
      exact (_root_.map_ne_zero _).2 hRK
    rw [p2L_proj, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRF, one_mul]

/-- **Values on Laurent monomials** (l.526-533):
`R⁻¹ Σ_j ζ^{jr} σ_{-j} X^a = (X^a/R) Σ_j ζ^{j(r-a)}`, which is `X^a` if `a ≡ r` modulo `R` and `0`
otherwise. -/
theorem p2L_proj_zpow {R : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ R) (hR : 0 < R) (r a : ℤ) :
    p2L_proj ζ R r (RatFunc.X ^ a) =
        RatFunc.X ^ a / (R : RatFunc K) *
          ∑ j ∈ Finset.range R, RatFunc.C (ζ ^ ((j : ℤ) * (r - a))) ∧
      p2L_proj ζ R r (RatFunc.X ^ a) = if a ≡ r [ZMOD R] then RatFunc.X ^ a else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hR.ne'
  have hne : NeZero R := ⟨hR.ne'⟩
  have hRF : (R : RatFunc K) ≠ 0 := by
    rw [← map_natCast (RatFunc.C : K →+* RatFunc K)]
    exact (_root_.map_ne_zero _).2 (hζ.neZero').ne
  have h1 : p2L_proj ζ R r (RatFunc.X ^ a) = RatFunc.X ^ a / (R : RatFunc K) *
      ∑ j ∈ Finset.range R, RatFunc.C (ζ ^ ((j : ℤ) * (r - a))) := by
    rw [p2L_proj, div_eq_inv_mul, mul_assoc, Finset.mul_sum (Finset.range R) _ (RatFunc.X ^ a)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : ζ ^ ((j : ℤ) * (r - a)) = ζ ^ ((j : ℤ) * r) * (ζ ^ (-(j : ℤ))) ^ a := by
      rw [← zpow_mul, ← zpow_add₀ hζ0]
      congr 1
      ring
    rw [p2L_rot_zpow _ (zpow_ne_zero _ hζ0), h2, map_mul]
    ring
  refine ⟨h1, ?_⟩
  have h3 : ∑ j ∈ Finset.range R, RatFunc.C (ζ ^ ((j : ℤ) * (r - a))) =
      RatFunc.C (if (R : ℤ) ∣ r - a then (R : K) else 0) := by
    rw [← p2A_root_sum hζ (r - a), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_mul, zpow_natCast]
  rw [h1, h3]
  by_cases h : a ≡ r [ZMOD R]
  · have h4 := Int.modEq_iff_dvd.1 h
    simp only [h, h4, ↓reduceIte]
    rw [map_natCast, div_mul_cancel₀ _ hRF]
  · have h4 : ¬(R : ℤ) ∣ r - a := fun h5 ↦ h (Int.modEq_iff_dvd.2 h5)
    simp only [h, h4, ↓reduceIte, map_zero, mul_zero]

/-- The projector is additive. -/
theorem p2L_proj_sum {ι : Type*} (ζ : K) (R : ℕ) (r : ℤ) (s : Finset ι) (f : ι → RatFunc K) :
    p2L_proj ζ R r (∑ i ∈ s, f i) = ∑ i ∈ s, p2L_proj ζ R r (f i) := by
  simp only [p2L_proj]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.mul_sum]

/-- **"Each `σ_{-j}` commutes with `δ` and fixes the character values. The projector thus commutes
with `δ`"** (l.540-541). -/
theorem p2L_proj_euler (ζ : K) (R : ℕ) (r : ℤ) (f : RatFunc K) :
    p2L_proj ζ R r (p2B_euler K f) = p2B_euler K (p2L_proj ζ R r f) := by
  have hcast : (R : RatFunc K)⁻¹ = RatFunc.C ((R : K)⁻¹) := by rw [map_inv₀, map_natCast]
  rw [p2L_proj, p2L_proj, hcast, p2L_euler_C_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [p2L_euler_C_mul, p2B_rot_euler]

/-! ### The balance function -/

variable (K) in
/-- `U(X) = Σ_{a=-R/2}^{R/2-1} X^a` (l.519-521), for even `R`. -/
noncomputable def p2L_U (R : ℕ) : RatFunc K :=
  ∑ a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2), RatFunc.X ^ a

/-- "The exponents of `U` represent all residue classes exactly once": for even `R > 0` the only
`a ∈ [-R/2, R/2)` with `a ≡ r` modulo `R` is `bal_R(r)`. -/
theorem p2L_exponents {R : ℕ} (hR : 0 < R) (he : Even R) (r a : ℤ) :
    (a ∈ Finset.Ico (-((R : ℤ) / 2)) ((R : ℤ) / 2) ∧ a ≡ r [ZMOD R]) ↔ a = exAA_bal R r := by
  have hRz : (0 : ℤ) < R := by exact_mod_cast hR
  have h2 : 2 * ((R : ℤ) / 2) = R := by
    obtain ⟨m, rfl⟩ := he
    omega
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact (exAA_bal_unique R r a hRz h5.symm (by omega) (by omega)).symm
  · rintro rfl
    have h3 := exAA_bal_range R r hRz
    exact ⟨⟨by omega, by omega⟩, exAA_bal_modEq R r⟩

/-- **(eq:balance-projector).** For even `R > 0`, a primitive `R`-th root of unity `ζ` of `K` and
`r ∈ ℤ`: `R⁻¹ Σ_{j=0}^{R-1} ζ^{jr} σ_{-j} U(X) = X^{bal_R(r)}`. -/
theorem p2L_balance_projector {R : ℕ} (hR : 0 < R) (he : Even R) {ζ : K}
    (hζ : IsPrimitiveRoot ζ R) (r : ℤ) :
    p2L_proj ζ R r (p2L_U K R) = RatFunc.X ^ exAA_bal R r := by
  have hb := (p2L_exponents hR he r (exAA_bal R r)).2 rfl
  rw [p2L_U, p2L_proj_sum, Finset.sum_congr rfl fun a _ ↦ (p2L_proj_zpow hζ hR r a).2,
    Finset.sum_eq_single (exAA_bal R r)]
  · simp only [hb.2, ↓reduceIte]
  · intro a ha hne
    have h : ¬a ≡ r [ZMOD R] := fun h ↦ hne ((p2L_exponents hR he r a).1 ⟨ha, h⟩)
    simp only [h, ↓reduceIte]
  · exact fun h ↦ absurd hb.1 h

/-- "Applying `δ` to (eq:balance-projector) gives the eigenvalue `bal_R(r)` times the projected
monomial" (l.541-543): `R⁻¹ Σ_j ζ^{jr} σ_{-j}(δU) = bal_R(r) X^{bal_R(r)}`. -/
theorem p2L_balance_eigen {R : ℕ} (hR : 0 < R) (he : Even R) {ζ : K}
    (hζ : IsPrimitiveRoot ζ R) (r : ℤ) :
    p2L_proj ζ R r (p2B_euler K (p2L_U K R)) =
      (exAA_bal R r : RatFunc K) * RatFunc.X ^ exAA_bal R r := by
  rw [p2L_proj_euler, p2L_balance_projector hR he hζ, p2L_euler_zpow]

/-- The value at `X = 1` of `c X^a` is `c` ("the monomial is one at `X = 1`"). -/
theorem p2L_eval_one (c : K) (a : ℤ) :
    RatFunc.eval (RingHom.id K) 1 (RatFunc.C c * RatFunc.X ^ a) = c := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [zpow_natCast, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul,
      RatFunc.eval_algebraMap]
    simp
  · set x : RatFunc K := RatFunc.C c * RatFunc.X ^ (-(n : ℤ)) with hx
    have hXn : (RatFunc.X : RatFunc K) ^ n ≠ 0 := pow_ne_zero n RatFunc.X_ne_zero
    have hxd : x = algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) (X ^ n) := by
      rw [hx, zpow_neg, zpow_natCast, RatFunc.algebraMap_C, map_pow, RatFunc.algebraMap_X,
        div_eq_mul_inv]
    have hdvd : x.denom ∣ X ^ n :=
      (RatFunc.denom_dvd (pow_ne_zero n X_ne_zero)).2 ⟨C c, hxd⟩
    have hden : eval₂ (RingHom.id K) 1 x.denom ≠ 0 := by
      obtain ⟨q, hq⟩ := hdvd
      intro h0
      have h1 := congrArg (eval₂ (RingHom.id K) 1) hq
      rw [eval₂_mul, h0, zero_mul, eval₂_pow, eval₂_X, one_pow] at h1
      exact one_ne_zero h1
    have hmul : x * algebraMap K[X] (RatFunc K) (X ^ n) = algebraMap K[X] (RatFunc K) (C c) := by
      rw [hxd, div_mul_cancel₀]
      exact RatFunc.algebraMap_ne_zero (pow_ne_zero n X_ne_zero)
    have h1 := congrArg (RatFunc.eval (RingHom.id K) 1) hmul
    rw [RatFunc.eval_mul _ _ hden (by rw [RatFunc.denom_algebraMap]; simp),
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at h1
    simpa using h1

/-- **(eq:balance-eigenvalue).** For even `R > 0`, a primitive `R`-th root of unity `ζ` of `K` and
`r ∈ ℤ`: `bal_R(r) = R⁻¹ Σ_{j=0}^{R-1} ζ^{jr} σ_{-j}(δU) |_{X=1}`. -/
theorem p2L_balance_eigenvalue {R : ℕ} (hR : 0 < R) (he : Even R) {ζ : K}
    (hζ : IsPrimitiveRoot ζ R) (r : ℤ) :
    (exAA_bal R r : K) =
      RatFunc.eval (RingHom.id K) 1 (p2L_proj ζ R r (p2B_euler K (p2L_U K R))) := by
  rw [p2L_balance_eigen hR he hζ, ← map_intCast (RatFunc.C : K →+* RatFunc K), p2L_eval_one]

/-- **"In particular `a_{n,k}` is this eigenvalue for `R = R_n` and `r = b_{n,k}`"** (l.550-551):
for `n ≥ 1` and a primitive `2^{9n}`-th root of unity `ζ` of `K`, `a_{n,k}` is the value at `X = 1`
of `R_n⁻¹ Σ_j ζ^{j b_{n,k}} σ_{-j}(δU)`, and `δ` acts by `a_{n,k}` on the projected monomial. -/
theorem p2L_arr_eigenvalue (n : ℕ) (hn : 1 ≤ n) (k : ℕ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 ^ (9 * n))) :
    (exAR_arr n k : K) = RatFunc.eval (RingHom.id K) 1
        (p2L_proj ζ (2 ^ (9 * n)) (p2L_b n k) (p2B_euler K (p2L_U K (2 ^ (9 * n))))) ∧
      p2B_euler K (p2L_proj ζ (2 ^ (9 * n)) (p2L_b n k) (p2L_U K (2 ^ (9 * n)))) =
        (exAR_arr n k : RatFunc K) *
          p2L_proj ζ (2 ^ (9 * n)) (p2L_b n k) (p2L_U K (2 ^ (9 * n))) := by
  have hR : 0 < 2 ^ (9 * n) := by positivity
  have he : Even (2 ^ (9 * n)) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hb : exAA_bal ((2 ^ (9 * n) : ℕ) : ℤ) (p2L_b n k) = exAR_arr n k := by
    push_cast
    exact p2L_bal_b n hn k
  constructor
  · rw [← p2L_balance_eigenvalue hR he hζ, hb]
  · rw [p2L_balance_projector hR he hζ, p2L_euler_zpow, hb]

end field

/-- **The paper's case** `ℚ̄(X)/ℚ̄(X^R)`, `R ≥ 1` (l.506-513): it is the Picard–Vessiot extension of
`δY = Y`, its constants are `ℚ̄`, and its differential Galois group is cyclic of order `R`,
consisting of the substitutions `X ↦ ζ_R^j X` for a primitive `R`-th root of unity `ζ_R ∈ ℚ̄`. -/
theorem p2L_balance_field_paper (R : ℕ) (hR : 0 < R) :
    p2PV_IsPicardVessiot (p2B_powField (AlgebraicClosure ℚ) R)
        (fun _ : Unit ↦ p2B_euler (AlgebraicClosure ℚ))
        (fun _ : Unit ↦ (1 : Matrix Unit Unit (p2B_powField (AlgebraicClosure ℚ) R))) ∧
      p2PV_constants (fun _ : Unit ↦ p2B_euler (AlgebraicClosure ℚ)) =
        (algebraMap (AlgebraicClosure ℚ) (RatFunc (AlgebraicClosure ℚ))).fieldRange ∧
      IsCyclic (p2PV_dGal (p2B_powField (AlgebraicClosure ℚ) R)
        (fun _ : Unit ↦ p2B_euler (AlgebraicClosure ℚ))) ∧
      Nat.card (p2PV_dGal (p2B_powField (AlgebraicClosure ℚ) R)
        (fun _ : Unit ↦ p2B_euler (AlgebraicClosure ℚ))) = R ∧
      ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ R ∧
        ∃ e : Multiplicative (ZMod R) ≃* p2PV_dGal (p2B_powField (AlgebraicClosure ℚ) R)
            (fun _ : Unit ↦ p2B_euler (AlgebraicClosure ℚ)),
          ∀ (j : ZMod R) (f : RatFunc (AlgebraicClosure ℚ)),
            (e (Multiplicative.ofAdd j) : RatFunc (AlgebraicClosure ℚ)
              ≃ₐ[p2B_powField (AlgebraicClosure ℚ) R] RatFunc (AlgebraicClosure ℚ)) f =
              p2B_rot (ζ ^ j.val) f := by
  have hne : NeZero R := ⟨hR.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) R
  obtain ⟨-, h1, h2, h3, h4, -, h5⟩ := p2L_balance_field hR hζ
  exact ⟨h1, h2, h3, h4, ζ, hζ, h5⟩

end Ising3D
