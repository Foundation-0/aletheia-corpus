import Ising.PaperII.MagneticField.Activity.NegMain
import Ising.PaperII.MagneticField.CartierSystems.Main

/-!
# Stage ExAO, third run: the affine-coordinate criterion in full

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:affine-dichotomy (tex 872-878, inventory J81) and the part of its proof that uses the
joint automaticity of the scaled array `b*` (tex 4139, inventory J134; tex 4103, inventory
J128; the last sentences of tex 4141, inventory J135).

The second run of the stage reduced everything to one statement: for fixed `j` the sequence
`n ↦ β_{n,j} mod 2^p` is automatic, where `β_{n,j} = [X^j] B_n(1 - X)` are the coefficients of
`B_n` in the `(1 - y)` basis. Stage ExAN proves it (`exAN_beta_col_isAuto`, from Theorem
field:transform (d) at precision `p + 2j` and the exact division by `4^j`). Hence:

* `exAO_beta_isAuto`, `exAO_beta_div`: the sequence `n ↦ β_{n,j} mod 2^p` is automatic, and
  its residue is the residue of `b*_{n,j}` modulo `2^{p+2j}` divided by `4^j`;
* `exAO_affine_beta_expansion`: for odd `a` and even `c` only `j < p` survive the affine
  substitution;
* `exAO_affine_auto_odd`, `exAO_affine_auto`: the positive half of the criterion (`c` even,
  every `a`);
* **`exAO_affine_dichotomy`**: Theorem field:affine-dichotomy (a), the plan's statement;
* **`exAO_specialization`**: Theorem field:affine-dichotomy (b) for every integer `t`;
  `exAO_specialization_congr`, `exAO_specialization_zmod`, `exAO_specialization_padic`: the
  sequence depends on `t mod 2^p` only, and the statement for a residue `t ∈ ℤ/2^p` and for a
  genuine `2`-adic integer `t ∈ ℤ_2`;
* `exAO_affine_auto_succ`, `exAO_affine_dichotomy_succ`: the criterion for the rows `n ≥ 1`
  only (no statement about the unused index `0`);
* `exAO_bstar_array_eq`, `exAO_scaled_isAuto`, `exAO_scaled_beta_isAuto`,
  `exAO_scaled_vs_unscaled`: the scaled array
  `b*_{n,j} = [X^j] B_n(1 - 4X)` is jointly automatic, the unscaled array
  `β_{n,j} = [X^j] B_n(1 - X)` is not (tex 4103).

Arrays are functions `(Fin 2 → ℕ) → ZMod (2^p)` (index `0` is `n`, index `1` is `j`),
sequences are arrays on `ℕ^1` (`cubAL_ofSeq`), "automatic" is `cubAL_IsAuto` (finite binary
kernel). The row `n = 0`, which the paper does not use, is zero by the convention
`exAE_B 0 = 0`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### The `(1 - y)` basis: the sequences `n ↦ β_{n,j}` -/

/-- **For fixed `j`, the sequence `n ↦ β_{n,j} mod 2^p` is automatic** (paper tex 4139,
inventory J134: "For fixed `j` the sequence `n ↦ β_{n,j} mod 2^p` is automatic by theorem
field:transform at precision `p + 2j` followed by the fixed exact division by `4^j`"). Here
`β_{n,j} = exAJ_beta n j = [X^j] B_n(1 - X)`; this is stage ExAN's `exAN_beta_col_isAuto`. -/
theorem exAO_beta_isAuto (p j : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p))) :=
  exAN_beta_col_isAuto p j

/-- **The scaled array is the array of Theorem field:transform**: for all `n, j` (the row
`n = 0` and the entries `j > 2n` included, where both sides vanish), the entry of
`exAN_bstarArr p` is the residue of `b*_{n,j} = [X^j] B_n(1 - 4X)` modulo `2^p`. -/
theorem exAO_bstar_array_eq (p : ℕ) (nj : Fin 2 → ℕ) :
    exAN_bstarArr p nj = ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)) := by
  simp only [exAN_bstarArr]
  congr 1
  rcases Nat.eq_zero_or_pos (nj 0) with h0 | hn
  · rw [h0, exAJ_bstarExt_zero_left, exAJ_bstar, exAO_B_zero, zero_comp, coeff_zero]
  · exact exAJ_bstarExt_of_pos (nj 0) hn (nj 1)

/-- **The fixed exact division by `4^j`** (paper tex 4139 and tex 856: "divide by `4^j` with
the corresponding precision loss"): `b*_{n,j} = 4^j β_{n,j}`, and the residue of `β_{n,j}`
modulo `2^p` is obtained from the residue of `b*_{n,j}` modulo `2^{p+2j}` (an entry of the
automatic array of Theorem field:transform at precision `p + 2j`) by dividing its least
nonnegative representative by `4^j`. -/
theorem exAO_beta_div (p n j : ℕ) :
    exAJ_bstar n j = 4 ^ j * exAJ_beta n j ∧
    ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) =
      (((exAN_bstarArr (p + 2 * j) ![n, j]).val / 4 ^ j : ℕ) : ZMod (2 ^ p)) := by
  refine ⟨exAJ_bstar_eq n j, ?_⟩
  rw [exAO_bstar_array_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exAJ_bstar_eq, exAN_div_four_pow]

/-- **Only `j < p` survive the affine substitution** (paper tex 4139, inventory J134: "Since
`1 - a - cX` is even coefficientwise, only `j < p` survive after the affine substitution"):
for odd `a` and even `c`, with `B_n(y) = Σ_j β_{n,j} (1 - y)^j`,
`[X^i] B_n(a + cX) ≡ Σ_{j < p} β_{n,j} [X^i] (1 - a - cX)^j (mod 2^p)`. -/
theorem exAO_affine_beta_expansion (a c : ℤ) (ha : Odd a) (hc : Even c) (p n i : ℕ) :
    ((((exAE_B n).comp (C a + C c * X)).coeff i : ℤ) : ZMod (2 ^ p)) =
      ∑ j ∈ Finset.range p, ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) *
        ((((C (1 - a) + C (-c) * X : ℤ[X]) ^ j).coeff i : ℤ) : ZMod (2 ^ p)) := by
  have hcomp : ((exAE_B n).comp (1 - X)).comp (C (1 - a) + C (-c) * X) =
      (exAE_B n).comp (C a + C c * X) := by
    rw [comp_assoc, sub_comp, one_comp, X_comp, C_sub, C_neg, C_1]
    congr 1
    ring
  rw [← hcomp, exAO_even_comp_coeff ((exAE_B n).comp (1 - X)) (1 - a) (-c)
    (Odd.sub_odd odd_one ha) hc.neg p i]
  rfl

/-! ### Theorem field:affine-dichotomy -/

/-- **The positive half for `c` even and `a` odd** (paper tex 4139, inventory J134: "The
resulting fixed finite sum of automatic sequences times fixed polynomials is jointly
automatic"): for odd `a`, even `c` and every `p`, the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic. -/
theorem exAO_affine_auto_odd (a c : ℤ) (ha : Odd a) (hc : Even c) (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_affine_auto_of_beta p (fun j _ ↦ exAN_beta_col_isAuto p j) a c ha hc

/-- **Theorem field:affine-dichotomy, the positive half** (paper tex 872-878; proof tex
4139-4141): for every integer `a`, every EVEN integer `c` (`c = 0` included) and every `p`,
the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic. -/
theorem exAO_affine_auto (a c : ℤ) (hc : Even c) (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  rcases Int.even_or_odd a with ha | ha
  · exact exAO_affine_auto_even a c ha hc p
  · exact exAO_affine_auto_odd a c ha hc p

/-- **Theorem field:affine-dichotomy (a)** (paper tex 872-878, inventory J81; the plan's
statement): "For fixed integers `a, c` and `p ≥ 1`, the array
`(n, j) ↦ [X^j] B_n(a + cX) (mod 2^p)` is jointly 2-automatic if and only if `c` is even. Here
`X` is a formal coordinate, and `c = 0` is included." Jointly 2-automatic means that the
binary kernel of the two-index array is finite; index `0` is `n`, index `1` is `j`; the row
`n = 0`, which the paper does not use, is zero (`exAO_affine_dichotomy_succ` is the same
statement for the rows `n ≥ 1` only). The hypothesis `p ≥ 1` is needed for "only if" (the
ring `ℤ/2^0` is trivial). -/
theorem exAO_affine_dichotomy (a c : ℤ) (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c :=
  ⟨exAO_affine_even_of_auto a c p hp, fun hc ↦ exAO_affine_auto a c hc p⟩

/-- The positive half on the paper's range `n ≥ 1` (independent of the convention at the
index `0`): for even `c` the array `(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p` is jointly
2-automatic. -/
theorem exAO_affine_auto_succ (a c : ℤ) (hc : Even c) (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_shift_isAuto _ (exAO_affine_auto a c hc p)

/-- **Theorem field:affine-dichotomy (a) on the paper's range `n ≥ 1`**: for all integers
`a, c` and every `p ≥ 1`, the array of the rows `B_1, B_2, …`, written
`(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p`, is jointly 2-automatic if and only if `c` is even.
No statement about the unused index `0` is involved. -/
theorem exAO_affine_dichotomy_succ (a c : ℤ) (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
      Even c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ exAO_affine_auto_succ a c hc p⟩
  by_contra hc
  exact exAO_affine_not_auto_succ a c (Int.not_even_iff_odd.1 hc) p hp h

/-! ### The specialisations -/

/-- **Theorem field:affine-dichotomy (b)** (paper tex 872-878, inventory J81; the plan's
statement): "In particular, every fixed 2-adic specialization `n ↦ B_n(t) mod 2^p` is
automatic, given `t mod 2^p`." For every integer `t` and every `p`, the sequence
`n ↦ B_n(t) mod 2^p` has a finite binary kernel. It depends on `t mod 2^p` only
(`exAO_specialization_congr`), so that this is the statement for every 2-adic integer
(`exAO_specialization_padic`). The proof is the case `c = 0` of the criterion (tex 4141). -/
theorem exAO_specialization (t : ℤ) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) :=
  exAO_specialization_of_beta p (fun j _ ↦ exAN_beta_col_isAuto p j) t

/-- The image in a commutative ring `R` of the value of an integer polynomial at an integer
`t` is its value at the image of `t`. -/
theorem exAO_aeval_intCast (P : ℤ[X]) (t : ℤ) (R : Type*) [CommRing R] :
    ((aeval t P : ℤ) : R) = aeval (t : R) P := by
  have h := aeval_algebraMap_apply (A := ℤ) R t P
  rw [eq_intCast, eq_intCast] at h
  exact h.symm

/-- **"Given `t mod 2^p`"** (paper tex 878 and tex 4141: "A fixed 2-adic integer is specified
modulo `2^p` by an ordinary integer"): the residue of `B_n(t)` modulo `2^p` depends on the
residue of `t` modulo `2^p` only. -/
theorem exAO_specialization_congr (t s : ℤ) (p : ℕ)
    (h : ((t : ℤ) : ZMod (2 ^ p)) = ((s : ℤ) : ZMod (2 ^ p))) (n : ℕ) :
    ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) = ((aeval s (exAE_B n) : ℤ) : ZMod (2 ^ p)) := by
  rw [exAO_aeval_intCast, exAO_aeval_intCast, h]

/-- Theorem field:affine-dichotomy (b) for a residue: for every `τ ∈ ℤ/2^p` the sequence
`n ↦ B_n(τ) ∈ ℤ/2^p` is automatic. -/
theorem exAO_specialization_zmod (p : ℕ) (τ : ZMod (2 ^ p)) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ aeval τ (exAE_B n)) := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective τ
  have h := exAO_specialization t p
  have e : (fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) =
      fun n : ℕ ↦ aeval ((t : ℤ) : ZMod (2 ^ p)) (exAE_B n) :=
    funext fun n ↦ exAO_aeval_intCast (exAE_B n) t (ZMod (2 ^ p))
  rw [e] at h
  exact h

/-- **Theorem field:affine-dichotomy (b) for a 2-adic integer** (paper tex 878: "every fixed
2-adic specialization `n ↦ B_n(t) mod 2^p` is automatic"): for every `t ∈ ℤ_2` and every `p`,
the sequence of the residues modulo `2^p` of the 2-adic integers `B_n(t)` (the reduction
`ℤ_2 → ℤ/2^p` is Mathlib's `PadicInt.toZModPow p`) has a finite binary kernel. -/
theorem exAO_specialization_padic (t : PadicInt 2) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ PadicInt.toZModPow p (aeval t (exAE_B n))) := by
  have h := exAO_specialization_zmod p (PadicInt.toZModPow p t)
  have e : (fun n : ℕ ↦ aeval (PadicInt.toZModPow p t) (exAE_B n)) =
      fun n : ℕ ↦ PadicInt.toZModPow p (aeval t (exAE_B n)) :=
    funext fun n ↦ aeval_algHom_apply (PadicInt.toZModPow p).toIntAlgHom t (exAE_B n)
  rw [e] at h
  exact h

/-! ### The scaled and the unscaled array -/

/-- **The scaled array is jointly automatic** (paper tex 4103, first half; Theorem
field:transform (d), stage ExAN): for every `p` the array
`(n, j) ↦ b*_{n,j} mod 2^p`, `b*_{n,j} = [X^j] B_n(1 - 4X) = 4^j β_{n,j}`, is produced by the
explicit finite system `exAN_bstarSys p` and has a finite binary kernel. -/
theorem exAO_scaled_isAuto (p : ℕ) :
    cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p)
      (fun nj : Fin 2 → ℕ ↦ ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) ∧
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦ ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have e : exAN_bstarArr p =
      fun nj : Fin 2 → ℕ ↦ ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)) :=
    funext fun nj ↦ exAO_bstar_array_eq p nj
  have h := exAN_bstar_auto p
  rw [e] at h
  exact ⟨h.1, h.2.2.2.1⟩

/-- The scaled array written with the coefficients of the `(1 - y)` basis: for every `p` the
array `(n, j) ↦ 4^j β_{n,j} mod 2^p` is jointly 2-automatic. -/
theorem exAO_scaled_beta_isAuto (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((4 ^ nj 1 * exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have h := (exAO_scaled_isAuto p).2
  have e : (fun nj : Fin 2 → ℕ ↦ ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) =
      fun nj : Fin 2 → ℕ ↦ ((4 ^ nj 1 * exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)) :=
    funext fun nj ↦ by rw [exAJ_bstar_eq]
  rw [e] at h
  exact h

/-- **The scaled array is automatic, the unscaled one is not** (paper tex 4103, inventory
J128: "The scaled moment array in theorem field:transform is automatic, whereas the
corresponding unscaled array is not"). With `B_n(y) = Σ_j β_{n,j} (1 - y)^j` and
`b*_{n,j} = 4^j β_{n,j}`: for every `p ≥ 1` the array `(n, j) ↦ 4^j β_{n,j} mod 2^p` has a
finite binary kernel, and the array `(n, j) ↦ β_{n,j} mod 2^p` has not. (These are the affine
coordinates `(a, c) = (1, -4)` and `(1, -1)` of Theorem field:affine-dichotomy.) -/
theorem exAO_scaled_vs_unscaled (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((4 ^ nj 1 * exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) ∧
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦ ((exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  ⟨exAO_scaled_beta_isAuto p, exAO_beta_not_auto p hp⟩

end Ising3D
