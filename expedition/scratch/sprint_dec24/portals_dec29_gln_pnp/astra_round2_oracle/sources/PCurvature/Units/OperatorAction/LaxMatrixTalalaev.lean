import PCurvature.Units.OperatorAction.Contractions
import PCurvature.Units.OperatorAction.NormalOrdering
import Mathlib.Algebra.Module.LinearMap.Rat

noncomputable section
namespace PCurvatureTheory.Diag.Action
open Matrix PowerSeries Finset
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {k s : ℕ}

def ops : (Symb K ι)⟦X⟧ →+ (Module.End K (MvPolynomial ι K))⟦X⟧ :=
  .mk' (fun f => mk fun n => op (coeff n f)) fun f g => by ext1; simp

@[simp] theorem coeff_ops (f : (Symb K ι)⟦X⟧) (n) : coeff n (ops f) = op (coeff n f) := coeff_mk n fun n => op (coeff n f)

theorem ops_neg_mul (f : (Symb K ι)⟦X⟧) (x) : ops (-f) * x = -(ops f * x) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul])

@[simp] theorem ops_C (f : Symb K ι) : ops (C f) = C (op f) := by ext1; simp [coeff_C, apply_ite op]

def pd (i : ι ⊕ ι) : Derivation ℚ (Symb K ι)⟦X⟧ (Symb K ι)⟦X⟧ :=
  .mk' (AddMonoidHom.mk' (fun f : (Symb K ι)⟦X⟧ => mk fun n => MvPolynomial.pderiv i (coeff n f)) fun f g => by ext1; simp).toRatLinearMap
    fun f g => by
      rw [smul_eq_mul g, mul_comm g]; ext1
      simp [coeff_mul, sum_add_distrib, mul_comm (MvPolynomial.pderiv _ _)]

@[simp] theorem coeff_partialDeriv₂ (i) (f : (Symb K ι)⟦X⟧) (n) : coeff n (pd i f) = MvPolynomial.pderiv i (coeff n f) :=
  coeff_mk n fun n => MvPolynomial.pderiv i (coeff n f)

theorem partialDeriv_C (i) (f : Symb K ι) : pd i (C f) = C (MvPolynomial.pderiv i f) := by
  ext1; simp [coeff_C, apply_ite (MvPolynomial.pderiv i)]

variable (K k s) in
abbrev scalars : K⟦X⟧ →+* (Symb K (Fin k × Fin s))⟦X⟧ := PowerSeries.map MvPolynomial.C

variable (π : K) (γ : Fin s → K)

variable (k) in
def left : Normal ops ((create K k s).map C) ((loweringSymbolMatrix k π γ).map C) (Set.range (scalars K k s)) where
  D a j := pd (.inl (a, j))
  u_mul a j f := by
    simp only [Matrix.map_apply, ops_C]; ext1; simp only [coeff_C_mul, coeff_ops, map_add, coeff_partialDeriv₂]
    simp [loweringSymbolMatrix, add_mul, inr_mul_op, op_C, MvPolynomial.C_mul', add_assoc, apply_ite op]
  D_ξ a j i b := by by_cases h : b = a <;> by_cases h' : i = j <;> simp [partialDeriv_C, create, h, h']
  D_u a j b i := by simp [partialDeriv_C, loweringSymbolMatrix]
  D_Z a j := by rintro _ ⟨z, rfl⟩; ext1; simp
  one := by simpa using ops_C (1 : Symb K (Fin k × Fin s))
  mul_u a j f := by
    simp only [Matrix.map_apply, ops_C]; ext1; simp only [coeff_C_mul, coeff_mul_C, coeff_ops]
    simp [loweringSymbolMatrix, add_mul, mul_add, op_inr_mul, op_inr, op_C, MvPolynomial.C_mul', apply_ite op]
  ξ_mul j a f := by ext1; simp [create, op_inl_mul, op_inl]
  Z_mul := by rintro _ ⟨z, rfl⟩ f; ext1; simp [coeff_mul, op_C, MvPolynomial.C_mul']

variable (k) in
def right : Normal (MulOpposite.opAddEquiv.toAddMonoidHom.comp ops) ((loweringSymbolMatrix k π γ).map C)ᵀ ((create K k s).map C)ᵀ
    (Set.range (scalars K k s)) where
  D a j := pd (.inr (a, j))
  u_mul a j f := congrArg MulOpposite.op <| by ext1; simp [create, op_mul_inl]
  D_ξ a j i b := by by_cases h : b = a <;> by_cases h' : i = j <;> simp [partialDeriv_C, loweringSymbolMatrix, h, h']
  D_u a j b i := by simp [partialDeriv_C, create]
  D_Z a j := by rintro _ ⟨z, rfl⟩; ext1; simp
  one := congrArg MulOpposite.op (left k π γ).one
  mul_u a j f := congrArg MulOpposite.op ((left k π γ).ξ_mul j a f)
  ξ_mul j a f := congrArg MulOpposite.op ((left k π γ).mul_u a j f)
  Z_mul := by
    rintro _ ⟨z, rfl⟩ f; rw [mul_comm]; refine congrArg MulOpposite.op ?_
    ext1; simp [coeff_mul, op_C, mul_comm (coeff _ f), MvPolynomial.C_mul']

variable {B B' : Matrix (Fin s) (Fin s) K}

theorem res_spec (h : IsUnit B.det) : res B * (scalar _ X + B.map C) = 1 ∧ (scalar _ X + B.map C) * res B = 1 := by
  have : IsUnit (scalar _ X + B.map C).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det]; convert h
    ext; simp [diagonal_apply, apply_ite constantCoeff]
  exact ⟨nonsing_inv_mul _ this, mul_nonsing_inv _ this⟩

theorem deriv_mul {R α β δ : Type*} [CommRing R] [Fintype β] (M : Matrix α β R⟦X⟧) (N : Matrix β δ R⟦X⟧) :
    (M * N).map (derivative (R := R)) = M.map (derivative (R := R)) * N + M * N.map (derivative (R := R)) := by
  ext1; simp [mul_apply, sum_add_distrib, add_comm, mul_comm]

theorem deriv_res (h : IsUnit B.det) : (res B).map (derivative (R := K)) = -(res B * res B) := by
  have e : (scalar _ X + B.map C).map (derivative (R := K)) = 1 := by
    ext1; simp [diagonal_apply, one_apply, apply_ite (derivative (R := K))]
  have := deriv_mul (res B) (scalar _ X + B.map C)
  rw [(res_spec h).1, e, show Matrix.map 1 (derivative (R := K)) = (0 : Matrix (Fin s) (Fin s) _) by
    ext1; simp [one_apply, apply_ite (derivative (R := K))]] at this
  refine eq_neg_of_add_eq_zero_left ?_
  simpa only [add_mul, mul_assoc, (res_spec h).2, mul_one, zero_mul] using congr($this.symm * res B)

theorem twist_mem (a b) : (twist k π).map (fun c => C (MvPolynomial.C c)) a b ∈ Set.range (scalars K k s) := ⟨C _, map_C _ _⟩

abbrev Master (L : Matrix (Fin (k + 1)) (Fin (k + 1)) (Symb K ι)⟦X⟧) := ∀ N, ((rem L N).coeff k, grad L N) ∈ rankOne L

variable {π γ} {L : Matrix (Fin (k + 1)) (Fin (k + 1)) (Symb K (Fin (k + 1) × Fin s))⟦X⟧}

theorem ops_rem (h : IsUnit B.det) (hL : L = lax (k + 1) π γ (res B)) (M : Master L) (N i : ℕ) :
    ops ((rem L (N + 1)).coeff i) = ops ((.X * rem L N).coeff i) + ops (derivative ((rem L N).coeff i)) -
      ops (L.charpoly.coeff i) * ops ((rem L N).coeff k) := by
  have := (left (k + 1) π γ).mul (ρ := (res B).map (scalars K _ s)) (ρ' := (res B).map (scalars K _ s)) (twist_mem π)
    (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) (z := ((rem L N).coeff k, grad L N)) (by subst hL; exact M N) i
  rw [← lax, ← hL] at this
  have e : L.map (derivative (R := Symb K _)) =
      (loweringSymbolMatrix (k + 1) π γ).map C * ((res B).map (derivative (R := K))).map (scalars K (k + 1) s) * (create K (k + 1) s).map C := by
    ext : 2; simp [hL, lax, mul_apply, coeff_derivative, mul_comm (create _ _ _ _ _)]
  rw [this, derivation_rem, e, deriv_res h, Matrix.map_neg _ (map_neg _), Matrix.map_mul, rem]
  simp only [Matrix.mul_neg, Matrix.neg_mul, trace_neg, Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_neg_eq_add]
  rw [← map_add, ← map_sub]; exact congrArg ops (by ring)

theorem commute_top (h : IsUnit B.det) (h' : IsUnit B'.det) {c : K} (e : B' = B + scalar _ c) (hL : L = lax (k + 1) π γ (res B))
    (M : Master L) (b : Fin (k + 1)) (N : ℕ) : Commute (C (op (ham π γ B' b))) (ops ((rem L N).coeff k)) := by
  let φ : K⟦X⟧ →+* K⟦X⟧ := C.comp constantCoeff
  let ρ := φ.mapMatrix (res B')
  have E : φ.mapMatrix (scalar _ X + B'.map C) = (scalar _ X + B.map C) + (C c - X) • 1 := by
    ext i j : 1; by_cases h : i = j <;> simp [φ, e, h, one_apply]; ring
  have h1 := congrArg φ.mapMatrix (res_spec h').1
  have h2 := congrArg φ.mapMatrix (res_spec h').2
  rw [map_mul, map_one, E] at h1 h2
  have e1 : res B - ρ = (C c - X) • (res B * ρ) := sub_eq_of_eq_add' <| by
    have := congr(res B * $h2.symm)
    rwa [← mul_assoc, mul_add, (res_spec h).1, add_mul, Matrix.mul_smul, mul_one, one_mul, Matrix.smul_mul] at this
  have e2 : res B - ρ = (C c - X) • (ρ * res B) := sub_eq_of_eq_add' <| by
    have := congr($h1.symm * res B)
    rwa [mul_assoc, add_mul, (res_spec h).2, mul_add, Matrix.smul_mul, mul_one, one_mul, Matrix.mul_smul] at this
  let S := scalars K (k + 1) s
  have up {a b : Matrix (Fin s) (Fin s) K⟦X⟧} (e : res B - ρ = (C c - X) • (a * b)) :
      (res B).map S - ρ.map S = S (C c - X) • (a.map S * b.map S) := by
    rw [← Matrix.map_sub _ (map_sub _), e, ← Matrix.map_mul]; ext1; exact map_mul S _ _
  have ht : S (C c - X) ≠ 0 := fun h => by simpa [S] using congr(coeff 1 $h)
  subst hL
  have := (left (k + 1) π γ).commute (right (k + 1) π γ) (ρ := ρ.map S) (ρ' := (res B).map S) (twist_mem π)
    (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) (mul_right_injective₀ ht) (up e1) (up e2) (M N) (grad_comm _ N) b.rev
  have l : lax (k + 1) π γ ρ = (lax (k + 1) π γ (res B')).map (C.comp constantCoeff) := by
    have (f : K⟦X⟧) : constantCoeff (scalars K (k + 1) s f) = .C (constantCoeff f) := rfl
    ext1; simp [lax, mul_apply, ρ, φ, this]
  rw [← lax, l, charpoly_map, Polynomial.coeff_map] at this
  rw [← ops_C, ham, map_neg, map_neg]
  exact (Subring.centralizer {_}).neg_mem (x := ops _) (by rintro _ rfl; exact this.symm) _ rfl |>.symm

theorem commute_hamiltonian (h : IsUnit B.det) (h' : IsUnit B'.det) {c : K} (e : B' = B + scalar _ c) (M : Master (lax (k + 1) π γ (res B)))
    (b a : Fin (k + 1)) : Commute (op (ham π γ B' b)) (op (ham π γ B a)) := by
  have top := commute_top h h' e rfl M b
  have step := ops_rem h rfl M
  generalize op (ham π γ B' b) = T at top ⊢
  rw [ham]; generalize lax (k + 1) π γ (res B) = L at top step ⊢
  have iff (f) : Commute (C T) (ops f) ↔ ∀ n, Commute T (op (coeff n f)) := by simp [commute_iff_eq, PowerSeries.ext_iff]
  have χ (i) (hi : i ≤ k) : (rem L (k + 1)).coeff i = -L.charpoly.coeff i := by simp [rem_succ, show i ≠ k + 1 by omega]
  have (i) (hi : i ≤ k) : ∀ N, Commute (C T) (ops ((rem L N).coeff i)) := by
    induction hi using Nat.decreasingInduction with
    | self => exact top
    | of_succ i hi ih =>
      intro N
      have d : Commute (C T) (ops (derivative ((rem L N).coeff (i + 1)))) := (iff _).2 fun n => by
        rw [coeff_derivative, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, map_nsmul]
        exact ((iff _).1 (ih N) _).smul_right _
      convert ((ih (N + 1)).sub_right d).sub_right ((ih (k + 1)).mul_right (top N)) using 1
      rw [χ _ hi, step, Polynomial.coeff_X_mul, ops_neg_mul, sub_right_comm _ (_ * _), add_sub_cancel_right, sub_neg_eq_add, sub_add_cancel]
  have := (iff _).1 (this a.rev a.rev.is_le (k + 1)) 0
  rwa [χ _ a.rev.is_le, map_neg, coeff_zero_eq_constantCoeff_apply] at this

end PCurvatureTheory.Diag.Action
