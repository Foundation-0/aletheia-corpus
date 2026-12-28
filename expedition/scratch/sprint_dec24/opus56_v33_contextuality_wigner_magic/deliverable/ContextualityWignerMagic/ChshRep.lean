import ContextualityWignerMagic.Core

/-!
# Tsirelson bound and rigidity in rational inner-product spaces
-/

namespace ContextualityWignerMagic

/-! ## Rational inner-product spaces -/

/-- A rational vector space with a positive-definite symmetric form. Only the laws used
below are recorded. -/
structure QSpace (V : Type) where
  zero : V
  add : V → V → V
  smul : Rat → V → V
  ip : V → V → Rat
  ip_comm : ∀ u v, ip u v = ip v u
  ip_add : ∀ u v w, ip (add u v) w = ip u w + ip v w
  ip_smul : ∀ c u w, ip (smul c u) w = c * ip u w
  ip_nonneg : ∀ v, 0 ≤ ip v v
  definite : ∀ v, ip v v = 0 → v = zero

namespace QSpace
variable {V : Type} (Q : QSpace V)

/-- Difference. -/
def sub (u v : V) : V := Q.add u (Q.smul (-1) v)

theorem ip_sub (u v w : V) : Q.ip (Q.sub u v) w = Q.ip u w - Q.ip v w := by
  unfold sub; rw [Q.ip_add, Q.ip_smul]; grind
theorem ip_add_right (u v w : V) : Q.ip w (Q.add u v) = Q.ip w u + Q.ip w v := by
  rw [Q.ip_comm, Q.ip_add, Q.ip_comm u, Q.ip_comm v]
theorem ip_sub_right (u v w : V) : Q.ip w (Q.sub u v) = Q.ip w u - Q.ip w v := by
  rw [Q.ip_comm, Q.ip_sub, Q.ip_comm u, Q.ip_comm v]
theorem ip_smul_right (c : Rat) (u w : V) : Q.ip w (Q.smul c u) = c * Q.ip w u := by
  rw [Q.ip_comm, Q.ip_smul, Q.ip_comm u]
theorem ip_zero_left (w : V) (h : Q.ip Q.zero Q.zero = 0) : Q.ip Q.zero w = 0 := by
  have h1 := Q.ip_nonneg (Q.add (Q.smul (Q.ip Q.zero w) Q.zero) (Q.smul 0 w))
  have h2 := Q.ip_nonneg (Q.add (Q.smul (-(1 + Q.ip w w)) Q.zero) (Q.smul (Q.ip Q.zero w) w))
  simp only [Q.ip_add, Q.ip_smul, Q.ip_add_right, Q.ip_smul_right, Q.ip_comm w Q.zero, h] at h1 h2
  have h3 := rat_sq_nonneg (Q.ip Q.zero w)
  have h4 := Rat.mul_nonneg h3 (Q.ip_nonneg w)
  exact rat_mul_self_eq_zero (by grind)

/-- Cauchy-Schwarz over the rationals, without square roots. -/
theorem cauchy_schwarz (u v : V) : Q.ip u v * Q.ip u v ≤ Q.ip u u * Q.ip v v := by
  by_cases h : Q.ip u u = 0
  · have hz := Q.definite u h
    subst hz
    have h1 := Q.ip_zero_left v h
    rw [h1, h]; grind
  · have hp : 0 < Q.ip u u := by have := Q.ip_nonneg u; grind
    have h1 := Q.ip_nonneg (Q.add (Q.smul (Q.ip u u) v) (Q.smul (-(Q.ip u v)) u))
    simp only [Q.ip_add, Q.ip_smul, Q.ip_add_right, Q.ip_smul_right, Q.ip_comm v u] at h1
    refine Rat.le_of_mul_le_mul_left (c := Q.ip u u) ?_ hp
    grind
end QSpace

/-- Two pairs of commuting symmetric linear involutions. -/
structure ChshRep {V : Type} (Q : QSpace V) where
  A : Bool → V → V
  B : Bool → V → V
  addA : ∀ i u v, A i (Q.add u v) = Q.add (A i u) (A i v)
  smulA : ∀ i c v, A i (Q.smul c v) = Q.smul c (A i v)
  addB : ∀ i u v, B i (Q.add u v) = Q.add (B i u) (B i v)
  smulB : ∀ i c v, B i (Q.smul c v) = Q.smul c (B i v)
  symA : ∀ i u v, Q.ip (A i u) v = Q.ip u (A i v)
  symB : ∀ i u v, Q.ip (B i u) v = Q.ip u (B i v)
  invA : ∀ i v, A i (A i v) = v
  invB : ∀ i v, B i (B i v) = v
  comm : ∀ i j v, A i (B j v) = B j (A i v)

namespace ChshRep
variable {V : Type} {Q : QSpace V} (r : ChshRep Q)

/-- `S ψ`. -/
def S (v : V) : V :=
  Q.add (r.A false (Q.add (r.B false v) (r.B true v)))
    (r.A true (Q.sub (r.B false v) (r.B true v)))
/-- `T ψ`. -/
def T (v : V) : V :=
  Q.add (r.A false (Q.sub (r.B false v) (r.B true v)))
    (r.A true (Q.add (r.B false v) (r.B true v)))

/-- The scalar form of the identity: `‖Sψ‖² + ‖Tψ‖² = 8 ‖ψ‖²`. -/
theorem norm_identity (v : V) :
    Q.ip (r.S v) (r.S v) + Q.ip (r.T v) (r.T v) = 8 * Q.ip v v := by
  have iso : ∀ i j, Q.ip (r.A i (r.B j v)) (r.A i (r.B j v)) = Q.ip v v := by
    intro i j; rw [r.symA, r.invA, r.symB, r.invB]
  have cross : ∀ j, Q.ip (r.A false (r.B j v)) (r.A true (r.B j v))
      = Q.ip (r.A false v) (r.A true v) := by
    intro j; rw [r.comm, r.comm, r.symB, r.invB]
  have e00 := iso false false
  have e01 := iso false true
  have e10 := iso true false
  have e11 := iso true true
  have c0 := cross false
  have c1 := cross true
  unfold S T QSpace.sub
  simp only [r.addA, r.smulA, Q.ip_add, Q.ip_smul, Q.ip_add_right, Q.ip_smul_right,
    e00, e01, e10, e11,
    Q.ip_comm (r.A true (r.B false v)) (r.A false (r.B false v)),
    Q.ip_comm (r.A true (r.B true v)) (r.A false (r.B true v)),
    Q.ip_comm (r.A false (r.B true v)) (r.A false (r.B false v)),
    Q.ip_comm (r.A true (r.B true v)) (r.A true (r.B false v)),
    Q.ip_comm (r.A true (r.B true v)) (r.A false (r.B false v)),
    Q.ip_comm (r.A true (r.B false v)) (r.A false (r.B true v)), c0, c1]
  grind

/-- Tsirelson bound: `⟨ψ, Sψ⟩² ≤ 8 ‖ψ‖⁴`. -/
theorem tsirelson_bound (v : V) :
    Q.ip v (r.S v) * Q.ip v (r.S v) ≤ 8 * (Q.ip v v * Q.ip v v) := by
  have h1 := Q.cauchy_schwarz v (r.S v)
  have h2 := r.norm_identity v
  have h3 := Rat.mul_nonneg (Q.ip_nonneg v) (Q.ip_nonneg (r.T v))
  have h4 : Q.ip (r.S v) (r.S v) = 8 * Q.ip v v - Q.ip (r.T v) (r.T v) := by grind
  rw [h4] at h1
  grind

/-- Vector rigidity: `‖Sψ‖² = 8 ‖ψ‖²` exactly when `Tψ = 0`. -/
theorem rigidity (v : V) :
    Q.ip (r.S v) (r.S v) = 8 * Q.ip v v ↔ Q.ip (r.T v) (r.T v) = 0 := by
  have h2 := r.norm_identity v
  constructor <;> intro h <;> grind

theorem rigidity_zero (v : V) (h : Q.ip (r.S v) (r.S v) = 8 * Q.ip v v) :
    r.T v = Q.zero := Q.definite _ ((r.rigidity v).mp h)

/-- Saturating the expectation bound forces `Tψ = 0`. -/
theorem saturation_kills_T (v : V) (hv : Q.ip v v ≠ 0)
    (h : Q.ip v (r.S v) * Q.ip v (r.S v) = 8 * (Q.ip v v * Q.ip v v)) : r.T v = Q.zero := by
  have h1 := Q.cauchy_schwarz v (r.S v)
  have h2 := r.norm_identity v
  have hp : 0 < Q.ip v v := by have := Q.ip_nonneg v; grind
  have h4 : Q.ip (r.S v) (r.S v) = 8 * Q.ip v v - Q.ip (r.T v) (r.T v) := by grind
  rw [h4, h] at h1
  have h5 : Q.ip v v * Q.ip (r.T v) (r.T v) ≤ Q.ip v v * 0 := by grind
  have h6 := Rat.le_of_mul_le_mul_left h5 hp
  have h7 := Q.ip_nonneg (r.T v)
  exact Q.definite _ (by grind)
end ChshRep

/-! ## Eight is not a rational square -/

private theorem nat_descent : ∀ n a b : Nat, b ≤ n → a * a = 2 * (b * b) → b = 0
  | 0, _, b, h, _ => by omega
  | n + 1, a, b, h, e => by
    have ha : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1
      · exact h1
      · have : (a * a) % 2 = 1 := by rw [Nat.mul_mod, h1]
        omega
    obtain ⟨c, hc⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
    subst hc
    have e1 : 2 * (c * c) = b * b := by
      have : 2 * c * (2 * c) = 4 * (c * c) := by
        rw [Nat.mul_mul_mul_comm]
      omega
    have hb : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with h1 | h1
      · exact h1
      · have : (b * b) % 2 = 1 := by rw [Nat.mul_mod, h1]
        omega
    obtain ⟨d, hd⟩ : ∃ d, b = 2 * d := ⟨b / 2, by omega⟩
    subst hd
    have e2 : c * c = 2 * (d * d) := by
      have : 2 * d * (2 * d) = 4 * (d * d) := by rw [Nat.mul_mul_mul_comm]
      omega
    have := nat_descent n c d (by omega) e2
    omega

/-- No rational number squares to eight. -/
theorem no_rat_sq_eight (q : Rat) : q * q ≠ 8 := by
  intro h
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    simpa using this
  have hq : q * (q.den : Rat) = (q.num : Rat) := rat_mul_den q
  have h1 : (q.num : Rat) * (q.num : Rat) = 8 * ((q.den : Rat) * (q.den : Rat)) := by
    rw [← hq]; grind
  have h2 : q.num * q.num = 8 * ((q.den : Int) * (q.den : Int)) := by
    have : ((q.num * q.num : Int) : Rat) = ((8 * ((q.den : Int) * (q.den : Int)) : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      simpa using h1
    exact Rat.intCast_inj.mp this
  have h3 : q.num.natAbs * q.num.natAbs = 2 * ((2 * q.den) * (2 * q.den)) := by
    have := congrArg Int.natAbs h2
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    have e : 2 * q.den * (2 * q.den) = 4 * (q.den * q.den) := by rw [Nat.mul_mul_mul_comm]
    have e8 : Int.natAbs 8 = 8 := rfl
    rw [e8] at this
    omega
  have h4 := nat_descent _ _ _ (Nat.le_refl _) h3
  have := q.den_nz
  omega

/-- Over the rationals the Tsirelson bound is strict for every nonzero vector. -/
theorem ChshRep.tsirelson_strict {V : Type} {Q : QSpace V} (r : ChshRep Q) (v : V)
    (hv : Q.ip v v ≠ 0) :
    Q.ip v (r.S v) * Q.ip v (r.S v) < 8 * (Q.ip v v * Q.ip v v) := by
  have h1 := r.tsirelson_bound v
  have h2 : Q.ip v (r.S v) * Q.ip v (r.S v) ≠ 8 * (Q.ip v v * Q.ip v v) := by
    intro e
    apply no_rat_sq_eight (Q.ip v (r.S v) * (Q.ip v v)⁻¹)
    have h3 := Rat.mul_inv_cancel _ hv
    have : Q.ip v (r.S v) * (Q.ip v v)⁻¹ * (Q.ip v (r.S v) * (Q.ip v v)⁻¹)
        = (Q.ip v (r.S v) * Q.ip v (r.S v)) * ((Q.ip v v)⁻¹ * (Q.ip v v)⁻¹) := by grind
    rw [this, e]
    have : 8 * (Q.ip v v * Q.ip v v) * ((Q.ip v v)⁻¹ * (Q.ip v v)⁻¹)
        = 8 * ((Q.ip v v * (Q.ip v v)⁻¹) * (Q.ip v v * (Q.ip v v)⁻¹)) := by grind
    rw [this, h3]; grind
  grind

end ContextualityWignerMagic
