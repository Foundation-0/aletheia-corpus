/- Reading edition
Studies closed subspaces of vectors fixed by isometric group elements, proving stability
under powers, commuting elements and orthogonal projections, and almost orthogonality for
elements whose commutator is central.
-/

import P.PureShimura.A.AlmostOrthogonalHilbertSubspaces
set_option autoImplicit false
noncomputable section
namespace PureShimura2.W
open RealInnerProductSpace
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Group G] [DistribMulAction G H]
  [SMulCommClass G ℝ H]

variable (H) in
def fixedSubspace (g : G) : Submodule ℝ H where
  carrier := {v | g • v = v}
  add_mem' {a b} ha hb := (smul_add g a b).trans (congrArg₂ (· + ·) ha hb)
  zero_mem' := smul_zero g
  smul_mem' c v hWitness := (smul_comm g c v).trans (congrArg (c • ·) hWitness)
omit [CompleteSpace H] in
theorem mem_fixedSubspace_pow {g : G} {v : H} (h : v ∈ fixedSubspace H g) (n : ℕ) : v ∈ fixedSubspace H (g ^ n) :=
  (MulAction.stabilizer G v).pow_mem (MulAction.mem_stabilizer_iff.2 h) n
omit [CompleteSpace H] in
theorem smul_mem_fixedSubspace_of_commute {g k : G} (c : Commute g k) {v : H} (h : v ∈ fixedSubspace H g) : k • v ∈ fixedSubspace H g := by
  change g • k • v = k • v
  rw [← mul_smul, c.eq, mul_smul, show g • v = v from h]
variable (hG : ∀ (g : G) (u v : H), ⟪g • u, g • v⟫ = ⟪u, v⟫)
include hG
omit [CompleteSpace H] in
theorem isClosed_fixedSubspace (g : G) : IsClosed (fixedSubspace H g : Set H) :=
  isClosed_eq (AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom H g) fun v => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner v]; exact congrArg _ (hG g v v)).continuous continuous_id
omit [CompleteSpace H] in
theorem orthProj_mem_fixedSubspace {U : Submodule ℝ H} {g : G} (h1 : ∀ u ∈ U, g • u ∈ U) (h2 : ∀ u ∈ U, g⁻¹ • u ∈ U) {v p : H}
    (hWitness : v ∈ fixedSubspace H g) (hp : p ∈ U ∧ v - p ∈ Uᗮ) : p ∈ fixedSubspace H g := by
  have a : v - g • p ∈ Uᗮ := fun u hu => by
    rw [← show g • v = v from hWitness, ← smul_sub, ← smul_inv_smul g u, hG]; exact hp.2 _ (h2 u hu)
  have b := sub_mem hp.2 a _ (U.sub_mem (h1 p hp.1) hp.1)
  rw [sub_sub_sub_cancel_left] at b
  exact sub_eq_zero.1 (inner_self_eq_zero.1 b)

theorem almostOrthogonal_fixed_of_central_commutator {x y z : G} {r : ℕ} (hr : r.Prime) (e : x * y = y * x * z) (hcLe2 : Commute z x) (hCommY2 : Commute z y)
    (hd : Dense {v : H | ∃ m, v ∈ fixedSubspace H (z ^ r ^ m)}) {ε : ℝ} (e0 : 0 < ε) (e1 : 1 ≤ ε ^ 2 * r) :
    almostOrthogonal (fixedSubspace H x) (fixedSubspace H y) ε := by
  have hCastRPos : (0 : ℝ) < r := Nat.cast_pos.2 hr.pos
  have hInterFixedByZ : ∀ v ∈ fixedSubspace H x ⊓ fixedSubspace H y, v ∈ fixedSubspace H z := fun v hWitness => MulAction.injective (y * x) (by
    change (y * x) • z • v = (y * x) • v
    rw [← mul_smul, ← e, mul_smul, mul_smul, show y • v = v from hWitness.2, show x • v = v from hWitness.1, show y • v = v from hWitness.2])
  have hMulYPow : ∀ c : ℕ, x * y ^ c = y ^ c * z ^ c * x := fun c => by
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, e, mul_assoc y, ← hcLe2.eq, pow_succ z, mul_assoc (y ^ c),
        ← mul_assoc (z ^ c), (hCommY2.pow_left c).eq]; simp only [mul_assoc]
  have dec : ∀ (m : ℕ) (p q : H), p ∈ fixedSubspace H x → q ∈ fixedSubspace H y → p ∈ (fixedSubspace H x ⊓ fixedSubspace H y)ᗮ → ∃ p₀ q₀, (p₀ ∈ fixedSubspace H x ∧ q₀ ∈ fixedSubspace H y ∧
      p₀ ∈ (fixedSubspace H x ⊓ fixedSubspace H y)ᗮ) ∧ (p₀ ∈ fixedSubspace H (z ^ r ^ m) ∧ q₀ ∈ fixedSubspace H (z ^ r ^ m)) ∧
      (p - p₀ ∈ (fixedSubspace H (z ^ r ^ m))ᗮ ∧ q - q₀ ∈ (fixedSubspace H (z ^ r ^ m))ᗮ) ∧ ⟪p, q⟫ = ⟪p₀, q₀⟫ + ⟪p - p₀, q - q₀⟫ ∧
      ‖p‖ ^ 2 = ‖p₀‖ ^ 2 + ‖p - p₀‖ ^ 2 ∧ ‖q‖ ^ 2 = ‖q₀‖ ^ 2 + ‖q - q₀‖ ^ 2 := fun m p q hp hq ho => by
    obtain ⟨P, hP⟩ := split _ (isClosed_fixedSubspace hG (z ^ r ^ m))
    have i : ∀ a b, ⟪a, b⟫ = ⟪P a, P b⟫ + ⟪a - P a, b - P b⟫ := fun a b => by
      have a1 := (hP b).2 _ (hP a).1
      have a2 := (hP a).2 _ (hP b).1
      rw [real_inner_comm, inner_sub_left] at a2
      rw [inner_sub_left, a1, inner_sub_right]
      linarith
    refine ⟨P p, P q, ⟨orthProj_mem_fixedSubspace hG (fun _ => smul_mem_fixedSubspace_of_commute (hcLe2.pow_left _)) (fun _ => smul_mem_fixedSubspace_of_commute (hcLe2.pow_left _).inv_right) hp (hP p),
      orthProj_mem_fixedSubspace hG (fun _ => smul_mem_fixedSubspace_of_commute (hCommY2.pow_left _)) (fun _ => smul_mem_fixedSubspace_of_commute (hCommY2.pow_left _).inv_right) hq (hP q), ?_⟩,
      ⟨(hP p).1, (hP q).1⟩, ⟨(hP p).2, (hP q).2⟩, i p q, by simpa only [real_inner_self_eq_norm_sq] using i p p,
      by simpa only [real_inner_self_eq_norm_sq] using i q q⟩
    rw [← sub_sub_cancel p (P p)]
    exact sub_mem ho fun u hu => (hP p).2 u (mem_fixedSubspace_pow (hInterFixedByZ u hu) _)
  have top : ∀ (m : ℕ) (p q : H), p ∈ fixedSubspace H x → q ∈ fixedSubspace H y → p ∈ fixedSubspace H (z ^ r ^ (m + 1)) → p ∈ (fixedSubspace H (z ^ r ^ m))ᗮ →
      2 * ⟪p, q⟫ ≤ ε * (‖p‖ ^ 2 + ‖q‖ ^ 2) := fun m p q hp hq h1 h2 => by
    have o : ∀ b, 0 < b → b < r → ⟪p, (y ^ r ^ m) ^ b • p⟫ = 0 := fun b hBPos hBLtR => by
      have f1 : (y ^ r ^ m) ^ b • p ∈ fixedSubspace H ((z ^ r ^ m) ^ r) := by
        rw [← pow_mul z, ← pow_succ, ← pow_mul]; exact smul_mem_fixedSubspace_of_commute (hCommY2.pow_pow _ _) h1
      have f2 : x • (y ^ r ^ m) ^ b • p = (z ^ r ^ m) ^ b • (y ^ r ^ m) ^ b • p := by
        rw [← pow_mul, ← pow_mul, ← mul_smul, hMulYPow, mul_smul, show x • p = p from hp, ← (hCommY2.pow_pow _ _).eq, mul_smul]
      have hPowCommute := hcLe2.pow_left (r ^ m)
      generalize (y ^ r ^ m) ^ b • p = v at f1 f2
      generalize z ^ r ^ m = g at hPowCommute f1 f2 h2
      have hInnerPowInvariant : ∀ a : ℕ, ⟪(g ^ b) ^ a • v, p⟫ = ⟪v, p⟫ := fun a => by
        induction a with
        | zero => rw [pow_zero, one_smul]
        | succ a ih => rw [← ih, ← hG x ((g ^ b) ^ a • v) p, show x • p = p from hp, ← mul_smul, ← ((hPowCommute.pow_left b).pow_left a).eq,
            mul_smul, f2, ← mul_smul, pow_succ]
      have hOrbitSumFixed : g ^ b • ∑ a ∈ Finset.range r, (g ^ b) ^ a • v = ∑ a ∈ Finset.range r, (g ^ b) ^ a • v := by
        have := (Finset.sum_range_succ' (fun a => (g ^ b) ^ a • v) r).symm.trans (Finset.sum_range_succ _ r)
        rw [pow_zero, one_smul, pow_right_comm g b r, show (g ^ r) ^ b • v = v from mem_fixedSubspace_pow f1 b, add_left_inj] at this
        rw [Finset.smul_sum]
        exact Eq.trans (Finset.sum_congr rfl fun a _ => by rw [← mul_smul, pow_succ']) this
      have hOrbitSumMem : ∑ a ∈ Finset.range r, (g ^ b) ^ a • v ∈ fixedSubspace H (g ^ r) :=
        sum_mem fun a _ => smul_mem_fixedSubspace_of_commute (((Commute.refl g).pow_pow r b).pow_right a) f1
      have hPeriodDvdGcd := Nat.dvd_gcd (MulAction.pow_smul_eq_iff_period_dvd.1 hOrbitSumMem) (MulAction.pow_smul_eq_iff_period_dvd.1 hOrbitSumFixed)
      rw [Nat.coprime_of_lt_prime hBPos.ne' hBLtR hr, ← MulAction.pow_smul_eq_iff_period_dvd, pow_one] at hPeriodDvdGcd
      have hSumInner := h2 _ hPeriodDvdGcd
      rw [sum_inner, Finset.sum_congr rfl fun a _ => hInnerPowInvariant a, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSumInner
      rw [real_inner_comm]
      exact (mul_eq_zero.1 hSumInner).resolve_left hCastRPos.ne'
    have hq' := mem_fixedSubspace_pow hq (r ^ m)
    generalize y ^ r ^ m = g at o hq'
    have s1 : ∀ n ≤ r, ‖∑ a ∈ Finset.range n, g ^ a • p‖ ^ 2 = n * ‖p‖ ^ 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro h
        rw [Finset.sum_range_succ', pow_zero, one_smul, norm_add_sq_real, real_inner_comm, inner_sum,
          Finset.sum_eq_zero (f := fun a => ⟪p, g ^ (a + 1) • p⟫) fun a ha =>
            o _ a.succ_pos (by have := Finset.mem_range.1 ha; omega),
          show ∑ a ∈ Finset.range n, g ^ (a + 1) • p = g • ∑ a ∈ Finset.range n, g ^ a • p by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [pow_succ', mul_smul],
          ← real_inner_self_eq_norm_sq, hG, real_inner_self_eq_norm_sq, ih (by omega)]
        push_cast
        ring
    have s2 : ⟪∑ a ∈ Finset.range r, g ^ a • p, q⟫ = r * ⟪p, q⟫ := by
      rw [sum_inner, Finset.sum_congr rfl fun a _ => (congrArg _ (show g ^ a • q = q from mem_fixedSubspace_pow hq' a).symm).trans (hG _ p q),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hNormSqNonneg := sq_nonneg ‖ε • ∑ a ∈ Finset.range r, g ^ a • p - q‖
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, s1 r le_rfl, s2] at hNormSqNonneg
    refine le_of_mul_le_mul_left ?_ (mul_pos e0 hCastRPos)
    nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg ‖q‖)]
  have hFixedInnerBound : ∀ (m : ℕ) (p q : H), p ∈ fixedSubspace H x → q ∈ fixedSubspace H y → p ∈ (fixedSubspace H x ⊓ fixedSubspace H y)ᗮ → p ∈ fixedSubspace H (z ^ r ^ m) →
      2 * ⟪p, q⟫ ≤ ε * (‖p‖ ^ 2 + ‖q‖ ^ 2) := fun m => by
    induction m with
    | zero =>
      intro p q hp hq ho hz
      rw [pow_zero, pow_one] at hz
      obtain ⟨P, hP⟩ := split (fixedSubspace H x ⊓ fixedSubspace H z) ((isClosed_fixedSubspace hG x).inter (isClosed_fixedSubspace hG z))
      have a := orthProj_mem_fixedSubspace hG (U := fixedSubspace H x ⊓ fixedSubspace H z) (g := y) (fun u hu => ⟨?_, smul_mem_fixedSubspace_of_commute hCommY2 hu.2⟩)
        (fun u hu => ⟨?_, smul_mem_fixedSubspace_of_commute hCommY2.inv_right hu.2⟩) hq (hP q)
      · have b := (hP q).2 p ⟨hp, hz⟩
        rw [inner_sub_right, real_inner_comm (P q), ho _ ⟨(hP q).1.1, a⟩, sub_zero] at b
        rw [b, mul_zero]
        positivity
      · change x • y • u = y • u
        rw [← mul_smul, e, mul_smul, mul_smul, show z • u = u from hu.2, show x • u = u from hu.1]
      · change x • y⁻¹ • u = y⁻¹ • u
        rw [eq_inv_smul_iff, ← show z • y⁻¹ • u = y⁻¹ • u from smul_mem_fixedSubspace_of_commute hCommY2.inv_right hu.2, ← mul_smul, ← mul_smul, ← e,
          mul_smul, smul_inv_smul]
        exact hu.1
    | succ m ih =>
      intro p q hp hq ho hz
      obtain ⟨p₀, q₀, a, b, c, d1, d2, d3⟩ := dec m p q hp hq ho
      have t1 := ih p₀ q₀ a.1 a.2.1 a.2.2 b.1
      have t2 := top m _ _ (sub_mem hp a.1) (sub_mem hq a.2.1) (sub_mem hz (by rw [pow_succ, pow_mul]; exact mem_fixedSubspace_pow b.1 r)) c.1
      rw [d1, d2, d3]
      linarith
  intro p hp q hq ho
  have key : ∀ u : H, 2 * ⟪p, q⟫ ≤ ε * (‖p‖ ^ 2 + ‖q‖ ^ 2) + 2 * (‖p - u‖ * ‖q‖) := fun u => by
    refine hd.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
    rintro u ⟨m, hu⟩
    obtain ⟨p₀, q₀, a, b, c, d1, d2, d3⟩ := dec m p q hp hq ho
    have t1 := hFixedInnerBound m p₀ q₀ a.1 a.2.1 a.2.2 b.1
    have t2 : ⟪p - p₀, q - q₀⟫ = ⟪p - u, q - q₀⟫ := by rw [inner_sub_left, inner_sub_left, c.2 _ b.1, c.2 _ hu]
    have hInnerSubLe := (real_inner_le_norm (p - u) (q - q₀)).trans (mul_le_mul_of_nonneg_left
      (abs_le_of_sq_le_sq' (show ‖q - q₀‖ ^ 2 ≤ ‖q‖ ^ 2 by linarith [sq_nonneg ‖q₀‖]) (norm_nonneg _)).2 (norm_nonneg _))
    have := mul_nonneg e0.le (add_nonneg (sq_nonneg ‖p - p₀‖) (sq_nonneg ‖q - q₀‖))
    rw [d1, d2, t2]
    nlinarith
  simpa using key p
end PureShimura2.W
