/- Reading edition
Shows rational points have multiples in the lattice, that conjugate theta functions are
nonvanishing somewhere rational and transform by signs under translation, and descends the
action to rational coordinates.
-/

import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.C.ConjugateThetaFunctionsAndLifts

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : ComplexSubfield}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem exists_nsmul_mem_lattice_of_rat {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ standardLattice2 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, IntegralBilinearForms.mem_lattice_iff_exists_shift.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem exists_conjugate_theta_nonvanishing (s : CellAssignment Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), CellAssignment Ω' ∧
    IsHolomorphicAtIdentity Ω' 1 F ∧ (∀ l ∈ standardLattice2 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, IsThetaGaloisLift Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := exists_conjugate_theta_with_lift s σ
  obtain ⟨a, a1, a2⟩ := dense_isRat.exists_mem_open (isOpen_ne_fun s.holomorphic.continuous2
    (continuous_const (y := 0))) (Function.ne_iff.1 s.thetaChar_ne_zero)
  obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_lattice_of_rat a1
  have hMulMem : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ standardLattice2 g → (k * n) • a ∈ standardLattice2 g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, huMem14⟩, hMem118⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (huMem14 a (by rw [mul_comm]; exact hMulMem _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (IntegralBilinearForms.mem_lattice_iff_exists_shift.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, hU2⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (nsmul_inv_smul_cancel (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (hU2 c (hMulMem n hm)) (hMem118 c hm))
  have e1 := (v3 ((4 * m) • c) (hMulMem n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := sym_integral_on_lattice (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), PiIExponential.ex_eq_of_sub_even (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_smul_left] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, PiIExponential.sym_smul_right, hi]
      push_cast
      ring), PiIExponential.ex_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have hScaleMem : ∀ {a}, n • a ∈ standardLattice2 g → (n * (m * (4 * m))) • a ∈ standardLattice2 g := fun e => by
    rw [mul_comm]
    exact hMulMem _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (hScaleMem ha)).1, fun b hb =>
    (v3 a (hScaleMem ha)).2 b (hScaleMem hb)⟩⟩
  obtain ⟨l, hl2, y, hyMem, e⟩ := v2 x hx
  exact ⟨l, hl2, _, nsmul_mem hyMem (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem translate_eq_sign_mul_on_torsion (s : CellAssignment Ω) (p : ∀ l ∈ standardLattice2 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : IsThetaGaloisLift Ω σ F n U) {b} (hb : b ∈ standardLattice2 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ standardLattice2 g → translateWitt 1 b F x = ε * F x := by
  obtain ⟨u1, huMem14, hMem118⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := huMem14 b hb
  obtain ⟨k, rfl⟩ := IntegralBilinearForms.mem_lattice_iff_exists_shift.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, hl1, e⟩ := huMem14 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (nsmul_inv_smul_cancel hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.translate_lattice_thetaChar k) a)
  rw [translateWitt, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (hMem118 a a3).1,
    (hMem118 _ (nsmul_mem a1 n)).2 a a3, (hMem118 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have hMem := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (localShiftPoint k) = β, U a = y, n • l₂ = l₃ at c1 m hMem ⊢
  obtain ⟨i, hi⟩ := sym_integral_on_lattice m hl1
  obtain ⟨j, hj⟩ := sym_integral_on_lattice m hMem
  obtain ⟨o, ho⟩ := sym_integral_on_lattice hMem hl1
  rw [translateWitt, add_add_add_comm, ← smul_add, p _ (add_mem hl1 hMem), p _ hl1, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← PiIExponential.ex_add, ← PiIExponential.ex_add]
  congr 1
  refine PiIExponential.ex_eq_of_sub_even (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_add_left, PiIExponential.sym_add_right, PiIExponential.sym_smul_left,
    PiIExponential.sym_smul_right, hi, hj, ho, PiIExponential.sym_antisymm (a := l₃) (b := y)]
  push_cast
  ring

theorem exists_rational_conjugate_theta (h : CellAssignment Ω) (σ : RingAut ℂ) : ∃ Ω' F, CellAssignment Ω' ∧ IsThetaInvariantUpToSign Ω' (intLattice _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), (∀ l ∈ intLattice _, U l ∈ intLattice _) ∧ ∀ a, N • a ∈ intLattice _ →
      σ (thetaChar Ω (withTensor a)) = F (withTensor (U a)) ∧
        ∀ b, N • b ∈ intLattice _ → σ (ex (hyPolar a b : ℚ)) = ex (hyPolar (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, hx2⟩, k⟩ := exists_conjugate_theta_nonvanishing h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_lattice_of_rat x1
    refine ⟨translateWitt 1 (withTensor b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := translate_eq_sign_mul_on_torsion h p m0 hU (cast_mem_lattice_iff.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ hx2]
    · refine Continuous.ext_on dense_isRat (h1.translateWitt s _).continuous2 (h1.smul _).continuous2
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_lattice_of_rat hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := translate_eq_sign_mul_on_torsion h p (by positivity) hU (cast_mem_lattice_iff.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ hx2]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, huMem14⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := exists_rational_lattice_map u1
    have e : ∀ a b : RatCharSpace (Fin g), ((hyPolar a b : ℚ) : ℂ) = (sym (withTensor a) (withTensor b) : ℝ) := fun a b => by
      simp [sym, hyPolar, withTensor, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (huMem14 _ (nsmul_cast_mem_lattice_iff.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (huMem14 _ (nsmul_cast_mem_lattice_iff.2 ha)).2 _ (nsmul_cast_mem_lattice_iff.2 hb)]⟩⟩

theorem absolute_value_of_two_power_inertia {c E θ} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace (Fin g) ⧸ intLattice (Fin g))} (h : ArithmeticThetaValues e Ω c E θ)
    (hc : c ≠ 0) (k : ContinuousTorsionAction E θ Φ)
    (u : ∃ m, ∀ g : absoluteGaloisGroup M, InertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    ThetaGaloisData E θ Φ := by
  refine ⟨fun r hr => AbstractTheta.transfer5 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exceptionRateNNReal] using complex_theta_system h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_embeddings e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, hS⟩ := exists_rational_conjugate_theta h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (hS N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exceptionRateNNReal, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end Jacobian2.J
