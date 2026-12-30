import ZilberPink.MumfordTateComplexity.Descent.Congruences

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def endo (τ : Pt g) : Submodule ℚ (Mat g ℚ) where
  carrier := {x | cx τ * toR x = toR x * cx τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [toR_add, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [toR_smul, mul_smul_comm, smul_mul_assoc, hx]

theorem inv_mul (γ : Sp g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem toQ_inv (γ : Sp g) : toQ γ⁻¹.1 = (toQ γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← toQ_mul, inv_mul, toQ_one])).symm

theorem cong_of {N e : ℕ} {A B : Mat g ℤ} (h : Cong (e * N) A B) : Cong N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem link (h : GaloisMarkingInverse) {σ} {τ τ' : Pt g} {u} (m : Mark σ τ τ' u) {φ : Mat g ℤ} (hφ : toQ φ ∈ endo τ) :
    ∃ ψ, toQ ψ ∈ endo τ' ∧ ∀ N, 0 < N → Cong N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := toQ_inj (by rw [toQ_smul, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (red_zero (N := D) (A := B)).1 (by
    have h1 := cong_iff.1 (hu D hD)
    have h2 := cong_iff.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, red_zero.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (red D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [toQ_smul, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => cong_iff.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, cong_iff.1 (m.coh N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine cong_iff.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem near (h3 : L3) (k0 : MumfordTateComplexity.K0) (𝔫 : Lie g) (t : Mat g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, toQ A ∈ 𝔫 →
    Cong (e * N) (t * A) (A * t) → ∃ A₀, toQ A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ Cong N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using scale (g := g)
  have k1 : ∀ A, toQ A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← toQ_trace, toQ_mul, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have k2 : ∀ (A : Mat g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [trace_bracket_mul_eq_trace_mul_bracket, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (k0 (SymplecticIndex g)).1 (S.image B ∪ Finset.univ.image fun p : SymplecticIndex g × SymplecticIndex g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, k2] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (k1 A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (k1 A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem t2 (h2 : L2) (h3 : L3) (h5 : L5) (h10 : TightHullExists) (h12 : LieTransportOfStructure) (g3 : GaloisMarkingInverse) (cj : WeaklySpecialConjugate)
    (k0 : MumfordTateComplexity.K0) (k1 : K1) : T2 := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨𝔫', h', c0, hr, -, -, c1⟩ := (cj g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have c3 : Carry v (st 𝔫) (st 𝔫') := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, e3⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 𝔫'
    obtain ⟨-, a4, -, a5, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((h10 g 𝔩 _).2 (a4 h')).2.2 𝔫' τ h'.1 (by
      rw [← a5, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [toQ_mul, toQ_mul, toQ_inv]; exact (a3 _).1 hB), cong_iff.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), cong_iff.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, inv_mul, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← cong_iff.1 e3,
      map_mul, mul_assoc]
  obtain ⟨v', -, hv⟩ := (g3 g σ τ₁ τ₁' v m₁).1
  obtain ⟨c4, c5⟩ := k1 g v v' 𝔫 𝔫' hv c3 hr
  obtain ⟨D, hD⟩ := (h5 g 𝔫' τ h'.1).2.2.1
  obtain ⟨t', -, c6⟩ := link g3 m₁ (p.2 _ p.1 rfl)
  have i1 : ∀ N, 0 < N → red N (v' N) * red N (v N) = 1 := fun N hN => by
    rw [← map_mul, cong_iff.1 (hv N hN), map_one]
  have i2 := fun N hN => mul_eq_one_comm.1 (i1 N hN)
  have c7 := fun N hN => cong_iff.1 (c6 N hN)
  simp only [map_mul] at c7
  refine ⟨𝔫', t', τ₁', v, h', c5 X D dX hD, hw', m₁, ⟨(k0 (SymplecticIndex g)).2 𝔫'.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_trace_sub_trace_of_cong (hv _ (Nat.succ_pos _))
      (c6 _ (Nat.succ_pos _)) (cong_iff.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := c3 N hN t p.1
    refine ⟨B, hB, cong_iff.2 ?_⟩
    rw [cong_iff, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - c7 N hN) * red N (v' N) -
      (red N t' - red N B) * i2 N hN
  · obtain ⟨c, A', hc, e1⟩ := scale A
    refine ((endo τ₁').smul_mem_iff hc).1 (e1 ▸ (k0 (SymplecticIndex g)).2 (endo τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := near h3 k0 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := c4 _ hp A' (e1 ▸ 𝔫'.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, n2, n3⟩ := H N B hB (by
      have e3 := congrArg (red (e * N)) (toQ_inj (A := A' * t') (B := t' * A') (by
        rw [toQ_mul, toQ_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have j1 := i1 _ hp
      have j2 := i2 _ hp
      have j3 := c7 _ hp
      simp only [cong_iff, map_mul] at e2 e3 ⊢
      generalize red (e * N) (v _) = a, red (e * N) (v' _) = a', red (e * N) t = s, red (e * N) t' = s',
        red (e * N) B = b, red (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, j1, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← j3, ← mul_assoc, j1, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * j2 * b' - b' * j2 * s' - e3) * a)
    obtain ⟨ψ, q1, q2⟩ := link g3 m₁ (p.2 _ n1 (by rw [← toQ_mul, n2, toQ_mul]))
    refine ⟨ψ, q1, cong_iff.2 ?_⟩
    have f1 := cong_of e2
    have f2 := cong_of (q2 _ hp)
    have f3 := cong_of (hv _ hp)
    simp only [cong_iff, map_mul, map_one] at f1 f2 f3 n3
    rw [← one_mul (red N A'), ← mul_eq_one_comm.1 f3, mul_assoc, f1, n3, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 f3, mul_one]
  · rw [map_mul, map_mul, ← mul_one (red _ t'), ← i2 _ (Nat.succ_pos _), ← mul_assoc (red _ t'),
      ← c7 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, i1 _ (Nat.succ_pos _), one_mul]

end SiegelZilberPink.MumfordTateComplexityBound.T
