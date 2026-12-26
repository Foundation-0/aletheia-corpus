/- Reading edition
Defines the rational commutant of the period matrix image and shows that entrywise
congruence modulo e·N implies congruence modulo N, alongside inverse and transport facts
for congruence subgroup elements.
-/

import P.Siegel.L.LieLatticeReductionCounting

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def rationalCentralizer (τ : CoordinateFamily g) : Submodule ℚ (MatrixFamily g ℚ) where
  carrier := {x | hcLe2 τ * toR x = toR x * hcLe2 τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [toR_add2, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [toR_smul, mul_smul_comm, smul_mul_assoc, hx]

theorem inv_mul2 (γ : SubFamily g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem rat_matrix_inv (γ : SubFamily g) : intToRat γ⁻¹.1 = (intToRat γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← rat_matrix_mul, inv_mul2, rat_matrix_one])).symm

theorem congr_of_congr_mul_level {N e : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod (e * N) A B) : CongruentMod N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem contract2 (h : GaloisInverseAndCommutantTransport) {σ} {τ τ' : CoordinateFamily g} {u} (m : GaloisCompatibleData σ τ τ' u) {φ : MatrixFamily g ℤ} (hφ : intToRat φ ∈ rationalCentralizer τ) :
    ∃ ψ, intToRat ψ ∈ rationalCentralizer τ' ∧ ∀ N, 0 < N → CongruentMod N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := intToRat_injective (by rw [intToRat_smul, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (modReduce_eq_zero_iff (N := D) (A := B)).1 (by
    have h1 := matrix_congr_iff_exists_smul.1 (hu D hD)
    have h2 := matrix_congr_iff_exists_smul.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, modReduce_eq_zero_iff.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (reduce2 D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [intToRat_smul, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => matrix_congr_iff_exists_smul.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, matrix_congr_iff_exists_smul.1 (m.action_entry_compatible N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine matrix_congr_iff_exists_smul.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem controlled_approx_of_same_point (h3 : hCoordBounds) (hK6 : ThetaMatrixArithmetic.baseKernel) (𝔫 : Lie g) (t : MatrixFamily g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, intToRat A ∈ 𝔫 →
    CongruentMod (e * N) (t * A) (A * t) → ∃ A₀, intToRat A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ CongruentMod N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using exists_int_multiple (g := g)
  have k1_2 : ∀ A, intToRat A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← intToRat_trace, rat_matrix_mul, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have hTraceComm : ∀ (A : MatrixFamily g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [trace_commutator_mul2, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (hK6 (SymplecticIndex g)).1 (S.image B ∪ Finset.univ.image fun p : SymplecticIndex g × SymplecticIndex g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, hTraceComm] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (k1_2 A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (k1_2 A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem special_closure_of_analytic_curve (h2 : GramDeterminantBounds) (h3 : hCoordBounds) (h5 : SpecialLieStructure) (hProdNonneg24 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism) (hComp10 : GaloisInverseAndCommutantTransport) (powAct : GaloisTransportOfLieDomains)
    (hK6 : ThetaMatrixArithmetic.baseKernel) (k1_2 : AdjointPairs) : hMulLe17 := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨hPrimeProp, h', c0, hr, -, -, c1⟩ := (powAct g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have hRel : IsModularlyIntertwined v (intStep 𝔫) (intStep hPrimeProp) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, e3⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 hPrimeProp
    obtain ⟨-, hIterAckFour, -, hIterAckFive, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((hProdNonneg24 g 𝔩 _).2 (hIterAckFour h')).2.2 hPrimeProp τ h'.1 (by
      rw [← hIterAckFive, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [rat_matrix_mul, rat_matrix_mul, rat_matrix_inv]; exact (a3 _).1 hB), matrix_congr_iff_exists_smul.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), matrix_congr_iff_exists_smul.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, inv_mul2, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← matrix_congr_iff_exists_smul.1 e3,
      map_mul, mul_assoc]
  obtain ⟨v', -, hVSpec⟩ := (hComp10 g σ τ₁ τ₁' v m₁).1
  obtain ⟨hInvLeft, hInvRight⟩ := k1_2 g v v' 𝔫 hPrimeProp hVSpec hRel hr
  obtain ⟨D, hD⟩ := (h5 g hPrimeProp τ h'.1).2.2.1
  obtain ⟨t', -, hTSpec⟩ := contract2 hComp10 m₁ (p.2 _ p.1 rfl)
  have hMulEqOne : ∀ N, 0 < N → reduce2 N (v' N) * reduce2 N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrix_congr_iff_exists_smul.1 (hVSpec N hN), map_one]
  have hMulOneComm := fun N hN => mul_eq_one_comm.1 (hMulEqOne N hN)
  have hCongr := fun N hN => matrix_congr_iff_exists_smul.1 (hTSpec N hN)
  simp only [map_mul] at hCongr
  refine ⟨hPrimeProp, t', τ₁', v, h', hInvRight X D dX hD, hw', m₁, ⟨(hK6 (SymplecticIndex g)).2 hPrimeProp.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (eq_zero_of_posDef_adjoint_trace (hVSpec _ (Nat.succ_pos _))
      (hTSpec _ (Nat.succ_pos _)) (matrix_congr_iff_exists_smul.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := hRel N hN t p.1
    refine ⟨B, hB, matrix_congr_iff_exists_smul.2 ?_⟩
    rw [matrix_congr_iff_exists_smul, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - hCongr N hN) * reduce2 N (v' N) -
      (reduce2 N t' - reduce2 N B) * hMulOneComm N hN
  · obtain ⟨c, A', hc, e1⟩ := exists_int_multiple A
    refine ((rationalCentralizer τ₁').smul_mem_iff hc).1 (e1 ▸ (hK6 (SymplecticIndex g)).2 (rationalCentralizer τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := controlled_approx_of_same_point h3 hK6 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := hInvLeft _ hp A' (e1 ▸ hPrimeProp.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, hA0Prop, hA0Eq⟩ := H N B hB (by
      have e3 := congrArg (reduce2 (e * N)) (intToRat_injective (A := A' * t') (B := t' * A') (by
        rw [rat_matrix_mul, rat_matrix_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have hOneLeITwo := hMulEqOne _ hp
      have hAlphaLe := hMulOneComm _ hp
      have hLowerBoundP := hCongr _ hp
      simp only [matrix_congr_iff_exists_smul, map_mul] at e2 e3 ⊢
      generalize reduce2 (e * N) (v _) = a, reduce2 (e * N) (v' _) = a', reduce2 (e * N) t = s, reduce2 (e * N) t' = s',
        reduce2 (e * N) B = b, reduce2 (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, hOneLeITwo, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← hLowerBoundP, ← mul_assoc, hOneLeITwo, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * hAlphaLe * b' - b' * hAlphaLe * s' - e3) * a)
    obtain ⟨ψ, hPsiFirst, hPsiSecond⟩ := contract2 hComp10 m₁ (p.2 _ n1 (by rw [← rat_matrix_mul, hA0Prop, rat_matrix_mul]))
    refine ⟨ψ, hPsiFirst, matrix_congr_iff_exists_smul.2 ?_⟩
    have f1 := congr_of_congr_mul_level e2
    have f2 := congr_of_congr_mul_level (hPsiSecond _ hp)
    have hInvAux := congr_of_congr_mul_level (hVSpec _ hp)
    simp only [matrix_congr_iff_exists_smul, map_mul, map_one] at f1 f2 hInvAux hA0Eq
    rw [← one_mul (reduce2 N A'), ← mul_eq_one_comm.1 hInvAux, mul_assoc, f1, hA0Eq, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 hInvAux, mul_one]
  · rw [map_mul, map_mul, ← mul_one (reduce2 _ t'), ← hMulOneComm _ (Nat.succ_pos _), ← mul_assoc (reduce2 _ t'),
      ← hCongr _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, hMulEqOne _ (Nat.succ_pos _), one_mul]

end Siegel2.ThetaAndLieBounds.T
