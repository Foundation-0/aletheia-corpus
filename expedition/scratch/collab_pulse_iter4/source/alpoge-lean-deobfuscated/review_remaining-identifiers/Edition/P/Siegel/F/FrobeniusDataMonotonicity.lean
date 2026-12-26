/- Reading edition
Shows eventual level properties are preserved by implication, and bounds the trace of a
squared symplectic product of integer tensors by a power of the index cardinality times
b².
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem frobeniusData_and2 {P Q : ℕ → Prop} (p : EventuallyOnPositiveMultiples P) (q : EventuallyOnPositiveMultiples Q) : EventuallyOnPositiveMultiples fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem frobeniusData_mono {P Q : ℕ → Prop} (p : EventuallyOnPositiveMultiples P) (h : ∀ M, 0 < M → P M → Q M) : EventuallyOnPositiveMultiples Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem add_le_pow_of_le_pows {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le_pow_mul6 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem framework_assembly : TorsionBoundReduction := by
  intro hDoubleG hAuxBound exists_scheme_bound_of_orthogonality lt ht g
  refine frobeniusData_mono (frobeniusData_and2 (exists_scheme_bound_of_orthogonality g) (frobeniusData_and2 (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, exists_scheme_bound_of_orthogonality⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : CoordinateFamily g) k, Support2 M k τ → Module.finrank ℚ (partner τ) < r →
      ∃ N, KernelTestBounds τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := hAuxBound.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (hDoubleG g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, hNormLeR, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := exists_scheme_bound_of_orthogonality τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((hDoubleG g τ hk.1).2.2.2.2 𝔫 hNormLeR nm nn) nm n0 nd
        obtain ⟨N₁, c1, hInductiveBound⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast hInductiveBound).trans
          (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (MatrixFamily g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, hKSpec⟩ := hAuxBound.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (partner τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (hDoubleG g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem rat_matrix_inv {g : ℕ} (γ : SubFamily g) : intToRat γ⁻¹.1 * intToRat γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem arithmetic_action_inv_apply2 (routing_lower_bound : GramDeterminantBounds) {g : ℕ} (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ⁻¹.1 (act2 γ.1 τ) = τ := by
  obtain ⟨l1, routing_lower_bound, hTauIdentity, hActionRelation⟩ := routing_lower_bound g
  rw [l1, l1, ← ((hActionRelation _ (routing_lower_bound γ).1).2 τ h).2.2 _ (routing_lower_bound γ⁻¹).1, rat_matrix_inv, (hTauIdentity τ).1]

theorem ex_pow_eq_ex_mul {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem kernelLevel_proof : kernelLevelFromProductAndThetaBounds := by
  intro base red routing_lower_bound hReductionAux hBaseCondition hReductionBound d2 d0 d3 hRelBound g1 g2 hComp hComp11 hSizeBound9 hDoubleG hDoubleBound g
  obtain ⟨c, c0, red⟩ := red g
  refine frobeniusData_mono (frobeniusData_and2 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, hSizeBound9⟩ := hSizeBound9 g _ c 𝒯 B c0
  obtain ⟨κ, hDoubleBound⟩ := hDoubleBound g c c0
  obtain ⟨a, hRelBound⟩ := hRelBound (SymplecticIndex g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (SymplecticIndex g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : CoordinateFamily g) k η, IsReduced3 c τ → Support2 (4 * m) k τ → HasIntegralHeightBound (4 * m) k τ η → ∃ N, KernelTestBounds τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (hComp11 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, arithmetic_action_inv_apply2 routing_lower_bound γ hk.1 ▸ (hComp11 g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have hIndexJ := hSizeBound9 τ k η hr hk hh
  obtain ⟨hInitialCondition, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (hDoubleG g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (hReductionAux g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (hReductionBound g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_ex_mul m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-hcLe2 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI hInitialCondition (fun c => by
    have : (s • realOrder τ) (ThetaMatrixArithmetic.cellsFromWires c) = s * thetaConstantAtLevel (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [thetaConstantAtLevel, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [ThetaMatrixArithmetic.cellsFromWires]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have hFinrankNonneg : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := hRelBound _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (hReductionBound g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hIndexJ i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((hBaseCondition g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | hcLe2 τ ∈ project2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-hcLe2 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-hcLe2 τ) _ s s0).2.2 _ _ fun σ hσ N hN2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have hNDvdTwoMulSq : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (hComp g σ τ u N mk hN2).1, fun ψ h i j => hNDvdTwoMulSq.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((hComp g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => hNDvdTwoMulSq.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := hDoubleBound 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have hEtaLePowOne : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have hRankEtaLeSq : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd hEtaLePowOne hRankEtaLeSq ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have hTwoPowLePPow : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have hGAddCardNonneg : (0 : ℝ) ≤ g + Fintype.card (SymplecticIndex g) := by positivity
  refine pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2
    (add_le_pow_of_le_pows p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact add_le_pow_of_le_pows p2 hEtaLePowOne (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) hRankEtaLeSq x0 (by positivity)

theorem abs_sum_le_card_mul2 {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem abs_trace_symplectic_square_le {g : ℕ} (v : TensorMatrix g ℤ) {b : ℤ} (hWitness : ∀ p q, |v p q| ≤ b) :
    |(map_mem2 v (J (Fin g) ℤ) * map_mem2 v (J (Fin g) ℤ)).trace| ≤ Fintype.card (SymplecticIndex g) ^ 6 * b ^ 2 := by
  have hIndexJ : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |map_mem2 v (J (Fin g) ℤ) i j| ≤ Fintype.card (SymplecticIndex g × SymplecticIndex g) * b := fun i j => by
    rw [map_mem2, of_apply]
    refine abs_sum_le_card_mul2 fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hIndexJ _ _)).trans (hWitness _ _)
  generalize map_mem2 v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (abs_sum_le_card_mul2 fun i => abs_sum_le_card_mul2 (b := (Fintype.card (SymplecticIndex g × SymplecticIndex g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem le_pow_of_le_pow {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem uniform_descent_from_aux_bounds : uniformDescentFromAuxiliaryBounds := by
  intro base red routing_lower_bound hActionSpec hFrame23 g1 hComp11 t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both hAuxEstimate both_finiteness_of_orthogonality g
  obtain ⟨c, c0, red⟩ := red g
  refine frobeniusData_mono (frobeniusData_and2 (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, hFrame23⟩ := hFrame23 g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, hEstimate13⟩ := hEstimate13 g c c0
  obtain ⟨C₄, zilber_pink_of_orthogonal_to_both⟩ := zilber_pink_of_orthogonal_to_both g M c 𝒯 B hM
  obtain ⟨κ', both_finiteness_of_orthogonality⟩ := both_finiteness_of_orthogonality g
  refine ⟨C₄ + (Fintype.card (SymplecticIndex g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k baseIndex X hk₀ hPosOne hDomination hNonzero hAdditionalBound => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((hComp11 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, hActionBound⟩ := hActionSpec g _ ((routing_lower_bound g).2.1 γ).1
  obtain ⟨𝔫, hIndexSpec⟩ := e1 baseIndex
  have cm := (e2 τ₀ hk₀.1).1
  have hTransformedPos := ((hActionBound _ _ hIndexSpec).2.2 τ₀ hk₀.1).2.1 hPosOne
  have de := (hActionBound _ _ hIndexSpec).2.1 γ rfl X hAdditionalBound
  have hMapSpec := (hActionBound _ _ cm).1
  have fn := (hActionBound _ _ hIndexSpec).1
  rw [← (routing_lower_bound g).1] at cm hTransformedPos hMapSpec
  have back := fun N h => arithmetic_action_inv_apply2 routing_lower_bound γ hk₀.1 ▸ (hComp11 g γ⁻¹ (act2 γ.1 τ₀)).1 N h
  have hGammaMulInv : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := mul_eq_one_comm.1 (rat_matrix_inv γ)
  have le : 𝔫 ≤ partner (act2 γ.1 τ₀) := fun Y hY => by
    have e : intToRat γ.1 * (intToRat γ⁻¹.1 * Y * intToRat γ.1) * (intToRat γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv hGammaMulInv, ← mul_assoc, ← mul_assoc, hGammaMulInv, one_mul, mul_assoc, hGammaMulInv, mul_one]
    exact e ▸ (cm _).1 (hDomination ((hIndexSpec _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine hNonzero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (MatrixFamily g ℚ)
  generalize act2 γ.1 τ₀ = τ at *
  obtain ⟨v, hWitness, hVBound⟩ := hFrame23 𝔫 τ X hr hTransformedPos.1 de
  obtain ⟨τ₁, w, hTauRelation⟩ := t1 g 𝔫 τ X _ hTransformedPos.1 de.1 (hVBound _).1 (hVBound _).2
  obtain ⟨S, cS, hS⟩ := hEstimate13 τ X (Fintype.card (SymplecticIndex g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := abs_trace_symplectic_square_le v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (hWitness p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := zilber_pink_of_orthogonal_to_both τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨sigmaPrime, t', τ', u', a1, a2, a3, hTransformCondition, hTransformRelation, hTransformBound⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk hTransformedPos de w hTauRelation
    obtain ⟨δ, hδ⟩ := red τ' hTransformCondition.tgt
    exact ⟨τ', u', δ, hTransformCondition, hS sigmaPrime t' τ' δ a1 a2 a3 hTransformRelation (by rw [hTransformBound]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((le_pow_of_le_pow cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), hMapSpec ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (partner τ₁).toSubmodule) (t := (partner τ).toSubmodule) (hAuxEstimate g 𝔫 _ τ τ₁ hTransformedPos le ne w hTauRelation), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := both_finiteness_of_orthogonality 𝔫 τ τ₁ X N₁ hTransformedPos.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end Siegel2.ThetaAndLieBounds
