import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
open SiegelZilberPink.SiegelHeightBound.G

theorem exists_mul_add_le_two_pow (A B : ℕ) : ∃ m, A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]

theorem exists_constant_on_large_finset {κ : Type} [Fintype κ] [DecidableEq κ] (J : ℕ) (v : ℕ → κ → κ → ℤ) (B E : ℝ) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (hv : ∀ j < J, ∀ a b, ‖v j a b‖ ≤ B)
    (hJ : (3 * B) ^ (Fintype.card κ * Fintype.card κ) * E ≤ J) :
    ∃ (w : κ → κ → ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J) (f := v)
    (t := Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : κ => Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) (b := E)
    (fun j hj => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by
      have h := hv j (Finset.mem_range.1 hj) a b
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor, ← Int.natCast_floor_eq_floor (by linarith)] at h
      exact Finset.mem_Icc.2 (abs_le.1 h))
    ⟨0, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by simp⟩ (by
      have h1 : (Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).card = 2 * ⌊B⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 := Nat.floor_le (zero_le_one.trans hB)
      rw [Finset.card_range, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) hJ
      rw [Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact ⟨w, _, hw, fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

theorem gn1 : PigeonholeProjectorOfParts := by
  intro l5 l11 ha2 eq1 tensor_projector_bound_of_parts g c₀
  obtain ⟨C0, -, hE⟩ := eq1 g
  obtain ⟨C, hC, hT⟩ := tensor_projector_bound_of_parts g
  obtain ⟨c1, h1⟩ := exists_mul_pow_le_pow_of_two_le (16 * C) 4
  set n := Fintype.card (SymplecticIndex g × SymplecticIndex g) * Fintype.card (SymplecticIndex g × SymplecticIndex g) with hn
  obtain ⟨m, hm⟩ := exists_mul_add_le_two_pow (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have hDm : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, h2⟩ := exists_mul_pow_le_pow_of_two_le p 1
  obtain ⟨c3, h3⟩ := exists_mul_pow_le_pow_of_two_le ((D + 6) ^ c₀) c₀
  refine ⟨c2 + c3, fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ hYZ => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hG.base
  have hY := hG.two
  have hR := b1.1
  have hZ1 : 1 ≤ Z := by linarith
  set E := Real.exp Z with hE'
  have hZE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hE1 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 hYZ
  have hY1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hJ
  have q1 : 18 * E ≤ q := Nat.le_ceil _
  have J1 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have J0 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hQ0 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 J0
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have q2 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have J2 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hE1
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hQ0, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul q2 J2 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul b3 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hQ0, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [b2, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : MatrixTensorSquare₂ g ℤ, j < J → Bd (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, Adm' 𝔥 (τ false) ∧ IsProj 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + c3) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.est j (q * J) (mul_pos q0 J0)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((l11 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, hv⟩ := ((l5 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have a4 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := ha2 g a b1 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, b2, ← b5] at e1
    have e2 := ((hE _ (hG.fam.mem _ b4 false)).2.2.2 _ a1.1.1).2
    have e3 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨bd_mono ((hT 𝔥 _ N v hN hv).2.2.1 _ (by linarith) e3) ?_, τ, hτ1, hτ2, 𝔥, N, a1, hv, ?_⟩⟩
    · have a5 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := a4.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (hDm.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) a5 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at a4
      exact (a4.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ hZ1 (by omega))
  choose v hv using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : MatrixTensorSquare₂ g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    exists_constant_on_large_finset J v (E ^ p) E (one_le_pow₀ hE1) (by linarith) (fun j hj => (hv j hj).1) (by
    refine le_trans ?_ J1
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨j0, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 J0).ne')).1 h
  · refine bd_mono ((p2 j0 hj0).2 ▸ (hv j0 (p2 j0 hj0).1).1) ?_
    rw [hE', ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hZ1 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (hv j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)

end SiegelZilberPink.SiegelHeightBound
