import AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OrderExchangeInequalities
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

set_option maxHeartbeats 800000 in
theorem liftGainOf : LiftGainOf := by
  intro most house move boxes metric gram finish order swap full aux untwist A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c room step
    moves Y₁ hY lift Z conf
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z conf
  obtain ⟨K, k, un⟩ : ∃ K k, LiftSpread.Numbers L K k := ⟨_, _, LiftSpread.numbers hN⟩
  obtain ⟨rg, Dm, μJ, errs, a, fact, aY, aκ⟩ := LiftGain.numbers hN
  have M := most L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => room.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o room.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, loss0, hT, below, -, -, -, T4⟩ := un.height
  obtain ⟨-, -, lostμ, space⟩ := un.lost
  obtain ⟨-, -, ex, x1, xJ⟩ := un.range
  have Obj36 := hN.U_ge.1
  have cU : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := room.cnt; omega)
  have oU : ∑ β, o β ≤ L.U := le_of_add_le_left room.sum
  have oU' : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 oU
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left room.card
  have π0 := hN.prob.1
  have ε1 := un.track.1
  have μ0 : 0 ≤ L.μ₁ := by linarith
  have k0 := L.S.κ_nonneg
  have cε : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cU (by linarith))
  have cμ : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cU μ0)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have fam : ∀ p, L.π ≤ p → L.S.Fam Z p := fun p hp P hP => ((boxes Z _ L.x conf).1 L.S room.big P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.prob).trans hp)⟩
  have less : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have same' : gd L.S (orders (o ∘ Equiv.swap α γ)) 0 = gd L.S (orders o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, rlam, -⟩ := un.norm (gd L.S (orders o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left k0 (by exact_mod_cast Nat.one_le_of_lt less)) (sq ▸ mul_le_mul_of_nonneg_right oU' k0)
  have obj : A.Obj L.ρ L.top y := ⟨fin, lab, hD.trans (below D c room.ht (by linarith))⟩
  have T0 := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.Obj L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.Low x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans rg),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans Dm)⟩
  have same : Off (mvF 1 (app id Z)) Z L.π :=
    le_trans (show pr (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [JetTheory.pr]) π0.le
  have pulls : Pulls id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, carries⟩ := moves Z conf
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have tle : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have curve : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.Curve (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.Obj (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.fib 0) ∧ L.S.IsRep Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          orders (o ∘ Equiv.swap α γ)) (C.fib 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q Q0 hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.O) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) Q0).ne')
      ((house _ 0).2.1.trans ((house (0 : A.O) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : Witt P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.O) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaleRows (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ oU) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, u₂⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP room.order).1 _ u₂).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := carries (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (tle v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ conf.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP room.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨objC, repC⟩ := hC 0 (by simpa using (house (0 : A.O) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.O, shearO (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.O)) w' = w' from
      fun w' => by funext β l; simp [shearO]] at repC
    refine ⟨C, objC, M.mono (M.and repC unit) (by linarith) fun P hP ⟨h, _, u₂⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ u₂).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have room' : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun b0 hb =>
    (mul_le_mul fact hb b0 (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, obj₀, rep₀⟩ := curve 1 one_pos (room' (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', rep'⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) obj₀.1
    (obj₀.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) rep₀ (fam _ le_rfl) conf.1 same pulls card
    (weights.trans (sum' ▸ oU'))
  have low₁ : L.S.Low y := low ⟨fin, lab, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (fam _ (by linarith)) low₁ (low obj') rep rep' (by linarith)
  have ny' := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (fam _ (by linarith)) (low obj') (low obj') rep' rep' (by linarith)).2.2.1
  rw [prods _ order', same', abs_le] at prod
  rw [same', abs_le] at ny'
  rw [abs_le] at ny
  obtain ⟨q, qbig, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c conf
    ⟨room.card, room.big, room.order, room.sum, le_trans (by simp) room.ht, le_of_add_le_right room.cnt⟩
    (by have := room.cnt; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    carries hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (tle v) (by positivity)).trans (room' (by positivity) ex)⟩) obj' (by linarith [ny'.2])
    one_ne_zero (by simpa using (house (0 : A.O) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans xJ)))
  have q1 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have f0 : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' f0).2 (room' (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q1.le.trans first) q1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' f0] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' f0.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp f0).2 fact]
  have mq : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have mq0 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨sees, near⟩ := twist m m0
  obtain ⟨C, objh, reph⟩ := curve ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.sharp.1.gain C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (lab.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show fibAt C 0 ((q : ℕ) ^ 0) = C.fib 0 by rw [fibAt, Host.Curve.fib, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have lowk : L.S.Low (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono rg, by
    rw [← A.D_addConst _ 0, A.D_smul, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans Dm⟩
  have apart := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (fam _ (by linarith)) ⟨objh.1, objh.2.1.mono rg, objh.2.2.trans Dm⟩
    lowk reph (M.mono rep' le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at apart
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have moved : ∀ a : GG, A.D (a • y) = A.D y := fun a => A.D_mv a fin
  have total := untwist q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact near v ((mul_le_mul_of_nonneg_right (tle v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) sees
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => moved _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : ip y.ctr y'.ctr + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - nrm y.ctr ^ 2 + 2 * (5 * (L.U * L.ε)) * nrm y.ctr ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast less) k0
    rw [← sq] at drop
    generalize gd L.S (orders o) 0 = r at drop small rlam ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ nrm y.ctr by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have b₅ := mul_le_mul_of_nonneg_right (show nrm y.ctr ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have b₇ : L.S.tr ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.fib 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.loss + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket mq0
    have b₂ := mul_le_mul_of_nonneg_right mq (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long k0
    have e : L.loss = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftScale.loss]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, objx, repx⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) objh.1 height reph (fam _ le_rfl) conf.1
    same pulls card (weights.trans (sum' ▸ oU'))
  refine ⟨x, objx, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at repx

end AbcNumberFields.DegreeFree.Layer.Bounded
