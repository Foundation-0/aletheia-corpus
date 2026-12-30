import ZilberPink.Siegel.HeightBound.Classes.PowerBounded
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open NumberField

theorem heightChangeOfField_of_fieldBound (hF : MumfordTateComplexity.F3) : HeightChangeOfField := by
  intro k k' _ _ _ _ κ _ y
  classical
  refine ⟨fun φ => ?_, fun i j => ?_, ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · have : φ ∘ (0 : κ → k) = 0 := funext fun _ => map_zero φ
      simp [this]
    obtain ⟨s, s0, hs⟩ := hF k κ y hy
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy
    have : Nonempty κ := ⟨i₀⟩
    have e : φ s • (φ ∘ y) = fun i => φ (s * y i) := funext fun i => (map_mul φ _ _).symm
    have x0 : (fun i => φ (s * y i)) ≠ 0 := Function.ne_iff.2 ⟨i₀, (map_ne_zero φ).2 (mul_ne_zero s0 hi₀)⟩
    rw [← Height.logHeight_smul_eq_logHeight _ ((map_ne_zero φ).2 s0), e, Height.logHeight_eq_log_mulHeight,
      Real.log_le_iff_le_exp (Height.mulHeight_pos _), NumberField.mulHeight_eq x0, Real.exp_nat_mul,
      ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have f := finprod_induction (f := fun v : FinitePlace k' => ⨆ i, v (φ (s * y i))) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
      ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
      ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
        rw [← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one k' v.maximalIdeal ⟨_, (hs i).1.map φ.toIntAlgHom⟩⟩
    have a : ∀ v : InfinitePlace k', 0 ≤ ⨆ i, v (φ (s * y i)) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
      (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
    rw [← InfinitePlace.norm_embedding_eq]
    exact (hs i).2 (v.embedding.comp φ)
  · have e : ![y i, y j] = y ∘ ![i, j] := by funext a; fin_cases a <;> rfl
    rw [Height.logHeight₁_div_eq_logHeight, e]
    exact Height.logHeight_comp_le _ _
  · simp only [Height.logHeight₁_eq_logHeight]
    rw [← Height.logHeight_fun_prod_eq (x := fun a => ![y a, 1]) fun a => Function.ne_iff.2 ⟨1, by simp⟩]
    have e : (fun o : Option κ => o.elim 1 y) = (fun I : κ → Fin 2 => ∏ a, ![y a, 1] (I a)) ∘
        fun (o : Option κ) a => if o = some a then 0 else 1 := by
      funext o
      cases o with
      | none => simp
      | some i =>
        simp only [Function.comp, Option.elim_some]
        rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb.symm]) (by simp)]
        simp
    rw [e]
    exact Height.logHeight_comp_le _ _

theorem smallPrimeNotDividing_holds : SmallPrimeNotDividing := by
  refine ⟨7, fun Y Nb Y2 N0 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : Nb.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd N0 (Nat.prod_primeFactors_dvd Nb)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ Nb.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) N0.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have c3 : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have c4 : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans c3)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have c5 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul c3 c4)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at c5
  have c6 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Y2 5)
  nlinarith
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
