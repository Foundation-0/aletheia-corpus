/- Reading edition
Proves level-3 principal congruence subgroup comparison lemmas for Galois witnesses and a
polynomial real inequality, then combines them to establish an effective scheme-level
bound.
-/

import P.PureShimura.V.VanishingOrderAndIntegralDescent
import P.PureShimura.A.ApproxClosureCongruenceLemmas
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Asymptotics PureShimura2.Z.logT
open Transfer4 (IsAdaptedPoint Lower2 queryKey digitIndex)
open W (Le HasBoundedRepresentative reindexRat)
open E (ComplexSubfield)
open PureShimura2.LinearGroup (sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2 congr_one_mul_comm)
variable {D : Datum2} (C : D.ThetaFamilyData) {σ : ℂ ≃+* ℂ} {x y : Vec2 D.n ℝ}

theorem exists_positivePowerValues_of_fixed {k : ComplexSubfield} (h : C.Support2 k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.GaloisCompatibleData σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((first_index_card_le_two_pow_T C).sep x q.2.1 y h.1).1 (proportional_of_div_eq ((theta_ne_zero_iff_of_translation q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (aut_projEmbed_eq q a b))
  have := ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem exists_congruence_elt_of_activity {N u u₀ x'} (p : 0 < N) (h : C.IsConjugateAtLevel σ u N x' x) (m : C.GaloisCompatibleData σ x x u₀) :
    ∃ γ ∈ D.level2 3, x' = act2 γ x ∧ sameValueAt N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := sameValueAt_mul2 (congr_one_mul_comm (i N p)) (congr_refl2 (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, sameValueAt_trans (sameValueAt_symm (sameValueAt_mul2 c (q N p))) this⟩
theorem le_mul_pow_of_div_sub_le {ρ m E n w B d s Y : ℝ} {a b : ℕ} (hRhoPos10 : 0 < ρ) (hEPos8 : 0 < E) (n0 : 0 ≤ n) (w0 : 0 ≤ w) (hBNonneg : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (hTwoLeY : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have hOneLeY : 1 ≤ Y := one_le_two.trans hTwoLeY
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ hEPos8] at h
    exact h.trans_eq (by ring)) hRhoPos10
  have a1 := one_le_pow₀ (n := a + b) hOneLeY
  have a2 := one_le_pow₀ (n := b) hOneLeY
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right hBNonneg, le_mul_of_one_le_right hBNonneg a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem scheme_effective_galois_bound (S : Scheme2) : HeckeZeroFromIngredients S := by
  intro pf hSmul continuous_automorphy_det hExistsAuxFunctions cls hSigmaEquivariant hExistsConstant D cr
  obtain ⟨c, hc⟩ := hExistsConstant D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv hFiniteIndex hYAux ho hX importedConstantZero st h o hFinalConstraint => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc hFiniteIndex hYAux ho st h o
  obtain ⟨hLevelBound, hLevelSpec, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (first_index_card_le_two_pow_T C).full
  have hThetaCoords : ∀ i, D.IsAutomorphicForm N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(first_index_card_le_two_pow_T C).holomorphic i, fun γ g => (heightSubmodule.P.automorphic_of_tuple_coord wt i).2 γ (LinearGroup.roundedWeight_le_scaled hLevelSpec g)⟩
  obtain ⟨r, hRSpec, hTransport⟩ := continuous_automorphy_det D C N k₀ hLevelBound hLevelSpec wt
  obtain ⟨e, f, e0, hEBound, hf⟩ := hExistsAuxFunctions D _ (C.θ 3) N k₀ w n B ψ hThetaCoords h r hRSpec
  obtain ⟨cl, s, s1, s2, hClassSpec⟩ := cls D p E N v.hp.1 cp
  have nz := (first_index_card_le_two_pow_T C).model.ne
  have hReindexMemX : ∀ g ∈ approxClosure D p E N, reindexRat g y ∈ D.X := fun g q => q.1.2 y hYAux.1
  have ac : ∀ (γ : IntGL D.n) g, reindexRat (queryKey γ.1 * g) y = act2 γ (reindexRat g y) := fun γ g => (action_mul4 (castMap2 γ) g y).trans (actOn_intCast_eq_arithmeticAction γ _)
  obtain ⟨-, j, -, hZeroCaseBound, -⟩ := st 0 0 0 ⟨(EntrywiseAnalyticAt.P.relMatrix D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have hEPos8 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le hZeroCaseBound)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hOrderCondition := ho.1
  have := pf p v k _ _ s (fun g => f (reindexRat g y)) (fun g => C.θ 3 (reindexRat g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) hYAux.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (hReindexMemX g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (le_mul_pow_of_div_sub_le (ρ := r * e) (by positivity) hEPos8 n.cast_nonneg w.cast_nonneg importedConstantZero d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ hEPos8.le (by linarith) _))) ?_).not_gt hFinalConstraint
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (hReindexMemX g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (LinearGroup.roundedWeight_le_scaled hLevelSpec a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y hYAux.1 X g _ hOrderCondition ⟨nz y hYAux.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.CramerKernelSpan.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := exists_positivePowerValues_of_fixed C hYAux hσ
  obtain ⟨u₀, hUSpec⟩ := exists_positivePowerValues_of_fixed C hFiniteIndex hσ
  have hSigmaAtY := hσ _ hYAux.2.2.1
  obtain ⟨f', hExtendedInput, hf'⟩ := hTransport σ y y u _ _ f hSigmaAtY mu hEBound fun x q => (hf x q).1
  generalize r * (e * n * w) = K at hEBound hExtendedInput hf hf' ⊢
  obtain ⟨x', realSquareMatrix⟩ := jet_block_map_eq_top C hLevelBound hLevelSpec mu x hFiniteIndex.1
  obtain ⟨γ, g, rfl, cg⟩ := exists_congruence_elt_of_activity C hLevelBound realSquareMatrix hUSpec
  obtain ⟨v', hVPrimeSpec, hVPrimeBound⟩ := realSquareMatrix
  obtain ⟨α, j, a1, a2, a3, hAuxEstimate, l⟩ := st K _ f' ⟨hExtendedInput.1, fun x q => by
      obtain ⟨x₁, realSquareMatrix⟩ := jet_block_map_eq_top C hLevelBound hLevelSpec mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ realSquareMatrix
      exact valuation_le_sup_pow v ((congrArg₂ (Le _ K) t2 t1).mpr (heightLe_scale (le_map_equiv (hf _ (C.wf _ _ _ _ realSquareMatrix.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [hExtendedInput.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.Lower.modular_transform hThetaCoords a q))]; rfl⟩
    (hSmul D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      hLevelBound hLevelSpec hSigmaAtY hVPrimeSpec (fun i => by cases i; exacts [⟨hEBound, hExtendedInput⟩, ⟨homogeneous_pow3 (hThetaCoords _) K, homogeneous_pow3 (hThetaCoords _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, sameValueAt_trans b hVPrimeBound⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (action_mem_domain2 g hFiniteIndex.1)).2.2 m fun δ a => by
        rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]
        refine o _ (mul_mem (LinearGroup.roundedWeight_le_scaled hLevelSpec a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, hUSpec⟩ (sameValueAt_trans (sameValueAt_mul2 congr_refl2 ?_) cg)
        simpa using sameValueAt_mul2 (congr_one_of_mem_congruence a) (congr_refl2 (A := γ.1))))
  obtain ⟨g', q, realSquareMatrix⟩ := hSigmaEquivariant D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, hAuxEstimate⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := hClassSpec g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ realSquareMatrix
  have n1 := nz _ (hReindexMemX _ q)
  rw [ac, Z.Lower.modular_transform hThetaCoords a (hReindexMemX _ (s2 q₀))] at t1 n1
  rw [ac, hEBound.2 δ a _ (hReindexMemX _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end PureShimura2.AlgebraicIdempotentExists.Q
