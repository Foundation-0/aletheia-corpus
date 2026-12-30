import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

private theorem scale_facts [K : LiftLevelAtScale] {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] (h : Admissible n a s)
    (h6 : tt s ^ 6 ≤ eps n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ tt s ∧ 0 < eps n a s ∧ tt s * eps n a s ≤ 1 ∧ tt s ^ 6 ≤ eps n a s * s.lam ∧
      tau n a s * tt s = eps n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, hal, hbe, -⟩ := h.ok
  unfold LiftLevelAtScale.T at hT
  have hm : (n : ℝ) ≤ K.m := LiftsT.Bd.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have cube : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ tt s := by nlinarith
  have ht1 : 1 ≤ tt s := by nlinarith
  have ht0 : 0 < tt s := by linarith
  have hinv : (tt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have he0 : 0 < eps n a s := by unfold eps er; positivity
  have he1 : eps n a s ≤ (tt s)⁻¹ := by
    unfold eps er
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : tt s * eps n a s ≤ 1 := by
    calc tt s * eps n a s ≤ tt s * (tt s)⁻¹ := mul_le_mul_of_nonneg_left he1 ht0.le
      _ = 1 := mul_inv_cancel₀ ht0.ne'
  have hle1 : eps n a s ≤ 1 := he1.trans hinv
  have hl1 : 1 ≤ s.lam := (one_le_pow₀ ht1).trans hal
  have e3 : eps n a s ^ 3 ≤ eps n a s := by
    calc eps n a s ^ 3 = eps n a s * eps n a s ^ 2 := by ring
      _ ≤ eps n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le hle1) he0.le
      _ = eps n a s := mul_one _
  refine ⟨ht, he0, hte, h6.trans (mul_le_mul_of_nonneg_right e3 (by linarith)), ?_, hl1, ?_⟩
  · unfold tau; field_simp
  · exact (pow_le_pow_right₀ hl1 (by have := K.beta_lower_bound; omega)).trans hbe

private theorem round_numbers {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (h6 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le ht1) hte
  have t6 : t ≤ t ^ 6 := le_self_pow₀ ht1 (by norm_num)
  have hl0 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6)
  have hlt : t ^ 6 ≤ l := h6.trans (by nlinarith)
  have hl1 : 1 ≤ l := ht1.trans (t6.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact t6.trans h6) ht0
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos ht0 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hl0.le
  have tτ : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have ttτ : t * τ ≤ t * (τ * t) := by nlinarith
  have ρτ : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have lt2 : 2 ≤ l * t ^ 2 := by nlinarith
  have ρ2 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have t42 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have l5 : 0 ≤ l ^ 5 := by positivity
  have ρ5 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ l5
  have l6 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, hl1⟩
  · nlinarith [pow_le_pow_right₀ hl1 (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ hl1 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hl0]
    nlinarith

private theorem ratio_le [LiftLevelAtScale] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ tt s) :
    ((s.lN / loNNReal (eta s) s.lN : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : eta s ≤ 1 := by unfold eta; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hη0 : 0 ≤ eta s := by unfold eta; positivity
  have hlN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((loNNReal (eta s) s.lN : ℝ≥0) : ℝ) = s.lam * (1 - eta s / 4) := by
    rw [loNNReal, hlN, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, hlN, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem roundZero_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers) (hExistsPeriodic : ExistsPeriodic)
    (hLadderSource : LadderSource) (hExistsMeetRead : ExistsMeetRead) (hLiftMeet : LiftMeet) (hMeetLeFree : MeetLeFree)
    (hLeMeet : LeMeet) (hUpperSelf : UpperSelf) : RoundZero := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [Round, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6, -, -, -, hsz, hlog⟩ := hScaleNumbers hadm
  obtain ⟨ht, he0, hte, h6', hτ, hl1, hJ6⟩ := scale_facts hadm h6
  have ht1 : 1 ≤ tt s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ hl1).trans hJ6
  have hmono : Monotone fun k => (s.sz n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := hsz k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.sz n 10 k) : (0 : ℝ) ≤ _)]
  have hl0 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(tt s * eps n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) hl0
    refine ⟨fun _ _ => 0, fun _ g _ _ => g_zero g, Most.of_forall (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.zero hA).mono (by positivity) (by positivity), Most.of_forall (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [pr0, Hadamard.proj_eq_self ((isCone_isRenamingInvariant (X := (𝒮 p).W.M.F)).1.cconv isCone_isRenamingInvariant.2) (fun g => g_zero g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.reduceFiltration p.1 0) ((𝒮 p).inc ((fun _ => (0 : (𝒮 p).W.M.F)) (red p.1 0 ∘ E)))
            = nrm (A.reduceFiltration p.1 (0 : A.M.F)) := by rw [Site.inc_zero]; rfl
        _ = nrm (0 : A.M.F) := (mean_reduction_and_norm_reduction _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := hExistsPeriodic T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (Alphabet.size (k : Name))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ CoordinateRestriction₂ (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.lN / loNNReal (eta s) s.lN
  have hρ : (ρ : ℝ) ≤ 2 := ratio_le hl1 ht1
  obtain ⟨hN2, hN3, hN4, hN6, hN7, hN8, hR, hB, hti, -⟩ :=
    round_numbers (N := n) ht (Nat.cast_nonneg _) he0 hte h6' hτ hρ
  replace hti : s.ti 1 ≤ eps n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.sz n 10 (2 * n + 50)
  have hq2 : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, Source (CoordinateRestriction₂ (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := hPrimeNumbers hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨FiniteVariables.local_coordinateRestriction _, hx ▸ Vars.unif_coord_one (hq2 i) _,
      (cone_fix _).1.smul ρ _ ((hst.fix p).mono (CutMap.funOf_coordinateRestriction (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := hsz (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.sz n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (hq2 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := hq2 i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ tt s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.ent.2.2
  choose Y hY using fun p => hExistsMeetRead s.lN (hsrc p)
  have hq45 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := hsz (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.sz n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.sz n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.sz n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have hmq : m * s.J ^ 5 ≤ size n s n := by
    have h1 := hsz (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.sz n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have hgood : Most (2 * eps n a s) fun p => dist (A.reduceFiltration p.1 (ρ • u)) ((𝒮 p).inc (ρ • uo p)) ≤ ρ * tau n a s ∧
      Per (CoordinateRestriction₂ (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * tau n a s)) ∧
      Lo (CoordinateRestriction₂ (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lN • (T.low p).G j E) (2 * tau n a s) :=
    (hst.good.and hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, hpar, -, -⟩ := hPrimeNumbers hadm p
      have hnJ : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.ent
        nlinarith
      obtain ⟨hP, hL⟩ := hLadderSource (T.low p) c hnum hpar hq45 hq2 hst.mem hnI (hst.fix p) hab hpp hmq hnJ i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [Arith.reduceFil_smul, Site.inc_smul, HCone.dist_smul]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨hpr0, hlift⟩ := hLiftMeet (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans hJ6)
    hsrc hY (hgood.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * eps n a s + (2 * eps n a s + 3 * s.ti 1) ≤ 9 * eps n a s := by linarith
  have hN5 : 2 * eps n a s + 2 * s.ti 1 ≤ 9 * eps n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hgood.and hpr0).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV hVb => ?_⟩
  · obtain ⟨hnum, hpar, -, -⟩ := hPrimeNumbers hadm p
    have low := hLeMeet hnum hj (hsrc p) (hY p) (CutLift.isNormalPoint_smul ((T.low p).good j).isNormalPoint₂ _)
      ((((T.low p).good j).le_F hpar).smul _) hlo
    have up := hMeetLeFree hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans hN4⟩
    have e := hUpperSelf (T.high p) E' (FiniteVariables.unif_snd h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans hN3
  · obtain ⟨w, hw, hl⟩ := hlift V hV hVb
    exact ⟨w, hw.mono hN7 hN8, hl.mono hN5 hN6⟩

end AbcNumberFields.E.LiftsP
