import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational
import AbcConjecture.Foundations.Heights.CarryModel.FanoInequality

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er)

section Chains
variable {n : ℕ} {q : ℕ → ℕ}

private theorem name_ne_of_size_ne {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (hne : q ≠ q') : nm q l ≠ nm q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [nm] at this
  omega

private def chainOf (hq : ∀ i, 2 ≤ q i) (hne : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : Chain n q where
  idx := idx
  box i := Classical.choose (exists_box (hq i) (hq (i + 1)) (name_ne_of_size_ne (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hne i i.2)))
  ends i := Classical.choose_spec (exists_box (hq i) (hq (i + 1)) (name_ne_of_size_ne (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (hne i i.2)))

private theorem exists_chain_last_name_notMem (hq : ∀ i, 2 ≤ q i) (hne : ∀ i < n, q i ≠ q (i + 1)) (c : Chain n q) (I : Finset Name) :
    ∃ c' : Chain n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_name_notMem (q n) I
  refine ⟨chainOf hq hne fun i => if i < n then c.idx i else l, fun i hi => by simp [chainOf, hi], ?_⟩
  simpa [Chain.name, chainOf] using hl

private theorem funOf_chain_letters {c : Chain n q} {I : Finset Name} (h : ∀ i < n, c.name i ∈ I) :
    FunOf (fun ω (i : Fin n) => c.X i ω) (CoordinateRestriction₂ I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [Chain.X, coord, Chain.name] at this ⊢
  rw [this]
end Chains

section States
variable [LiftLevelAtScale] {A : Arith} {d : Degree A} {n a : ℕ} {s : Sc} {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {T : TwoTowers a 𝒮}
  {c c' : Chain n (size n s)} {I : Finset Name} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem state_mono (h : State d T c I u uo R B ς e δ) {R' B' ς' e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (hς : ς ≤ ς') (he : e ≤ e') (hδ : δ ≤ δ') : State d T c I u uo R' B' ς' e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono hς fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem state_congr_of_chain_idx_eq (h : State d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    State d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [Chain.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + rs _ (iv (c'.X i)) ω) = fun ω i => E ω i + rs _ (iv (c.X i)) ω := by
      funext ω i
      simp only [Chain.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def Reached (d : Degree A) (T : TwoTowers a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : Chain n (size n s)) (I : Finset Name) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    State d T c I u uo (s.lam * tt s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.ti 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ nrm u ^ 2 + k * (tau n a s ^ 2 / 2) ≤ (s.lam * tt s / 10) ^ 2
end States

private theorem numbers_le {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (hε1 : ε ≤ 1) (h6 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (hk0 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have ht0 : 0 < t := by linarith
  have ht6 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos ht0 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have hεl : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have hl1 : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := h6.trans hε2
  have ht4 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have ht24 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have hkl : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos ht0 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have hkl' : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl4 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos ht0 4]
  · rw [le_div_iff₀ ht0]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos ht0 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos ht0 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn hkl' (by linarith) ht0.le
    have ht1 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have hl1' : 1 ≤ l := by nlinarith
    have htl : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem descend {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem existsPeriodic_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers) (hAboveStart : AboveStart)
    (hStateStep : StateStep) : ExistsPeriodic := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, h6, -, -, -, hsz, hlog⟩ := hScaleNumbers hadm
  have hT : (10 : ℝ) ^ 6 ≤ tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans hadm.ok.1
  have ht0 : 0 < tt s := by linarith
  have hl : tt s ≤ s.lam := by simpa using hadm.ok.pow_t (a := 1) (by have := K.add_four_le_alpha; omega)
  have hJ : s.lam ^ 5 ≤ s.J := hadm.ok.pow_lam (by have := K.beta_lower_bound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans hJ
  have hJ45 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < eps n a s := pow_pos (inv_pos.2 ht0) _
  have hε1 : eps n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 ht0.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ tt s := (AbcNumberFields.LiftsT.T_self (n : ℝ)).trans hadm.ok.1
  have hti : s.ti 3 = s.lam⁻¹ ^ 3 := rfl
  have htau : tau n a s = eps n a s * s.lam / tt s := rfl
  have hnum := fun k hk => numbers_le (by linarith) hε0 hε1 h6 hn1 hnt (Nat.cast_nonneg k) hk
  have hq2 : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.base n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := hq2 i; omega⟩
  have hstep2 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.sz n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.sz n 10 (3 * n + 51 - i)
    rw [e]
    exact hsz _
  have hstep : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := hstep2 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have hne : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := hstep2 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast hq2 (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.sz n 10) := monotone_nat_of_le_succ fun k => by
      have := hsz k
      have : (s.sz n 10 k : ℝ) ≤ s.sz n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.sz n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := exists_chain_last_name_notMem hq2 hne (chainOf hq2 hne fun _ => 0) ∅
  obtain ⟨c₁, hc₁, hfresh₁⟩ := exists_chain_last_name_notMem hq2 hne c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [Chain.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have hZ : Loc Z := (FiniteVariables.local_coordinateRestriction I₁).funOf (funOf_chain_letters mem₁)
  have hH : H Z ≤ tt s ^ 2 / 400 := by
    refine (Heights.CarryModel.H_le_log hZ).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ tt s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, hev⟩ := AbcNumberFields.LiftsT.op_F hd 1 (by have := K.beta_lower_bound; omega)
  obtain ⟨w, hw, hwF⟩ := AbcNumberFields.LiftsT.eventually_adm.1 hev s hadm.ok Z hZ (by nlinarith)
  set ℓ := loNNReal (eta s) s.lN
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ eta s := by unfold eta; positivity
    have hlN : ((s.lN : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (eta s) s.lN).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, hlN]
    exact max_le (by nlinarith) (by linarith)
  have hF : nrm (FZ A.toLeveledPartitionPartyModel Z) ≤ tt s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [norm_sq_varFiltration hZ]; nlinarith) (by positivity)).2
  have start : Reached d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • FZ (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (fix_varFiltration hZ).mono (funOf_chain_letters mem₁) g hg]
    · refine Most.of_forall (by simp) fun p => ⟨?_, ?_⟩
      · rw [Arith.reduceFil_smul, Site.inc_smul, Site.inclusion_varFiltration _ hZ, ← reduction_varFiltration p.1 hZ, HCone.dist_smul]
        have h1 := (lipschitz_dist_reduction_le p.1 w _).trans hwF
        have h2 : s.lam * s.ti 1 = 1 := by
          rw [Sc.ti, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.reduceFiltration p.1 w) (y := A.reduceFiltration p.1 (FZ A.toLeveledPartitionPartyModel Z))]
      · have := hAboveStart (T.low p) c₁ (hPrimeNumbers hadm p).1 (hPrimeNumbers hadm p).2.1 hstep hq2 mem₁
        convert this using 2
        simp
    · exact hfresh₁
    · have hw' : nrm w ≤ tt s / 20 + s.ti 1 := by
        have : nrm w ≤ nrm (FZ A.toLeveledPartitionPartyModel Z) + dist w (FZ A.toLeveledPartitionPartyModel Z) :=
          (dist_triangle w (FZ A.toLeveledPartitionPartyModel Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.ti 1 ≤ tt s / 20 := by simpa [Sc.ti] using hinv
      have h3 : nrm (ℓ • w) ≤ s.lam * tt s / 10 := by
        rw [nrm_smul]
        nlinarith [ℓ.2, nrm_nonneg w]
      have h4 := pow_le_pow_left₀ (nrm_nonneg _) h3 2
      push_cast
      linarith
  have bound : ∀ k, Reached d T k → 50 * eps n a s ^ 2 * k ≤ tt s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (tau n a s ^ 2 / 2) * (100 * tt s ^ 2) ≤ (s.lam * tt s / 10) ^ 2 * (100 * tt s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (nrm u)]) (by positivity)
    have h2 : (k : ℝ) * (tau n a s ^ 2 / 2) * (100 * tt s ^ 2) = 50 * eps n a s ^ 2 * k * s.lam ^ 2 := by
      rw [htau]; field_simp; ring
    have h3 : (s.lam * tt s / 10) ^ 2 * (100 * tt s ^ 2) = tt s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine descend ⌊tt s ^ 4 / (50 * eps n a s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, hfresh, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, hς, hς1, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, hfresh, hN⟩)
  rw [← htau] at hΨ hτ
  rw [← hti] at hς hς1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnrm : nrm u ≤ 3 / 2 * s.lam * tt s := by
    have h2 : nrm u ^ 2 ≤ (s.lam * tt s / 10) ^ 2 := by nlinarith [mul_nonneg hk0 (sq_nonneg (tau n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) ht0
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' uo' hst hdec hper using hStateStep T hd hadm hS (by linarith) (by linarith) hnrm hfresh
  by_cases norms_le_uniformBound : ∃ i, tau n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := norms_le_uniformBound
    obtain ⟨c', hc', hfresh'⟩ := exists_chain_last_name_notMem hq2 hne c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, uo' i,
      state_congr_of_chain_idx_eq (state_mono (hst i) ?_ ?_ ?_ ?_ ?_) hc', hfresh', ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [hdec i]
  · left
    have hsmall : ∀ i, Ψ i ≤ tau n a s ^ 2 := fun i => not_lt.1 fun h => norms_le_uniformBound ⟨i, h⟩
    have hτ0 : 0 ≤ tau n a s := by linarith
    refine ⟨c, I, u, uo, state_mono hS (by linarith) (by linarith) hς1 (by linarith) (by linarith), hfresh,
      (Most.forall_fin hper).mono hς fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (hsmall i)).trans_eq (Real.sqrt_sq hτ0)
    linarith

end AbcNumberFields.E.LiftsP
