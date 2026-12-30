import Mathlib
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

theorem ev_ge_one' : ∀ᶠ m in Hy, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem big_point {α : Type} {T : ℕ → ℝ} (hT : ZilberPinkModular.GL.TT T) {S : SeqOf α} (hB : Big T S)
    {P : ℕ → α → Prop} (hP : EventuallyForAllInSeq S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, hm2⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, hm2 x hx⟩

theorem totalDegree_X_mul_C_le_one {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem deg_X {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem relationsDegreeLeOne_holds : ZilberPinkModular.MixedModularTorusCount.RelationsDegreeLeOne := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [ModularTorusRelations, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_mul_C_le_one _ _) (deg_X _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_mul_C_le_one _ _) (deg_X _))
  · simp only [ModularTorusRelations, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (deg_X _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem relationsVanish_holds : ZilberPinkModular.MixedModularTorusCount.RelationsVanish := by
  intro n k c c' pr Gs a d ζ h l
  obtain ⟨-, -, hpair, hlin⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := hpair e
    simp only [gE] at hm
    simp only [ModularTorusRelations, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [ModularTorusRelations, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination hlin l

theorem goodDatumExchange_holds : ZilberPinkModular.MixedModularTorusCount.GoodDatumExchange := by
  intro n k c c' pr Gs T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, hre, him⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, hre, him⟩
  · have h1 := hr (Sum.inl e)
    simp only [ModularTorusRelations, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [gE]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [ModularTorusRelations, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem gdG_mono {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {Gs : Finset (MvPolynomial (Kap n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : Dta c c' → ℤ} {ζ : Kap n k → ℂ} (h : GdG pr Gs T a d ζ) : GdG pr Gs T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def yOf {n k : ℕ} (z : Kap n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem zOf_yOf {n k : ℕ} (z : Kap n k → ℂ) : zOf (yOf z) = z := by
  funext v
  simp [zOf, yOf]

theorem zOf_inj {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : zOf x = zOf y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [zOf] using h1

theorem hasModularTorusAnalyticArc_of_hasModelAnalyticArc {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {Gs : Finset (MvPolynomial (Kap n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : HasModelAnalyticArc (modelG pr Gs T a) m p) : HasModularTorusAnalyticArc pr Gs (a m) (zOf p) := by
  obtain ⟨d, ζ, hd, hζ, h0, hne, hR, hH⟩ := h
  refine ⟨d, fun s => zOf (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show zOf (ζ 0) = zOf p
    rw [h0]
  · intro hev
    apply hne
    filter_upwards [hev] with s hs
    exact zOf_inj hs

theorem StartG_holds : ZilberPinkModular.MixedModularTorusCount.StartG := by
  intro H n k c c' pr Gs ε hε
  classical
  by_contra hne
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (Sg : Finset (Kap n k → ℂ)),
      (∀ ζ ∈ Sg, ∃ d : Dta c c' → ℤ, GdG pr Gs T a d ζ) ∧ c0 * T ^ ε < (Sg.card : ℝ) ∧
      ∀ p ∈ Sg, ¬ HasModularTorusAnalyticArc pr Gs a p := by
    intro c0
    by_contra h'
    apply hne
    refine ⟨c0, fun T hT a Sg hSg hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, Sg, hSg, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T hT1 a Sg hSg hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using hSg
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : Seq (n + k) 0 := fun m => (Sg m).image (fun z => (yOf z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → Dta c c' → ℤ :=
    fun m x => if h : zOf x.1 ∈ Sg m then G m (zOf x.1) h else 0
  refine H n k c c' pr Gs T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (hT1 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) Hy atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : zOf x.1 ∈ Sg m := by
      rw [← hzx, zOf_yOf]
      exact hz
    have hg : g m x = G m (zOf x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show GdG pr Gs (T' m) (a m) (g m x) (zOf x.1)
      rw [hg]
      exact gdG_mono (le_max_left _ _) (hG m _ hx1)
    · intro hArc
      exact hA m _ hx1 (hasModularTorusAnalyticArc_of_hasModelAnalyticArc hArc)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [ev_ge_one'] with m hm
    have hcard : (S m).card = (Sg m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => zOf x.1) hzw
      simpa [zOf_yOf] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hTe : 1 ≤ T m ^ ε := Real.one_le_rpow (hT1 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hTe
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (hT1 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_sq_le' (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hη' : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def imaginaryPartPattern {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if LogSquaredSeq T m < (x.1 j).im then 0 else if (x.1 j).im < -LogSquaredSeq T m then 1 else 2

theorem Lg_nonneg_seq (T : ℕ → ℝ) (m : ℕ) : 0 ≤ LogSquaredSeq T m := by
  unfold LogSquaredSeq
  positivity

theorem maximalHasSignedLargeImaginaryPart_holds : ZilberPinkModular.MixedModularTorusCount.MaximalHasSignedLargeImaginaryPart := by
  intro hP n k c c' pr Gs T a S g hT hRun hBig hMax
  classical
  let F : (Fin (n + k) → Fin 3) → Seq (n + k) 0 :=
    fun P m => (S m).filter (fun x => imaginaryPartPattern T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F hBig
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, imaginaryPartPattern T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, hRx⟩ := big_point hT hb (on_sub hRun hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := hRx.1.2.2.2.2 i
      simpa [zOf] using h1
    have hp1 : imaginaryPartPattern T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold imaginaryPartPattern at hp1
    have hL := Lg_nonneg_seq T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have hcase : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ ZilberPinkModular.GL.locSet T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : imaginaryPartPattern T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold imaginaryPartPattern at hy2
      have hb2 : |(y.1 j).im| ≤ LogSquaredSeq T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_sq_le' η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : imaginaryPartPattern T m x j = P j := congrFun (hpat m x hx) j
    unfold imaginaryPartPattern at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show LogSquaredSeq T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show LogSquaredSeq T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (hcase hpj.symm).elim

section Clo

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ}

theorem inF_congr' {f g : ℕ → X N ℓ → ℂ} (h : InF T S f) (e : f = g) : InF T S g := e ▸ h

theorem inF_one' (h1e : F1e) (hT : Tendsto T Hy atTop) : InF T S (fun _ _ => (1 : ℂ)) :=
  (h1e N ℓ T hT S).1

theorem inF_coord' (h1e : F1e) (hT : Tendsto T Hy atTop) (i : Fin N) :
    InF T S (fun _ x => x.1 i) :=
  (h1e N ℓ T hT S).2 i

theorem inF_smul' (h1c : F1c) (hT : Tendsto T Hy atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : InF T S f) : InF T S (fun m x => a m * f m x) := h1c N ℓ T hT S a f hf

theorem inF_const' (h1c : F1c) (h1e : F1e) (hT : Tendsto T Hy atTop) (a : ℕ → ℂ) :
    InF T S (fun m _ => a m) :=
  inF_congr' (inF_smul' h1c hT a (inF_one' h1e hT)) (by funext m x; simp)

theorem inF_add' (h1a : F1a) (hT : Tendsto T Hy atTop) {f g : ℕ → X N ℓ → ℂ} (hf : InF T S f)
    (hg : InF T S g) : InF T S (fun m x => f m x + g m x) := h1a N ℓ T hT S f g hf hg

theorem inF_mul' (h1b : F1b) (hT : Tendsto T Hy atTop) {f g : ℕ → X N ℓ → ℂ} (hf : InF T S f)
    (hg : InF T S g) : InF T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem inF_sub' (h1a : F1a) (h1c : F1c) (hT : Tendsto T Hy atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : InF T S f) (hg : InF T S g) : InF T S (fun m x => f m x - g m x) :=
  inF_congr' (inF_add' h1a hT hf (inF_smul' h1c hT (fun _ => -1) hg)) (by funext m x; ring)

theorem inF_sum' (h1a : F1a) (h1c : F1c) (h1e : F1e) (hT : Tendsto T Hy atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, InF T S (f i)) :
    InF T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact inF_congr' (inF_const' h1c h1e hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact inF_congr' (inF_add' h1a hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem inF_prod' (h1b : F1b) (h1e : F1e) (hT : Tendsto T Hy atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, InF T S (f i)) :
    InF T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact inF_congr' (inF_one' h1e hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact inF_congr' (inF_mul' h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem inF_pow' (h1b : F1b) (h1e : F1e) (hT : Tendsto T Hy atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : InF T S f) (k : ℕ) : InF T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact inF_congr' (inF_one' h1e hT) (by funext m x; simp)
  | succ k ih => exact inF_congr' (inF_mul' h1b hT ih hf) (by funext m x; ring)

theorem inF_mvPolynomial_eval (h1a : F1a) (h1b : F1b) (h1c : F1c) (h1e : F1e)
    (hT : Tendsto T Hy atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, InF T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    InF T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine inF_sum' h1a h1c h1e hT A _ fun d _ => ?_
  exact inF_smul' h1c hT (fun m => (Q m).coeff d)
    (inF_prod' h1b h1e hT Finset.univ _ fun k _ => inF_pow' h1b h1e hT (ha k) (d k))

theorem inF_const_mul_exp_linear (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : InF T S (fun m x => A m * ee (L x.1)) := by
  let π : Par ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    c_ne := fun _ j => Fin.elim0 j
    lam_tendsto := tendsto_const_nhds }
  refine ⟨π, fun w => ee (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.nu m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.nu m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => ee (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end Clo

def EisensteinE4OfQ : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def DqG : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem analyticOnNhd_eisensteinE4OfQ : AnalyticOnNhd ℂ EisensteinE4OfQ (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem discriminant_qExpansion_analyticOnNhd : AnalyticOnNhd ℂ DqG (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem qParam_one_eq_ee (w : ℂ) : Function.Periodic.qParam 1 w = ee w := by
  simp [Function.Periodic.qParam, ee]

theorem eisensteinE4OfQ_qParamOne (τ : UpperHalfPlane) : EisensteinE4OfQ (ee τ) = ModularForm.E₄ τ := by
  rw [← qParam_one_eq_ee]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem discriminant_qExpansion_ee_eq (τ : UpperHalfPlane) : DqG (ee τ) = ModularForm.discriminant τ := by
  rw [← qParam_one_eq_ee]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem norm_ee_eq_exp (w : ℂ) : ‖ee w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [ee, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_ee_le_half (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖ee w‖ ≤ 1 / 2 := by
  rw [norm_ee_eq_exp]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem ee_add_eq_mul (a b : ℂ) : ee (a + b) = ee a * ee b := by
  unfold ee
  rw [mul_add, Complex.exp_add]

theorem ee_ne_zero₂ (w : ℂ) : ee w ≠ 0 := Complex.exp_ne_zero _

section LinAlg

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem basis_decomposition_apply
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (hdec j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem coordinate_decomposition_complex
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [basis_decomposition_apply μ μ' κ κ' hdec j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem eq_sum_smul_add_sum_smul_of_decomposition
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [basis_decomposition_apply μ μ' κ κ' hdec]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem decomposition_dual_orthogonality (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (hsp : Submodule.span ℚ (Set.range μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have hv := eq_sum_smul_add_sum_smul_of_decomposition μ μ' κ κ' hdec (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hv
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← hsp]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have hBk : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, hBk⟩
  have hA0 : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [hBk]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hv
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A hA0 k

end LinAlg

theorem le_totalDegG {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem swapG2 {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_ratCast_complex (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_sum_ratCast_mul_le {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, norm_ratCast_complex]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem sum_abs_row_le_sum_sum_abs {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev IxG (c c' s' ℓ : ℕ) : Type := Dta c c' ⊕ Fin s' ⊕ Fin ℓ

def normalizedCellCoordinate {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → Dta c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    IxG c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev GeneratorIndex₅ {n k : ℕ} (c c' : ℕ) (Gs : Finset (MvPolynomial (Kap n k) ℂ)) : Type :=
  Dta c c' ⊕ {F // F ∈ Gs} ⊕ Fin c ⊕ Fin c'

structure FrameConstructionData (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  Gs : Finset (MvPolynomial (Kap n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → Dta c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : Dta c c' → ℕ → MvPolynomial (Dta c c') ℂ

namespace FrameConstructionData

variable {n k c c' : ℕ} (cd : FrameConstructionData n k c c')

def FrameCoordinateCount : ℕ := Fintype.card (IxG c c' cd.s' cd.ℓ)

def sx : IxG c c' cd.s' cd.ℓ ≃ Fin cd.FrameCoordinateCount := Fintype.equivFin _

def ph : IxG c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := normalizedCellCoordinate cd.T cd.g cd.μ cd.μ'

def tc (y : X cd.FrameCoordinateCount cd.ℓ) (p : IxG c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.sx p)

def frameCoordAtPoint (m : ℕ) (x : X (n + k) 0) (p : IxG c c' cd.s' cd.ℓ) : ℂ :=
  cd.ph p m x - cd.ph p m (cd.x0 m)

def LinearFormValues (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def emb (m : ℕ) (x : X (n + k) 0) : X cd.FrameCoordinateCount cd.ℓ :=
  (fun q => cd.frameCoordAtPoint m x (cd.sx.symm q), cd.LinearFormValues x)

def g0 (m : ℕ) (e : Dta c c') : ℤ := cd.g m (cd.x0 m) e

def dOf (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (e : Dta c c') : ℂ :=
  ((cd.g0 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.tc y (Sum.inl e)

def z0 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def u0 (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.z0 m j

def E0 (m : ℕ) : Fin cd.ℓ → ℂ := cd.LinearFormValues (cd.x0 m)

def zetaConstantTerm (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.u0 m i

def LfF (j : Fin (n + k)) : (Fin cd.FrameCoordinateCount → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.sx (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def zl (j : Fin (n + k)) : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.LfF j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.zetaConstantTerm m j + cd.zl j y

def frameCoordLinearMap : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.zl j

def zetaFlat₂ (m : ℕ) (t : Fin cd.FrameCoordinateCount → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.zetaConstantTerm m j + cd.LfF j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.E0 m i + ((cd.T m : ℝ) : ℂ) * t (cd.sx (Sum.inr (Sum.inr i))))

def hlin (m : ℕ) : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def qParameterAt (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (i : Fin n) : ℂ := ee (cd.zeta m y (Fin.castAdd k i))

def TorusExpCoordinate (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin k) : ℂ :=
  ee (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def fac (D : ℕ) (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : Kap n k → ℕ → ℂ
  | Sum.inl i, e => (EisensteinE4OfQ (cd.qParameterAt m y i) ^ 3) ^ e * DqG (cd.qParameterAt m y i) ^ (D - e)
  | Sum.inr j, e => cd.TorusExpCoordinate m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def mult (D : ℕ) (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : Kap n k → ℂ
  | Sum.inl i => DqG (cd.qParameterAt m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.TorusExpCoordinate m y j ^ D

def modGen (F : MvPolynomial (Kap n k) ℂ) (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.fac F.totalDegree m y v (d v)

def fG : GeneratorIndex₅ c c' cd.Gs → ℕ → X cd.FrameCoordinateCount cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.dOf m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.modGen F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.dOf m y (Sum.inl (e, 0, 0)) * cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.dOf m y (Sum.inl (e, 0, 1)) - cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.dOf m y (Sum.inl (e, 1, 0)) * cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.dOf m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.zetaFlat₂ m y.1 (Fin.natAdd n j) - cd.dOf m y (Sum.inr l)

def Fr : Frm (modelG cd.pr cd.Gs cd.T cd.a) where
  Nt := cd.FrameCoordinateCount
  ℓ := cd.ℓ
  ℓ1 := cd.ℓ
  na := Fintype.card (GeneratorIndex₅ c c' cd.Gs)
  emb := cd.emb
  gOf := cd.dOf
  zeta := cd.zeta
  f := fun q => cd.fG ((Fintype.equivFin (GeneratorIndex₅ c c' cd.Gs)).symm q)
  h := cd.hlin
  eg := fun e => cd.sx (Sum.inl e)
  g0 := cd.g0
  Mp := cd.μ'

theorem frameCoord_emb (m : ℕ) (x : X (n + k) 0) (p : IxG c c' cd.s' cd.ℓ) :
    cd.tc (cd.emb m x) p = cd.frameCoordAtPoint m x p := by
  simp [tc, emb]

theorem ofReal_T_ne_zero (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem dOf_emb (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.dOf m (cd.emb m x) = cZ (cd.g m x) := by
  funext e
  have hT0 := cd.ofReal_T_ne_zero hT m
  simp only [dOf, frameCoord_emb, frameCoordAtPoint, ph, normalizedCellCoordinate, g0, cZ]
  field_simp
  ring

theorem u_emb (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.u0 m i + cd.tc (cd.emb m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [frameCoord_emb]
  simp only [frameCoordAtPoint, ph, normalizedCellCoordinate, u0, z0]
  ring

theorem E_emb (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.E0 m l + ((cd.T m : ℝ) : ℂ) * cd.tc (cd.emb m x) (Sum.inr (Sum.inr l)) = cd.LinearFormValues x l := by
  have hT0 := cd.ofReal_T_ne_zero hT m
  rw [frameCoord_emb]
  simp only [frameCoordAtPoint, ph, normalizedCellCoordinate, E0, LinearFormValues]
  field_simp
  ring

theorem zl_apply_eq_sum_add_sum (j : Fin (n + k)) (y : X cd.FrameCoordinateCount cd.ℓ) :
    cd.zl j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.tc y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem zeta_form (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.zetaConstantTerm m j + cd.LfF j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, zl, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem zeta_eq2 (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.u0 m i + cd.tc y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, zl_apply_eq_sum_add_sum, zetaConstantTerm]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zeta_eq_zetaConstantTerm_add (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : cd.zeta m y = cd.zetaConstantTerm m + cd.frameCoordLinearMap y := by
  funext j
  simp [zeta, frameCoordLinearMap]

theorem zeta_emb
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.emb m x) = x.1 := by
  funext j
  rw [zeta_eq2]
  simp_rw [cd.u_emb m x]
  exact coordinate_decomposition_complex cd.μ cd.μ' cd.κ cd.κ' hdec x.1 j

theorem linearLink_embedding (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.hlin m (cd.emb m x) = cd.E0 m := by
  funext l
  have h1 := cd.E_emb hT m x l
  simp only [tc] at h1
  show cd.LinearFormValues x l - ((cd.T m : ℝ) : ℂ) * (cd.emb m x).1 (cd.sx (Sum.inr (Sum.inr l))) = cd.E0 m l
  linear_combination -h1

theorem zfl_eq_zeta_of_hlin_eq (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (hh : cd.hlin m y = cd.E0 m) :
    cd.zetaFlat₂ m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.E0 m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inr (Sum.inr i))) = cd.E0 m i at h1
    linear_combination h1
  rw [zeta_form]
  simp only [zetaFlat₂, e]

theorem zOf_inl (x : Fin (n + k) → ℂ) (i : Fin n) : zOf x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [zOf]

theorem zOf_inr (x : Fin (n + k) → ℂ) (j : Fin k) : zOf x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [zOf]

theorem modGen_eq (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (Kap n k) ℂ)
    (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.modGen F m y = MvPolynomial.eval (un (zOf (cd.zeta m y))) F *
      ∏ v, cd.mult F.totalDegree m y v := by
  rw [modGen, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := le_totalDegG hd v
  rcases v with i | j
  · simp only [fac, mult, un, Sum.elim_inl, zOf_inl, qParameterAt]
    have e1 : EisensteinE4OfQ (ee (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      eisensteinE4OfQ_qParamOne ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : DqG (ee (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discriminant_qExpansion_ee_eq ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have hne := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, ZilberPinkModular.modularJComplex, dif_pos (h i), ZilberPinkModularCurves.modularJ]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
  · simp only [fac, mult, un, Sum.elim_inr, zOf_inr, TorusExpCoordinate]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : ee (cd.zeta m y (Fin.natAdd n j)) *
          ee (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← ee_add_eq_mul]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [ee]
      generalize ee (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize ee (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem mult_ne (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : Kap n k) : cd.mult D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [mult, qParameterAt]
    rw [discriminant_qExpansion_ee_eq ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [mult]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (ee_ne_zero₂ _)

end FrameConstructionData

namespace FrameConstructionData

variable {n k c c' : ℕ} (cd : FrameConstructionData n k c c')

def CellPointConditions (m : ℕ) (x : X (n + k) 0) : Prop :=
  GdG cd.pr cd.Gs (cd.T m) (cd.a m) (cd.g m x) (zOf x.1) ∧
    ∀ e, MvPolynomial.eval (cZ (cd.g m x)) (cd.Pm e m) = 0

def CentreAndGoodPoints (S' : Seq (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.CellPointConditions m x

theorem mem_modularTorusFrame_image_iff {S' : Seq (n + k) 0} {m : ℕ} {y : X cd.FrameCoordinateCount cd.ℓ} :
    y ∈ cd.Fr.ModelFrameCoordinatePoints S' m ↔ ∃ x ∈ S' m, cd.emb m x = y := by
  simp only [Frm.ModelFrameCoordinatePoints, Fr]
  exact Finset.mem_image

theorem on_modularTorusFrame_image {S' : Seq (n + k) 0} {P : ℕ → X cd.FrameCoordinateCount cd.ℓ → Prop}
    (h : EventuallyForAllInSeq S' (fun m x => P m (cd.emb m x))) : EventuallyForAllInSeq (cd.Fr.ModelFrameCoordinatePoints S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.mem_modularTorusFrame_image_iff.1 hy
    exact hm x hx

theorem zetaFlat_emb (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.zetaFlat₂ m (cd.emb m x).1 = x.1 := by
  rw [cd.zfl_eq_zeta_of_hlin_eq m _ (cd.linearLink_embedding hT m x), cd.zeta_emb hdec]

theorem fG_emb_eq_zero (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : Seq (n + k) 0)
    (hpt : ∀ᶠ m in Hy, cd.CentreAndGoodPoints S' m) (G : GeneratorIndex₅ c c' cd.Gs) :
    EventuallyForAllInSeq S' (fun m x => cd.fG G m (cd.emb m x) = 0) := by
  filter_upwards [hpt] with m hm x hx
  obtain ⟨hZ, hP⟩ := hm.2 x hx
  obtain ⟨⟨hGs, hIm, hpair, hlin⟩, -, -, -, -⟩ := hZ
  rcases G with e | F | e | l
  · simp only [fG]
    rw [cd.dOf_emb hT]
    exact hP e
  · simp only [fG]
    have him : ∀ i, 0 < (cd.zeta m (cd.emb m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.zeta_emb hdec]
      have := hIm i
      rwa [zOf_inl] at this
    rw [cd.modGen_eq hsq F.1 m _ him, cd.zeta_emb hdec, hGs F.1 F.2, zero_mul]
  · simp only [fG]
    rw [cd.zetaFlat_emb hT hdec, cd.dOf_emb hT]
    have hM := (hpair e).2.1
    simp only [gE, zOf_inl] at hM
    linear_combination hM
  · simp only [fG]
    rw [cd.zetaFlat_emb hT hdec, cd.dOf_emb hT]
    have hL := hlin l
    simp only [zOf_inr] at hL
    linear_combination hL

theorem zeta_sq (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.zetaConstantTerm m j +
      (((cd.sq j : ℚ) : ℂ) • cd.LfF j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta_form, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inF_fG (h1a : F1a) (h1b : F1b) (h1c : F1c) (h1e : F1e) (hTT : ZilberPinkModular.GL.TT cd.T)
    (hq : ZilberPinkModular.GL.G3q) (S'' : Seq cd.FrameCoordinateCount cd.ℓ) (hbase : Base cd.T S'')
    (hmodz : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in Hy, ‖ee (cd.zetaConstantTerm m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      EventuallyForAllInSeq S'' (fun m y => LogSquaredSeq cd.T m < (cd.zetaConstantTerm m (Fin.castAdd k i) + cd.LfF (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (hmodw : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      EventuallyForAllInSeq S'' (fun m y => LogSquaredSeq cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (hdeg : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : GeneratorIndex₅ c c' cd.Gs) :
    InF cd.T S'' (cd.fG G) := by
  have hT := hTT.1
  have hTp : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (hTT.2 m)
  have aT : ∀ p, InF cd.T S'' (fun _ y => cd.tc y p) := fun p => inF_coord' h1e hT (cd.sx p)
  have aG : ∀ e, InF cd.T S'' (fun m y => cd.dOf m y e) := fun e =>
    inF_add' h1a hT (inF_const' h1c h1e hT _) (inF_smul' h1c hT _ (aT _))
  have aL : ∀ j, InF cd.T S'' (fun _ y => cd.LfF j y.1) := fun j =>
    inF_congr' (inF_sum' h1a h1c h1e hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.tc y (Sum.inr (Sum.inl i)))
      fun i _ => inF_smul' h1c hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (aT _)) (by funext m y; rfl)
  have aZ : ∀ j, InF cd.T S'' (fun m y => cd.zetaFlat₂ m y.1 j) := by
    intro j
    refine inF_congr' (inF_add' h1a hT (inF_add' h1a hT (inF_const' h1c h1e hT
      (fun m => cd.zetaConstantTerm m j)) (aL j)) (inF_sum' h1a h1c h1e hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.E0 m i + ((cd.T m : ℝ) : ℂ) *
          cd.tc y (Sum.inr (Sum.inr i))))
        fun i _ => inF_smul' h1c hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (inF_add' h1a hT (inF_const' h1c h1e hT (fun m => cd.E0 m i))
            (inF_smul' h1c hT (fun m => ((cd.T m : ℝ) : ℂ)) (aT _))))) ?_
    funext m y
    rfl
  have aE : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      InF cd.T S'' (fun m y => φ (cd.qParameterAt m y i)) := by
    intro φ hφ i
    refine inF_congr' (hq cd.FrameCoordinateCount cd.ℓ cd.T hTT S'' hbase (fun m => cd.zetaConstantTerm m (Fin.castAdd k i))
      (cd.LfF (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (hmodz i)) ?_
    funext m y
    rw [qParameterAt, zeta_form]
  have aY : ∀ j, InF cd.T S'' (fun m y => cd.TorusExpCoordinate m y j) := by
    intro j
    rcases hmodw j with h0 | h1
    · refine inF_congr' (inF_const_mul_exp_linear hTp (fun m => ee (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.zetaConstantTerm m (Fin.natAdd n j))) (fun m => ee_ne_zero₂ _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.LfF (Fin.natAdd n j))) ?_
      funext m y
      rw [TorusExpCoordinate, cd.zeta_sq, ← ee_add_eq_mul]
      congr 1
      simp [h0]
    · have hcond : EventuallyForAllInSeq S'' (fun m y => LogSquaredSeq cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zetaConstantTerm m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.LfF (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : LogSquaredSeq cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.zeta_sq] at h2
        exact h2
      refine inF_congr' (hq cd.FrameCoordinateCount cd.ℓ cd.T hTT S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zetaConstantTerm m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.LfF (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr hcond)) ?_
      funext m y
      rw [TorusExpCoordinate, cd.zeta_sq]
      rfl
  rcases G with e | F | e | l
  · exact inF_congr' (inF_mvPolynomial_eval h1a h1b h1c h1e hT (fun e' m y => cd.dOf m y e') aG
      (fun m => cd.Pm e m) δ (fun m => hdeg e m)) (by funext m y; rfl)
  · refine inF_sum' h1a h1c h1e hT _ _ fun d _ => inF_smul' h1c hT _ ?_
    refine inF_prod' h1b h1e hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact inF_congr' (inF_mul' h1b hT (inF_pow' h1b h1e hT
        (inF_pow' h1b h1e hT (aE EisensteinE4OfQ analyticOnNhd_eisensteinE4OfQ i) 3) _) (inF_pow' h1b h1e hT (aE DqG discriminant_qExpansion_analyticOnNhd i) _))
        (by funext m y; rfl)
    · exact inF_congr' (inF_pow' h1b h1e hT (aY j) _) (by funext m y; rfl)
  · exact inF_congr' (inF_sub' h1a h1c hT (inF_add' h1a hT
      (inF_mul' h1b hT (aG _) (aZ _)) (aG _))
      (inF_mul' h1b hT (aZ _) (inF_add' h1a hT (inF_mul' h1b hT (aG _) (aZ _)) (aG _))))
      (by funext m y; rfl)
  · exact inF_congr' (inF_sub' h1a h1c hT (inF_sum' h1a h1c h1e hT Finset.univ _
      fun j _ => inF_smul' h1c hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (aZ _)) (aG _))
      (by funext m y; rfl)

end FrameConstructionData

namespace FrameConstructionData

variable {n k c c' : ℕ} (cd : FrameConstructionData n k c c')

def CountingConstant : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def Kk' : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem countingConstant_nonneg : 0 ≤ cd.CountingConstant :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Kk'_nonneg : 0 ≤ cd.Kk' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_LfF_le_countingConstant_mul (j : Fin (n + k)) (t : Fin cd.FrameCoordinateCount → ℂ) : ‖cd.LfF j t‖ ≤ cd.CountingConstant * ‖t‖ := by
  have h1 : ‖cd.LfF j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.sx (Sum.inr (Sum.inl i)))‖ := norm_sum_ratCast_mul_le (cd.κ j) _
  have h2 : ‖fun i => t (cd.sx (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.LfF j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.CountingConstant * ‖t‖ := mul_le_mul_of_nonneg_right (sum_abs_row_le_sum_sum_abs cd.κ j) (norm_nonneg _)

theorem norm_zl_component_le (j : Fin (n + k)) (y : X cd.FrameCoordinateCount cd.ℓ) : ‖cd.zl j y‖ ≤ (cd.CountingConstant + cd.Kk') * ‖y‖ := by
  have e : cd.zl j y = cd.LfF j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.norm_LfF_le_countingConstant_mul j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.Kk' * ‖y.2‖ :=
    (norm_sum_ratCast_mul_le (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (sum_abs_row_le_sum_sum_abs cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.LfF j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.LfF j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.CountingConstant * ‖y.1‖ + cd.Kk' * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.CountingConstant * ‖y‖ + cd.Kk' * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.countingConstant_nonneg)
        (mul_le_mul_of_nonneg_left h4 cd.Kk'_nonneg)
    _ = (cd.CountingConstant + cd.Kk') * ‖y‖ := by ring

theorem norm_zL_le (y : X cd.FrameCoordinateCount cd.ℓ) : ‖cd.frameCoordLinearMap y‖ ≤ (cd.CountingConstant + cd.Kk') * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.countingConstant_nonneg cd.Kk'_nonneg)
    (norm_nonneg _))).2 fun j => cd.norm_zl_component_le j y

theorem zeta_aff_lem (hTt : Tendsto cd.T Hy atTop) :
    ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin (n + k) → ℂ) (Lz : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hTt.eventually_ge_atTop (cd.CountingConstant + cd.Kk')] with m hm
  refine ⟨cd.zetaConstantTerm m, cd.frameCoordLinearMap, fun x => cd.zeta_eq_zetaConstantTerm_add m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.norm_zL_le x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem inj_emb
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.emb m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.zeta_emb hdec m x, ← cd.zeta_emb hdec m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem E_eq_lem (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (hsp : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.FrameCoordinateCount cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [zeta_eq2]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.u0 m k + cd.tc y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.u0 m k + cd.tc y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [swapG2 (fun j => cd.μ' i j) cd.κ (fun k => cd.u0 m k + cd.tc y (Sum.inr (Sum.inl k))),
    swapG2 (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := decomposition_dual_orthogonality cd.μ cd.μ' cd.κ cd.κ' Λ hli hsp hdec hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem continuous_zeta (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.FrameCoordinateCount cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.FrameCoordinateCount cd.ℓ => cd.zeta m y j) = fun y => cd.zetaConstantTerm m j + cd.zl j y := rfl
  rw [this]
  exact continuous_const.add (cd.zl j).continuous_of_finiteDimensional

theorem continuous_dOf (m : ℕ) (e : Dta c c') :
    Continuous fun y : X cd.FrameCoordinateCount cd.ℓ => cd.dOf m y e := by
  have : (fun y : X cd.FrameCoordinateCount cd.ℓ => cd.dOf m y e) =
      fun y => ((cd.g0 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem h_const_lem (hT : ∀ m, 1 ≤ cd.T m) (S' : Seq (n + k) 0) :
    ∀ᶠ m in Hy, ∀ x ∈ cd.Fr.ModelFrameCoordinatePoints S' m, ∀ x' ∈ cd.Fr.ModelFrameCoordinatePoints S' m, cd.Fr.h m x = cd.Fr.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.mem_modularTorusFrame_image_iff.1 hy
  obtain ⟨x', -, rfl⟩ := cd.mem_modularTorusFrame_image_iff.1 hy'
  show cd.hlin m (cd.emb m x) = cd.hlin m (cd.emb m x')
  rw [cd.linearLink_embedding hT, cd.linearLink_embedding hT]

theorem h_bound_lem (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X cd.FrameCoordinateCount cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.hlin m x - cd.hlin m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have hT1 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have hw2 : y.2 - y'.2 = w.2 := rfl
  have hwh : cd.hlin m y - cd.hlin m y' = cd.hlin m w := by rw [hw, map_sub]
  rw [hw1, hw2, hwh]
  have hnT : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.hlin m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.hlin m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.sx (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.hlin m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.sx (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.hlin m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.sx (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.hlin m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, hnT]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have hv : ‖w.2‖ ≤ ‖cd.hlin m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.hlin m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right hT1 ha]

theorem fG_eq_zero_of_frame_eq_zero {m : ℕ} {y : X cd.FrameCoordinateCount cd.ℓ} (hf : ∀ i, cd.Fr.f i m y = 0) (G : GeneratorIndex₅ c c' cd.Gs) :
    cd.fG G m y = 0 := by
  have := hf (Fintype.equivFin (GeneratorIndex₅ c c' cd.Gs) G)
  simpa [Fr] using this

end FrameConstructionData

namespace FrameConstructionData

variable {n k c c' : ℕ} (cd : FrameConstructionData n k c c')

theorem encode_lem (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : Seq (n + k) 0)
    (hpt : ∀ᶠ m in Hy, cd.CentreAndGoodPoints S' m) :
    ∀ᶠ m in Hy, ∀ x₀ ∈ cd.Fr.ModelFrameCoordinatePoints S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.Fr.f i m x = 0) →
      cd.Fr.h m x = cd.Fr.h m x₀ →
        (modelG cd.pr cd.Gs cd.T cd.a).Rl m (cd.Fr.gOf m x) (cd.Fr.zeta m x) := by
  filter_upwards [hpt] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.mem_modularTorusFrame_image_iff.1 hy₀
  obtain ⟨hZ, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, hpair, -⟩, -, -, -, -⟩ := hZ
  have hz0 := cd.zeta_emb hdec m x
  have hg0 := cd.dOf_emb hT m x
  have h_im : ∀ᶠ y in 𝓝 (cd.emb m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.emb m x) (Fin.castAdd k i)).im := by
      rw [hz0]
      have := hIm i
      rwa [zOf_inl] at this
    exact ((Complex.continuous_im.comp (cd.continuous_zeta m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.emb m x), ∀ e : Fin c,
      cd.dOf m y (Sum.inl (e, 0, 0)) * cd.dOf m y (Sum.inl (e, 1, 1)) -
        cd.dOf m y (Sum.inl (e, 0, 1)) * cd.dOf m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.dOf m y (Sum.inl (e, 0, 0)) * cd.dOf m y (Sum.inl (e, 1, 1)) -
        cd.dOf m y (Sum.inl (e, 0, 1)) * cd.dOf m y (Sum.inl (e, 1, 0)) :=
      ((cd.continuous_dOf m _).mul (cd.continuous_dOf m _)).sub
        ((cd.continuous_dOf m _).mul (cd.continuous_dOf m _))
    have h0 : cd.dOf m (cd.emb m x) (Sum.inl (e, 0, 0)) * cd.dOf m (cd.emb m x) (Sum.inl (e, 1, 1)) -
        cd.dOf m (cd.emb m x) (Sum.inl (e, 0, 1)) * cd.dOf m (cd.emb m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (hpair e).1
    exact hc.continuousAt.eventually_ne h0
  have h_cm : ∀ᶠ y in 𝓝 (cd.emb m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.dOf m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.dOf m (cd.emb m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (hpair e).2.2 he
      exact ((cd.continuous_dOf m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [h_im, h_det, h_cm] with y him hdet hcm hf hh
  have hfG := cd.fG_eq_zero_of_frame_eq_zero hf
  change cd.hlin m y = cd.hlin m (cd.emb m x) at hh
  have hzf : cd.zetaFlat₂ m y.1 = cd.zeta m y := cd.zfl_eq_zeta_of_hlin_eq m y (hh.trans (cd.linearLink_embedding hT m x))
  show RlG cd.pr cd.Gs (cd.a m) (cd.dOf m y) (zOf (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨hdet e, ?_, hcm e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [fG] at h1
    rw [cd.modGen_eq hsq F m y him] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.mult_ne m y him _ v)
  · rw [zOf_inl]
    exact him i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [fG] at h2
    rw [hzf] at h2
    simp only [gE, zOf_inl]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [fG] at h3
    rw [hzf] at h3
    simp only [zOf_inr]
    linear_combination h3

theorem rigid_lem (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (hsp : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun τE : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + τE.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * τE.2 i)
    (S' : Seq (n + k) 0) :
    ∀ᶠ m in Hy, ∀ x₀ ∈ cd.Fr.ModelFrameCoordinatePoints S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.Fr.f i m x = 0) →
      cd.Fr.h m x = cd.Fr.h m x₀ → cd.Fr.gOf m x = cd.Fr.gOf m x₀ →
        cd.Fr.zeta m x = cd.Fr.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.hlin m y = cd.hlin m y₀ at hh
  change cd.dOf m y = cd.dOf m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have hT0 := cd.ofReal_T_ne_zero hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.E_eq_lem Λ hli hsp hdec hcomp m y, cd.E_eq_lem Λ hli hsp hdec hcomp m y₀, hz]
  have hτ : (fun i => cd.tc y (Sum.inr (Sum.inl i))) = fun i => cd.tc y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.u0 m) (fun i => cd.tc y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.tc y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.zeta_eq2 m y j
        have e2 := cd.zeta_eq2 m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.sx.surjective q
    change cd.tc y p = cd.tc y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [dOf] at this
      exact mul_left_cancel₀ hT0 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.sx (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ hT0 (sub_right_injective this)
  exact Prod.ext h1 h2

end FrameConstructionData

theorem norm_le_and_abs_re_le_of_gdG {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {Gs : Finset (MvPolynomial (Kap n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : Dta c c' → ℤ} {y : Fin (n + k) → ℂ} (h : GdG pr Gs T a d (zOf y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [zOf, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem cell_hyp_G {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {Gs : Finset (MvPolynomial (Kap n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : Seq (n + k) 0} {g : ℕ → X (n + k) 0 → Dta c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (hT1 : ∀ m, 1 ≤ T m) (hGd : EventuallyForAllInSeq S (fun m x => GdG pr Gs (T m) (a m) (g m x) (zOf x.1)))
    (hμ : ∀ i, μ i ∈ ZilberPinkModular.GL.Loc T S) (p : IxG c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖normalizedCellCoordinate T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have hTη : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hT1 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [hGd] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have hTp : 0 < T m := by linarith [hT1 m]
    simp only [normalizedCellCoordinate, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp]
    exact ((div_le_one hTp).2 hb).trans (hTη m)
  · have hL : μ i ∈ ZilberPinkModular.GL.locSet T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, hGd] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have hZ := hr x hx
    simp only [normalizedCellCoordinate]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have hre : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have him : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (norm_le_and_abs_re_le_of_gdG hZ j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hTη m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [hre, him]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := hTη m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [hGd] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hTp : 0 < T m := by linarith [hT1 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg hTp.le).2 fun j => (norm_le_and_abs_re_le_of_gdG (hm x hx) j).1
    simp only [normalizedCellCoordinate, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp, div_le_iff₀ hTp]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          norm_sum_ratCast_mul_le _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (hTη m)) hTp.le

theorem G3g_of_holds : ZilberPinkModular.MixedModularTorusCount.G3g_of := by
  intro hcell hq hbas h1a h1b h1c h1e _h1f pf pc n k c c' pr Gs T a S g σ hTT hRun hBig hσ hσz
    hLg Pm δ hdeg hPm
  obtain ⟨s', ℓ, μ, μ', κ, κ', hsl, hli, hsp, hdec, hkap, hcomp, hinjB⟩ :=
    hbas (n + k) (ZilberPinkModular.GL.Loc T S)
  have hT1 : ∀ m, 1 ≤ T m := hTT.2
  have hTt : Tendsto T Hy atTop := hTT.1
  have hμ : ∀ i, μ i ∈ ZilberPinkModular.GL.Loc T S := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hGd : EventuallyForAllInSeq S (fun m x => GdG pr Gs (T m) (a m) (g m x) (zOf x.1)) :=
    on_mono hRun (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, hbig', hη', hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T hTT S
    (Fintype.card (IxG c c' s' ℓ))
    (fun q => normalizedCellCoordinate T g μ μ' ((Fintype.equivFin (IxG c c' s' ℓ)).symm q))
    (fun q => cell_hyp_G μ μ' hT1 hGd hμ _) hBig
  let cd : FrameConstructionData n k c c' :=
    ⟨pr, Gs, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have hsqσ : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have hpt : ∀ᶠ m in Hy, cd.CentreAndGoodPoints S' m := by
    filter_upwards [hx0, hGd, Filter.eventually_all.2 hPm] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.Fr.ModelFrameCoordinatePoints S') := by
    refine ⟨η', hη', cd.on_modularTorusFrame_image ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [hT1 m]) _)).2
      fun q => hm q x hx
  have hmodz : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in Hy, ‖ee (cd.zetaConstantTerm m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      EventuallyForAllInSeq (cd.Fr.ModelFrameCoordinatePoints S') (fun m y => LogSquaredSeq cd.T m < (cd.zetaConstantTerm m (Fin.castAdd k i) +
        cd.LfF (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ZilberPinkModular.GL.Loc T S
    · left
      have hk := (hkap _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, hGd] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.zetaConstantTerm m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := coordinate_decomposition_complex μ μ' κ κ' hdec (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have him := hz.2.2.2.2 i
      rw [FrameConstructionData.zOf_inl] at him
      exact norm_ee_le_half _ him
    · right
      refine cd.on_modularTorusFrame_image ?_
      filter_upwards [on_sub (hLg _ hj) hsub] with m hm x hx
      have h1 : LogSquaredSeq T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [hσz i, one_mul] at h1
      show LogSquaredSeq T m < (cd.zetaConstantTerm m (Fin.castAdd k i) + cd.LfF (Fin.castAdd k i) (cd.emb m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.emb m x).2 l).im
      rw [← cd.zeta_form m (cd.emb m x) _, cd.zeta_emb hdec m x]
      exact h1
  have hmodw : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      EventuallyForAllInSeq (cd.Fr.ModelFrameCoordinatePoints S') (fun m y => LogSquaredSeq cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ZilberPinkModular.GL.Loc T S
    · exact Or.inl ((hkap _).1 hj)
    · right
      refine cd.on_modularTorusFrame_image ?_
      filter_upwards [on_sub (hLg _ hj) hsub] with m hm x hx
      have h1 : LogSquaredSeq T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show LogSquaredSeq T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.emb m x) (Fin.natAdd n j)).im
      rw [cd.zeta_emb hdec m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, hsqσ]
      exact h1
  refine ⟨S', cd.Fr, hsub, hbig', ?_, ?_⟩
  · exact {
      inj := fun m => cd.inj_emb hdec m _
      base := hbase
      gen_inF := fun q => cd.inF_fG h1a h1b h1c h1e hTT hq _ hbase hmodz hmodw δ hdeg _
      gen_zero := fun q => cd.on_modularTorusFrame_image (cd.fG_emb_eq_zero hT1 hdec hsq S' hpt _)
      gen_poly := fun e => ⟨Fintype.equivFin (GeneratorIndex₅ c c' Gs) (Sum.inl e), fun m x => by
        show cd.fG ((Fintype.equivFin (GeneratorIndex₅ c c' cd.Gs)).symm
          (Fintype.equivFin (GeneratorIndex₅ c c' cd.Gs) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      g_at := fun m x _ => cd.dOf_emb hT1 m x
      z_at := fun m x _ => cd.zeta_emb hdec m x
      indexMap_injective := fun e e' h => Sum.inl_injective (cd.sx.injective h)
      g_aff := fun m x e => rfl
      zeta_aff := cd.zeta_aff_lem hTt
      E_eq := fun m x => cd.E_eq_lem _ hli hsp hdec hcomp m x
      ell_eq := by
        show ℓ + Module.finrank ℚ (ZilberPinkModular.GL.Loc T S) = n + k
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      Mp_indep := fun κ0 hκ hm => hκ (hcomp κ0 hm)
      ℓ1_le := le_rfl
      h_const := cd.h_const_lem hT1 S'
      h_bound := fun _ => cd.h_bound_lem hT1
      encode := cd.encode_lem hT1 hdec hsq S' hpt
      rigid := cd.rigid_lem hT1 _ hli hsp hdec hcomp hinjB S' }
  · unfold Frm.FrameLinearRelation
    exact ⟨rfl, fun l => cd.sx (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure
